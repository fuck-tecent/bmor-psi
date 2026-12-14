import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open MeasureTheory Real

noncomputable section

/-! ### Elementary exponential and logarithm bounds -/

private lemma exp_ge_cubic (y : ℝ) (hy : 0 ≤ y) :
    1 + y + y ^ 2 / 2 + y ^ 3 / 6 ≤ Real.exp y := by
  have h := Real.sum_le_exp_of_nonneg hy 4
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial,
    Nat.cast_one, Nat.cast_ofNat, pow_zero, pow_one, div_one, zero_add] at h
  linarith

private lemma exp_neg_ge_cubic (y : ℝ) (hy : 0 ≤ y) :
    1 - y + y ^ 2 / 2 - y ^ 3 / 6 ≤ Real.exp (-y) := by
  have h1 : ∀ t : ℝ, 0 ≤ t → 1 - t ≤ Real.exp (-t) := fun t _ => by
    have := Real.add_one_le_exp (-t); linarith
  have h2 : ∀ t : ℝ, 0 ≤ t → Real.exp (-t) ≤ 1 - t + t ^ 2 / 2 := by
    intro t ht
    let g : ℝ → ℝ := fun s => 1 - s + s ^ 2 / 2 - Real.exp (-s)
    have hmono : MonotoneOn g (Set.Ici 0) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ici 0) ?_ ?_ ?_
      · exact (continuous_const.sub continuous_id |>.add ((continuous_id.pow 2).div_const 2)
          |>.sub (Real.continuous_exp.comp continuous_neg)).continuousOn
      · exact ((differentiable_const _ |>.sub differentiable_id
          |>.add ((differentiable_id.pow 2).div_const 2)
          |>.sub (Real.differentiable_exp.comp differentiable_neg))).differentiableOn
      · intro s hs
        have hs0 : 0 ≤ s := le_of_lt (by simpa [interior_Ici] using hs)
        have hd : HasDerivAt g (Real.exp (-s) - (1 - s)) s := by
          have d1 : HasDerivAt (fun x : ℝ => 1 - x + x ^ 2 / 2) (-1 + s) s := by
            have h0 := ((hasDerivAt_const s (1 : ℝ)).sub (hasDerivAt_id' s)).add
              ((hasDerivAt_pow 2 s).div_const 2)
            convert h0 using 1
            ring
          have d2 : HasDerivAt (fun x : ℝ => Real.exp (-x)) (-Real.exp (-s)) s := by
            have h0 := (hasDerivAt_id' s).neg.exp
            convert h0 using 1
            simp
          convert d1.sub d2 using 1; ring
        rw [hd.deriv]
        linarith [h1 s hs0]
    have hg0 : g 0 ≤ g t := hmono (Set.mem_Ici.mpr le_rfl) ht ht
    simp only [g, neg_zero, Real.exp_zero] at hg0
    linarith
  let h : ℝ → ℝ := fun s => Real.exp (-s) - (1 - s + s ^ 2 / 2 - s ^ 3 / 6)
  have hmono : MonotoneOn h (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) ?_ ?_ ?_
    · exact ((Real.continuous_exp.comp continuous_neg).sub
        (((continuous_const.sub continuous_id).add ((continuous_id.pow 2).div_const 2)).sub
          ((continuous_id.pow 3).div_const 6))).continuousOn
    · exact ((Real.differentiable_exp.comp differentiable_neg).sub
        (((differentiable_const _ |>.sub differentiable_id).add
          ((differentiable_id.pow 2).div_const 2)).sub
          ((differentiable_id.pow 3).div_const 6))).differentiableOn
    · intro s hs
      have hs0 : 0 ≤ s := le_of_lt (by simpa [interior_Ici] using hs)
      have hd : HasDerivAt h ((1 - s + s ^ 2 / 2) - Real.exp (-s)) s := by
        have d1 : HasDerivAt (fun x : ℝ => Real.exp (-x)) (-Real.exp (-s)) s := by
          have h0 := (hasDerivAt_id' s).neg.exp
          convert h0 using 1
          simp
        have d2 : HasDerivAt (fun x : ℝ => 1 - x + x ^ 2 / 2 - x ^ 3 / 6) (-1 + s - s ^ 2 / 2) s := by
          have h0 := (((hasDerivAt_const s (1 : ℝ)).sub (hasDerivAt_id' s)).add
            ((hasDerivAt_pow 2 s).div_const 2)).sub ((hasDerivAt_pow 3 s).div_const 6)
          convert h0 using 1
          norm_num; ring
        convert d1.sub d2 using 1; ring
      rw [hd.deriv]
      linarith [h2 s hs0]
  have hh0 : h 0 ≤ h y := hmono (Set.mem_Ici.mpr le_rfl) hy hy
  simp only [h, neg_zero, Real.exp_zero] at hh0
  linarith

private lemma log_lt_of_poly16 {r U : ℝ} (hr : 0 < r) (hU : 0 ≤ U)
    (h : r < (1 + U / 16 + (U / 16) ^ 2 / 2 + (U / 16) ^ 3 / 6) ^ 16) :
    Real.log r < U := by
  rw [Real.log_lt_iff_lt_exp hr]
  have hy : 0 ≤ U / 16 := by linarith
  have h1 : 1 + U / 16 + (U / 16) ^ 2 / 2 + (U / 16) ^ 3 / 6 ≤ Real.exp (U / 16) :=
    exp_ge_cubic (U / 16) hy
  have hnn : 0 ≤ 1 + U / 16 + (U / 16) ^ 2 / 2 + (U / 16) ^ 3 / 6 := by positivity
  have hpow : (1 + U / 16 + (U / 16) ^ 2 / 2 + (U / 16) ^ 3 / 6) ^ 16 ≤ Real.exp (U / 16) ^ 16 :=
    pow_le_pow_left₀ hnn h1 16
  have hexp : Real.exp (U / 16) ^ 16 = Real.exp U := by
    rw [← Real.exp_nat_mul]; congr 1; ring
  linarith

private lemma lt_log_of_poly16 {r L : ℝ} (hr : 0 < r) (hL : 0 ≤ L)
    (hpos : 0 < 1 - L / 16 + (L / 16) ^ 2 / 2 - (L / 16) ^ 3 / 6)
    (h : 1 < r * (1 - L / 16 + (L / 16) ^ 2 / 2 - (L / 16) ^ 3 / 6) ^ 16) :
    L < Real.log r := by
  rw [Real.lt_log_iff_exp_lt hr]
  have hy : 0 ≤ L / 16 := by linarith
  have h1 : 1 - L / 16 + (L / 16) ^ 2 / 2 - (L / 16) ^ 3 / 6 ≤ Real.exp (-(L / 16)) :=
    exp_neg_ge_cubic (L / 16) hy
  have hpow : (1 - L / 16 + (L / 16) ^ 2 / 2 - (L / 16) ^ 3 / 6) ^ 16 ≤
      Real.exp (-(L / 16)) ^ 16 := pow_le_pow_left₀ hpos.le h1 16
  have hexp : Real.exp (-(L / 16)) ^ 16 = Real.exp (-L) := by
    rw [← Real.exp_nat_mul]; congr 1; ring
  rw [hexp] at hpow
  have h2 : 1 < r * Real.exp (-L) := lt_of_lt_of_le h (mul_le_mul_of_nonneg_left hpow hr.le)
  rw [Real.exp_neg] at h2
  have h3 := mul_lt_mul_of_pos_right h2 (Real.exp_pos L)
  rw [one_mul, mul_assoc, inv_mul_cancel₀ (Real.exp_pos L).ne', mul_one] at h3
  exact h3

private lemma sq_le_sq_of_nonneg {x y : ℝ} (hx : 0 ≤ x) (h : x ≤ y) : x ^ 2 ≤ y ^ 2 := by
  nlinarith

private lemma pow16_ge_of_chain {x q1 q2 q3 q4 : ℝ}
    (hq1 : 0 ≤ q1) (h1 : q1 ≤ x)
    (hq2 : 0 ≤ q2) (h2 : q2 ≤ q1 ^ 2)
    (hq3 : 0 ≤ q3) (h3 : q3 ≤ q2 ^ 2)
    (hq4 : 0 ≤ q4) (h4 : q4 ≤ q3 ^ 2) :
    q4 ^ 2 ≤ x ^ 16 := by
  have s1 : q1 ^ 2 ≤ x ^ 2 := by nlinarith
  have s2 : q2 ^ 2 ≤ (x ^ 2) ^ 2 := by nlinarith
  have s3 : q3 ^ 2 ≤ ((x ^ 2) ^ 2) ^ 2 := by nlinarith
  have s4 : q4 ^ 2 ≤ (((x ^ 2) ^ 2) ^ 2) ^ 2 := by nlinarith
  calc q4 ^ 2 ≤ (((x ^ 2) ^ 2) ^ 2) ^ 2 := s4
    _ = x ^ 16 := by ring

private lemma log_lt_of_chain {r rU U q1 q2 q3 q4 : ℝ}
    (hr : 0 < r) (hU : 0 ≤ U) (hrU : r < rU)
    (hq1 : 0 ≤ q1) (h1 : q1 ≤ 1 + U / 16 + (U / 16) ^ 2 / 2 + (U / 16) ^ 3 / 6)
    (hq2 : 0 ≤ q2) (h2 : q2 ≤ q1 ^ 2)
    (hq3 : 0 ≤ q3) (h3 : q3 ≤ q2 ^ 2)
    (hq4 : 0 ≤ q4) (h4 : q4 ≤ q3 ^ 2)
    (h5 : rU ≤ q4 ^ 2) :
    Real.log r < U := by
  refine log_lt_of_poly16 hr hU ?_
  have hp := pow16_ge_of_chain hq1 h1 hq2 h2 hq3 h3 hq4 h4
  linarith

private lemma lt_log_of_chain {r rL L q1 q2 q3 q4 : ℝ}
    (hr : 0 < r) (hL : 0 ≤ L) (hrL : rL < r) (hrL_pos : 0 < rL)
    (hq1 : 0 < q1) (h1 : q1 ≤ 1 - L / 16 + (L / 16) ^ 2 / 2 - (L / 16) ^ 3 / 6)
    (hq2 : 0 ≤ q2) (h2 : q2 ≤ q1 ^ 2)
    (hq3 : 0 ≤ q3) (h3 : q3 ≤ q2 ^ 2)
    (hq4 : 0 ≤ q4) (h4 : q4 ≤ q3 ^ 2)
    (h5 : 1 ≤ rL * q4 ^ 2) :
    L < Real.log r := by
  have hpos : 0 < 1 - L / 16 + (L / 16) ^ 2 / 2 - (L / 16) ^ 3 / 6 := lt_of_lt_of_le hq1 h1
  refine lt_log_of_poly16 hr hL hpos ?_
  have hp := pow16_ge_of_chain hq1.le h1 hq2 h2 hq3 h3 hq4 h4
  have hq4sq : 0 ≤ q4 ^ 2 := sq_nonneg q4
  have hstep1 : rL * q4 ^ 2 ≤ rL * (1 - L / 16 + (L / 16) ^ 2 / 2 - (L / 16) ^ 3 / 6) ^ 16 :=
    mul_le_mul_of_nonneg_left hp hrL_pos.le
  have hstep2 : rL * (1 - L / 16 + (L / 16) ^ 2 / 2 - (L / 16) ^ 3 / 6) ^ 16 <
      r * (1 - L / 16 + (L / 16) ^ 2 / 2 - (L / 16) ^ 3 / 6) ^ 16 :=
    mul_lt_mul_of_pos_right hrL (pow_pos hpos 16)
  linarith

/-! ### Exact closed-form evaluation of `col t` and `∫ t * col t` -/

private def HFun (t z : ℝ) : ℝ :=
  (z ^ 2 - t ^ 2) / 2 * Real.log ((z + t) / (z - t)) + t * z

private def PFun (z t : ℝ) : ℝ :=
  if t = z then z ^ 4 / 2
  else -((z ^ 2 - t ^ 2) ^ 2) / 8 * Real.log ((z + t) / (z - t)) + z ^ 3 * t / 4 + z * t ^ 3 / 4

private lemma hasDerivAt_HFun {t z : ℝ} (htz : t < z) (hzt : 0 < z + t) :
    HasDerivAt (HFun t) (z * Real.log ((z + t) / (z - t))) z := by
  unfold HFun
  have hsub : 0 < z - t := sub_pos.mpr htz
  have hdiv_pos : 0 < (z + t) / (z - t) := div_pos hzt hsub
  have hd_ratio : HasDerivAt (fun w => (w + t) / (w - t))
      ((1 * (z - t) - (z + t) * 1) / (z - t) ^ 2) z :=
    ((hasDerivAt_id z).add_const t).div ((hasDerivAt_id z).sub_const t) hsub.ne'
  have hd_log : HasDerivAt (fun w => Real.log ((w + t) / (w - t)))
      (((1 * (z - t) - (z + t) * 1) / (z - t) ^ 2) / ((z + t) / (z - t))) z :=
    hd_ratio.log hdiv_pos.ne'
  have hd_pre : HasDerivAt (fun w => (w ^ 2 - t ^ 2) / 2) z z := by
    have := (((hasDerivAt_pow 2 z).sub_const (t ^ 2)).div_const 2)
    convert this using 1; ring
  have hd_lin : HasDerivAt (fun w => t * w) t z := by
    have := (hasDerivAt_id z).const_mul t
    simpa using this
  have hprod := (hd_pre.mul hd_log).add hd_lin
  convert hprod using 1
  field_simp [hsub.ne', hzt.ne']
  ring

private lemma col_eq_HFun_sub {τ t : ℝ} (hτ1 : τ ≤ 1) (ht0 : 0 ≤ t) (htτ : t < τ) :
    (∫ z in τ..(1 : ℝ), z * Real.log ((z + t) / (z - t))) = HFun t 1 - HFun t τ := by
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt ?_ ?_
  · intro z hz
    rw [Set.uIcc_of_le hτ1] at hz
    have htz : t < z := lt_of_lt_of_le htτ hz.1
    have hzt : 0 < z + t := by linarith
    exact hasDerivAt_HFun htz hzt
  · refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le hτ1]
    refine continuousOn_id.mul (ContinuousOn.log ?_ ?_)
    · refine (continuousOn_id.add continuousOn_const).div
        (continuousOn_id.sub continuousOn_const) fun z hz => ?_
      exact (sub_pos.mpr (lt_of_lt_of_le htτ hz.1)).ne'
    · intro z hz
      have htz : t < z := lt_of_lt_of_le htτ hz.1
      exact (div_pos (by linarith) (sub_pos.mpr htz)).ne'

private lemma hasDerivAt_PFun {z t : ℝ} (htz : t < z) (hzt : 0 < z + t) :
    HasDerivAt (PFun z) (t * HFun t z) t := by
  have hsub : 0 < z - t := sub_pos.mpr htz
  have hdiv_pos : 0 < (z + t) / (z - t) := div_pos hzt hsub
  let g : ℝ → ℝ := fun s =>
    -((z ^ 2 - s ^ 2) ^ 2) / 8 * Real.log ((z + s) / (z - s)) + z ^ 3 * s / 4 + z * s ^ 3 / 4
  have heq : PFun z =ᶠ[nhds t] g := by
    have hopen : Set.Iio z ∈ nhds t := Iio_mem_nhds htz
    filter_upwards [hopen] with s hs
    have hne : s ≠ z := ne_of_lt hs
    simp [PFun, g, hne]
  refine (HasDerivAt.congr_of_eventuallyEq ?_ heq)
  have hd_ratio : HasDerivAt (fun s => (z + s) / (z - s))
      ((1 * (z - t) - (z + t) * (-1)) / (z - t) ^ 2) t := by
    have h0 := ((hasDerivAt_const t z).add (hasDerivAt_id' t)).div
      ((hasDerivAt_const t z).sub (hasDerivAt_id' t)) hsub.ne'
    convert h0 using 1
    simp
  have hd_log : HasDerivAt (fun s => Real.log ((z + s) / (z - s)))
      (((1 * (z - t) - (z + t) * (-1)) / (z - t) ^ 2) / ((z + t) / (z - t))) t :=
    hd_ratio.log hdiv_pos.ne'
  have hd_pre : HasDerivAt (fun s => -((z ^ 2 - s ^ 2) ^ 2) / 8)
      (t * (z ^ 2 - t ^ 2) / 2) t := by
    have hsq : HasDerivAt (fun s : ℝ => z ^ 2 - s ^ 2) (-(2 * t)) t := by
      have := (hasDerivAt_const t (z ^ 2)).sub (hasDerivAt_pow 2 t)
      convert this using 1; ring
    have := ((hsq.pow 2).neg).div_const 8
    convert this using 1; ring
  have hd_lin1 : HasDerivAt (fun s => z ^ 3 * s / 4) (z ^ 3 / 4) t := by
    have := ((hasDerivAt_id t).const_mul (z ^ 3)).div_const 4
    simpa using this
  have hd_lin2 : HasDerivAt (fun s => z * s ^ 3 / 4) (3 * z * t ^ 2 / 4) t := by
    have := (((hasDerivAt_pow 3 t).const_mul z).div_const 4)
    convert this using 1; ring
  have hsum := ((hd_pre.mul hd_log).add hd_lin1).add hd_lin2
  convert hsum using 1
  unfold HFun
  field_simp [hsub.ne', hzt.ne']
  ring

private lemma tendsto_mul_log_zero_right :
    Filter.Tendsto (fun u : ℝ => u * Real.log u) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  have hbound : ∀ u ∈ Set.Ioo (0 : ℝ) 1, ‖u * Real.log u‖ ≤ 2 * Real.sqrt u := by
    intro u hu
    have hu0 : 0 < u := hu.1
    have hu1 : u < 1 := hu.2
    have hlog_neg : Real.log u ≤ 0 := Real.log_nonpos hu0.le hu1.le
    rw [Real.norm_eq_abs, abs_of_nonpos (mul_nonpos_of_nonneg_of_nonpos hu0.le hlog_neg)]
    have hsq0 : 0 < Real.sqrt u := Real.sqrt_pos.mpr hu0
    have hinv : Real.log (1 / Real.sqrt u) ≤ 1 / Real.sqrt u - 1 :=
      Real.log_le_sub_one_of_pos (div_pos one_pos hsq0)
    have hlog_eq : -Real.log u = 2 * Real.log (1 / Real.sqrt u) := by
      rw [Real.log_div one_ne_zero hsq0.ne', Real.log_one, zero_sub,
        Real.log_sqrt hu0.le]
      ring
    have h1 : -(u * Real.log u) = 2 * u * Real.log (1 / Real.sqrt u) := by
      rw [← mul_neg, hlog_eq]; ring
    rw [h1]
    have h2 : 2 * u * Real.log (1 / Real.sqrt u) ≤ 2 * u * (1 / Real.sqrt u) := by
      refine mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have h3 : 2 * u * (1 / Real.sqrt u) = 2 * Real.sqrt u := by
      have hsq : Real.sqrt u * Real.sqrt u = u := Real.mul_self_sqrt hu0.le
      field_simp [hsq0.ne']
      linarith
    linarith
  refine squeeze_zero_norm' (a := fun u : ℝ => 2 * Real.sqrt u) ?_ ?_
  · have hmem : Set.Ioo (0 : ℝ) 1 ∈ nhdsWithin (0 : ℝ) (Set.Ioi 0) :=
      Ioo_mem_nhdsGT one_pos
    filter_upwards [hmem] with u hu using hbound u hu
  · have hcont : ContinuousAt (fun u : ℝ => 2 * Real.sqrt u) 0 :=
      (continuous_const.mul Real.continuous_sqrt).continuousAt
    simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds

private lemma continuousOn_PFun {z : ℝ} (hz : 0 < z) :
    ContinuousOn (PFun z) (Set.Icc 0 z) := by
  intro t ht
  by_cases htz : t < z
  · have hhd := hasDerivAt_PFun htz (by linarith [ht.1])
    exact hhd.continuousAt.continuousWithinAt
  · have heq : t = z := le_antisymm ht.2 (not_lt.mp htz)
    subst t
    rw [ContinuousWithinAt, PFun, if_pos rfl]
    -- Show PFun z s → z^4 / 2 as s → z within Icc 0 z
    have hmain : Filter.Tendsto
        (fun s : ℝ => -((z ^ 2 - s ^ 2) ^ 2) / 8 * Real.log ((z + s) / (z - s)) +
          z ^ 3 * s / 4 + z * s ^ 3 / 4)
        (nhdsWithin z (Set.Ico 0 z)) (nhds (z ^ 4 / 2)) := by
      have hlog_part : Filter.Tendsto
          (fun s : ℝ => -((z ^ 2 - s ^ 2) ^ 2) / 8 * Real.log ((z + s) / (z - s)))
          (nhdsWithin z (Set.Ico 0 z)) (nhds 0) := by
        have hrew : ∀ s ∈ Set.Ico (0 : ℝ) z,
            -((z ^ 2 - s ^ 2) ^ 2) / 8 * Real.log ((z + s) / (z - s)) =
              (-(z + s) ^ 2 * (z - s) / 8) *
                ((z - s) * Real.log (z + s) - (z - s) * Real.log (z - s)) := by
          intro s hs
          have hsub : 0 < z - s := sub_pos.mpr hs.2
          have hadd : 0 < z + s := by linarith [hs.1]
          rw [Real.log_div hadd.ne' hsub.ne']
          ring
        refine Filter.Tendsto.congr' (Filter.eventuallyEq_of_mem self_mem_nhdsWithin fun s hs => (hrew s hs).symm) ?_
        have hf1 : Filter.Tendsto (fun s : ℝ => -(z + s) ^ 2 * (z - s) / 8)
            (nhdsWithin z (Set.Ico 0 z)) (nhds 0) := by
          have hc : Continuous (fun s : ℝ => -(z + s) ^ 2 * (z - s) / 8) := by fun_prop
          have h0 : -(z + z) ^ 2 * (z - z) / 8 = 0 := by ring
          rw [← h0]; exact hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
        have hf2 : Filter.Tendsto (fun s : ℝ => (z - s) * Real.log (z + s))
            (nhdsWithin z (Set.Ico 0 z)) (nhds 0) := by
          have hc : ContinuousAt (fun s : ℝ => (z - s) * Real.log (z + s)) z := by
            refine (continuousAt_const.sub continuousAt_id).mul ?_
            exact Real.continuousAt_log (by linarith) |>.comp (continuousAt_const.add continuousAt_id)
          have h0 : (z - z) * Real.log (z + z) = 0 := by ring
          rw [← h0]; exact hc.tendsto.mono_left nhdsWithin_le_nhds
        have hf3 : Filter.Tendsto (fun s : ℝ => (z - s) * Real.log (z - s))
            (nhdsWithin z (Set.Ico 0 z)) (nhds 0) := by
          have hmap : Filter.Tendsto (fun s : ℝ => z - s)
              (nhdsWithin z (Set.Ico 0 z)) (nhdsWithin 0 (Set.Ioi 0)) := by
            rw [tendsto_nhdsWithin_iff]
            refine ⟨?_, Filter.eventually_of_mem self_mem_nhdsWithin fun s hs => sub_pos.mpr hs.2⟩
            have hc : ContinuousAt (fun s : ℝ => z - s) z := continuousAt_const.sub continuousAt_id
            simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
          exact tendsto_mul_log_zero_right.comp hmap
        simpa using hf1.mul (hf2.sub hf3)
      have hpoly : Filter.Tendsto (fun s : ℝ => z ^ 3 * s / 4 + z * s ^ 3 / 4)
          (nhdsWithin z (Set.Ico 0 z)) (nhds (z ^ 4 / 2)) := by
        have hc : Continuous (fun s : ℝ => z ^ 3 * s / 4 + z * s ^ 3 / 4) := by fun_prop
        have h0 : z ^ 3 * z / 4 + z * z ^ 3 / 4 = z ^ 4 / 2 := by ring
        rw [← h0]; exact hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      have hsum := hlog_part.add hpoly
      simpa only [zero_add, add_assoc] using hsum
    -- Upgrade from nhdsWithin z (Ico 0 z) to nhdsWithin z (Icc 0 z)
    rw [Metric.tendsto_nhdsWithin_nhds] at hmain ⊢
    intro ε hε
    obtain ⟨δ, hδ, hball⟩ := hmain ε hε
    refine ⟨δ, hδ, fun s hs hdist => ?_⟩
    by_cases hsz : s = z
    · subst hsz; simp [PFun, hε]
    · have hsIco : s ∈ Set.Ico 0 z := ⟨hs.1, lt_of_le_of_ne hs.2 hsz⟩
      have hP : PFun z s = -((z ^ 2 - s ^ 2) ^ 2) / 8 * Real.log ((z + s) / (z - s)) +
          z ^ 3 * s / 4 + z * s ^ 3 / 4 := by simp [PFun, hsz]
      rw [hP]
      exact hball hsIco hdist

private lemma continuousOn_t_mul_HFun {z : ℝ} (hz : 0 < z) :
    ContinuousOn (fun t : ℝ => if t = z then z ^ 3 else t * HFun t z) (Set.Icc 0 z) := by
  intro t ht
  by_cases htz : t < z
  · have hopen : Set.Iio z ∈ nhds t := Iio_mem_nhds htz
    have heq : (fun s : ℝ => if s = z then z ^ 3 else s * HFun s z) =ᶠ[nhds t]
        (fun s : ℝ => s * HFun s z) := by
      filter_upwards [hopen] with s hs
      rw [if_neg (ne_of_lt hs)]
    refine ContinuousAt.continuousWithinAt ?_
    refine ContinuousAt.congr ?_ heq.symm
    unfold HFun
    have hsub : 0 < z - t := sub_pos.mpr htz
    have hadd : 0 < z + t := by linarith [ht.1]
    have hrat_cont : ContinuousAt (fun s : ℝ => (z + s) / (z - s)) t :=
      (continuousAt_const.add continuousAt_id).div
        (continuousAt_const.sub continuousAt_id) hsub.ne'
    have hlog_cont : ContinuousAt (fun s : ℝ => Real.log ((z + s) / (z - s))) t :=
      hrat_cont.log (div_pos hadd hsub).ne'
    have hpre_cont : ContinuousAt (fun s : ℝ => (z ^ 2 - s ^ 2) / 2) t :=
      (continuousAt_const.sub (continuousAt_id.pow 2)).div_const 2
    exact continuousAt_id.mul ((hpre_cont.mul hlog_cont).add (continuousAt_id.mul continuousAt_const))
  · have heq : t = z := le_antisymm ht.2 (not_lt.mp htz)
    subst t
    rw [ContinuousWithinAt, if_pos rfl]
    have hmain : Filter.Tendsto (fun s : ℝ => s * HFun s z)
        (nhdsWithin z (Set.Ico 0 z)) (nhds (z ^ 3)) := by
      have hrew : ∀ s ∈ Set.Ico (0 : ℝ) z,
          s * HFun s z = (s * (z + s) / 2) *
            ((z - s) * Real.log (z + s) - (z - s) * Real.log (z - s)) + s ^ 2 * z := by
        intro s hs
        have hsub : 0 < z - s := sub_pos.mpr hs.2
        have hadd : 0 < z + s := by linarith [hs.1]
        unfold HFun
        rw [Real.log_div hadd.ne' hsub.ne']
        ring
      refine Filter.Tendsto.congr' (Filter.eventuallyEq_of_mem self_mem_nhdsWithin fun s hs => (hrew s hs).symm) ?_
      have hf1 : Filter.Tendsto (fun s : ℝ => s * (z + s) / 2)
          (nhdsWithin z (Set.Ico 0 z)) (nhds (z ^ 2)) := by
        have hc : Continuous (fun s : ℝ => s * (z + s) / 2) := by fun_prop
        have h0 : z * (z + z) / 2 = z ^ 2 := by ring
        rw [← h0]; exact hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      have hf2 : Filter.Tendsto (fun s : ℝ => (z - s) * Real.log (z + s))
          (nhdsWithin z (Set.Ico 0 z)) (nhds 0) := by
        have hc : ContinuousAt (fun s : ℝ => (z - s) * Real.log (z + s)) z := by
          refine (continuousAt_const.sub continuousAt_id).mul ?_
          exact (Real.continuousAt_log (by linarith)).comp (continuousAt_const.add continuousAt_id)
        have h0 : (z - z) * Real.log (z + z) = 0 := by ring
        rw [← h0]; exact hc.tendsto.mono_left nhdsWithin_le_nhds
      have hf3 : Filter.Tendsto (fun s : ℝ => (z - s) * Real.log (z - s))
          (nhdsWithin z (Set.Ico 0 z)) (nhds 0) := by
        have hmap : Filter.Tendsto (fun s : ℝ => z - s)
            (nhdsWithin z (Set.Ico 0 z)) (nhdsWithin 0 (Set.Ioi 0)) := by
          rw [tendsto_nhdsWithin_iff]
          refine ⟨?_, Filter.eventually_of_mem self_mem_nhdsWithin fun s hs => sub_pos.mpr hs.2⟩
          have hc : ContinuousAt (fun s : ℝ => z - s) z := continuousAt_const.sub continuousAt_id
          simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
        exact tendsto_mul_log_zero_right.comp hmap
      have hpoly : Filter.Tendsto (fun s : ℝ => s ^ 2 * z)
          (nhdsWithin z (Set.Ico 0 z)) (nhds (z ^ 3)) := by
        have hc : Continuous (fun s : ℝ => s ^ 2 * z) := by fun_prop
        have h0 : z ^ 2 * z = z ^ 3 := by ring
        rw [← h0]; exact hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      have hsum := (hf1.mul (hf2.sub hf3)).add hpoly
      simpa using hsum
    rw [Metric.tendsto_nhdsWithin_nhds] at hmain ⊢
    intro ε hε
    obtain ⟨δ, hδ, hball⟩ := hmain ε hε
    refine ⟨δ, hδ, fun s hs hdist => ?_⟩
    by_cases hsz : s = z
    · subst hsz; simp [hε]
    · rw [if_neg hsz]
      exact hball ⟨hs.1, lt_of_le_of_ne hs.2 hsz⟩ hdist

private lemma integral_t_mul_HFun {z c d : ℝ} (hz : 0 < z) (hc : 0 ≤ c) (hcd : c ≤ d) (hdz : d ≤ z) :
    (∫ t in c..d, t * HFun t z) = PFun z d - PFun z c := by
  let g : ℝ → ℝ := fun t => if t = z then z ^ 3 else t * HFun t z
  have hcont_g : ContinuousOn g (Set.Icc c d) :=
    (continuousOn_t_mul_HFun hz).mono (Set.Icc_subset_Icc hc hdz)
  have hint_g : IntervalIntegrable g volume c d :=
    hcont_g.intervalIntegrable_of_Icc hcd
  have hae : ∀ᵐ t ∂volume, t ∈ Set.uIoc c d → t * HFun t z = g t := by
    have hne : ∀ᵐ t ∂volume, t ≠ z := by
      have : ({z} : Set ℝ)ᶜ ∈ ae volume := by
        rw [mem_ae_iff, compl_compl]
        exact measure_singleton z
      filter_upwards [this] with t ht using ht
    filter_upwards [hne] with t ht _
    simp [g, ht]
  rw [intervalIntegral.integral_congr_ae hae]
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hcd
    ((continuousOn_PFun hz).mono (Set.Icc_subset_Icc hc hdz)) ?_ hint_g
  intro t ht
  have htz : t < z := lt_of_lt_of_le ht.2 hdz
  have hzt : 0 < z + t := by linarith [ht.1]
  have hgt : g t = t * HFun t z := if_neg (ne_of_lt htz)
  rw [hgt]
  exact hasDerivAt_PFun htz hzt

private lemma integral_t_mul_col {τ c d : ℝ} (hτ0 : 0 < τ) (hτ1 : τ ≤ 1)
    (hc : 0 ≤ c) (hcd : c ≤ d) (hdτ : d ≤ τ) :
    (∫ t in c..d, t * (∫ z in τ..(1 : ℝ), z * Real.log ((z + t) / (z - t)))) =
      (PFun 1 d - PFun τ d) - (PFun 1 c - PFun τ c) := by
  have hae : ∀ᵐ t ∂volume, t ∈ Set.uIoc c d →
      t * (∫ z in τ..(1 : ℝ), z * Real.log ((z + t) / (z - t))) =
        t * HFun t 1 - t * HFun t τ := by
    have hne : ∀ᵐ t ∂volume, t ≠ τ := by
      have : ({τ} : Set ℝ)ᶜ ∈ ae volume := by
        rw [mem_ae_iff, compl_compl]; exact measure_singleton τ
      filter_upwards [this] with t ht using ht
    filter_upwards [hne] with t ht hmem
    rw [Set.uIoc_of_le hcd] at hmem
    have ht0 : 0 ≤ t := le_trans hc hmem.1.le
    have htτ : t < τ := lt_of_le_of_ne (le_trans hmem.2 hdτ) ht
    rw [col_eq_HFun_sub hτ1 ht0 htτ, mul_sub]
  rw [intervalIntegral.integral_congr_ae hae]
  have hint1 : IntervalIntegrable (fun t => t * HFun t 1) volume c d := by
    let g1 : ℝ → ℝ := fun t => if t = 1 then (1 : ℝ) ^ 3 else t * HFun t 1
    have h1 : IntervalIntegrable g1 volume c d :=
      ((continuousOn_t_mul_HFun one_pos).mono (Set.Icc_subset_Icc hc (le_trans hdτ hτ1))).intervalIntegrable_of_Icc hcd
    refine h1.congr_ae ?_
    have hne : ∀ᵐ t : ℝ ∂volume, t ≠ (1 : ℝ) := by
      rw [ae_iff]; simp
    filter_upwards [ae_restrict_of_ae hne] with t ht
    simp [g1, ht]
  have hint2 : IntervalIntegrable (fun t => t * HFun t τ) volume c d := by
    let g2 : ℝ → ℝ := fun t => if t = τ then τ ^ 3 else t * HFun t τ
    have h2 : IntervalIntegrable g2 volume c d :=
      ((continuousOn_t_mul_HFun hτ0).mono (Set.Icc_subset_Icc hc hdτ)).intervalIntegrable_of_Icc hcd
    refine h2.congr_ae ?_
    have hne : ∀ᵐ t : ℝ ∂volume, t ≠ τ := by
      rw [ae_iff]; simp
    filter_upwards [ae_restrict_of_ae hne] with t ht
    simp [g2, ht]
  rw [intervalIntegral.integral_sub hint1 hint2,
    integral_t_mul_HFun one_pos hc hcd (le_trans hdτ hτ1),
    integral_t_mul_HFun hτ0 hc hcd hdτ]
  ring

private lemma PFun_zero (z : ℝ) (hz : 0 < z) : PFun z 0 = 0 := by
  unfold PFun
  rw [if_neg hz.ne]
  simp

private lemma integral_sq_const (c d C : ℝ) :
    (∫ t in c..d, t ^ 2 * C) = C * (d ^ 3 - c ^ 3) / 3 := by
  have hderiv : ∀ x ∈ Set.uIcc c d, HasDerivAt (fun t : ℝ => C * t ^ 3 / 3) (x ^ 2 * C) x := by
    intro x _
    have h0 := ((hasDerivAt_pow 3 x).const_mul C).div_const 3
    convert h0 using 1; ring
  have hint : IntervalIntegrable (fun t : ℝ => t ^ 2 * C) volume c d :=
    ((continuous_pow 2).mul continuous_const).intervalIntegrable c d
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  ring

set_option maxHeartbeats 1200000 in
theorem Conjectures.Tfc.Tf140 : (by
    classical
    exact
    let A := (125/27 : ℝ); let B := (125/8 : ℝ);
    let τ := (88711/124984 : ℝ)^(1/3 : ℝ);
    let a := (147987/249968 : ℝ)^(1/3 : ℝ);
    let b := (64/919 : ℝ)^(1/3 : ℝ);
    let f := fun t : ℝ => if t < a then A else if t < τ then 1 else 0;
    let g := fun t : ℝ => if t < b then B else if t < 1 then 1 else 0;
    let e := fun t : ℝ => if t < b then (556/475 : ℝ) else
      if t < a then 761/1225 else 5/9;
    let col := fun t : ℝ => ∫ z in τ..(1:ℝ), z*Real.log ((z+t)/(z-t));
    let E := fun (s : ℝ → ℝ) => ∫ t in (0:ℝ)..τ, t^2*s t*e t;
    let G := fun (s : ℝ → ℝ) => ∫ t in (0:ℝ)..τ, t*s t*col t;
    let MOM := fun (s : ℝ → ℝ) (R k : ℝ) => ∫ t in (0:ℝ)..R, t^2*(s t)^k;
    let radius := (2887/1000)*(E f-E g)/G f;
    MOM f τ (1/3) = MOM g 1 (1/3) ∧ MOM f τ (5/3) = 7*MOM f τ (1/3) ∧
    MOM g 1 (5/3) = 7*MOM g 1 (1/3) ∧
    1 < radius ∧ (∀ ℓ : ℝ, 0 < ℓ → (ℓ^4*G f = (2887/1000)*ℓ^3*(E f-E g) ↔ ℓ = radius)) ∧
    0 < E g*G f-E f*G g) := by
  intro A B τ a b f g e col E G MOM radius
  -- Basic cubes and ordering 0 < b < a < τ < 1
  have hτ3 : τ ^ 3 = 88711 / 124984 := by
    dsimp only [τ]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    norm_num
  have ha3 : a ^ 3 = 147987 / 249968 := by
    dsimp only [a]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    norm_num
  have hb3 : b ^ 3 = 64 / 919 := by
    dsimp only [b]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    norm_num
  have hb_pos : 0 < b := Real.rpow_pos_of_pos (by norm_num) _
  have ha_pos : 0 < a := Real.rpow_pos_of_pos (by norm_num) _
  have hτ_pos : 0 < τ := Real.rpow_pos_of_pos (by norm_num) _
  have hba : b < a := Real.rpow_lt_rpow (by norm_num) (by norm_num) (by norm_num)
  have haτ : a < τ := Real.rpow_lt_rpow (by norm_num) (by norm_num) (by norm_num)
  have hτ1 : τ < 1 := by
    have : τ < (1 : ℝ) ^ (1 / 3 : ℝ) := Real.rpow_lt_rpow (by norm_num) (by norm_num) (by norm_num)
    simpa using this
  -- Exact powers of A = (5/3)^3 and B = (5/2)^3
  have hA13 : A ^ (1 / 3 : ℝ) = 5 / 3 := by
    have hAeq : A = (5 / 3 : ℝ) ^ (3 : ℕ) := by dsimp only [A]; norm_num
    rw [hAeq, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
  have hA53 : A ^ (5 / 3 : ℝ) = 3125 / 243 := by
    have hAeq : A = (5 / 3 : ℝ) ^ (3 : ℕ) := by dsimp only [A]; norm_num
    rw [hAeq, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    norm_num
  have hB13 : B ^ (1 / 3 : ℝ) = 5 / 2 := by
    have hBeq : B = (5 / 2 : ℝ) ^ (3 : ℕ) := by dsimp only [B]; norm_num
    rw [hBeq, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
  have hB53 : B ^ (5 / 3 : ℝ) = 3125 / 32 := by
    have hBeq : B = (5 / 2 : ℝ) ^ (3 : ℕ) := by dsimp only [B]; norm_num
    rw [hBeq, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    norm_num
  -- Helper for integrating piecewise functions equal to a constant on Ioo c d
  have hint_piece : ∀ (h : ℝ → ℝ) (c d C : ℝ), c ≤ d →
      (∀ t ∈ Set.Ioo c d, h t = t ^ 2 * C) →
      IntervalIntegrable h volume c d ∧ (∫ t in c..d, h t) = C * (d ^ 3 - c ^ 3) / 3 := by
    intro h c d C hcd hEq
    have hae : ∀ᵐ t ∂volume, t ∈ Set.uIoc c d → h t = t ^ 2 * C := by
      have hne : ∀ᵐ t ∂volume, t ≠ d := by rw [ae_iff]; simp
      filter_upwards [hne] with t ht hmem
      rw [Set.uIoc_of_le hcd] at hmem
      exact hEq t ⟨hmem.1, lt_of_le_of_ne hmem.2 ht⟩
    have hint_c : IntervalIntegrable (fun t : ℝ => t ^ 2 * C) volume c d :=
      ((continuous_pow 2).mul continuous_const).intervalIntegrable c d
    have hint_h : IntervalIntegrable h volume c d := by
      refine hint_c.congr_ae ?_
      have hne : ∀ᵐ t ∂volume, t ≠ d := by rw [ae_iff]; simp
      filter_upwards [ae_restrict_mem measurableSet_uIoc, ae_restrict_of_ae hne] with t hmem ht
      rw [Set.uIoc_of_le hcd] at hmem
      exact (hEq t ⟨hmem.1, lt_of_le_of_ne hmem.2 ht⟩).symm
    exact ⟨hint_h, by rw [intervalIntegral.integral_congr_ae hae, integral_sq_const]⟩
  -- Compute MOM f τ k and MOM g 1 k
  have hMOM_f : ∀ k : ℝ, MOM f τ k = (A ^ k * a ^ 3 + (τ ^ 3 - a ^ 3)) / 3 := by
    intro k
    dsimp only [MOM]
    have h1 := hint_piece (fun t => t ^ 2 * (f t) ^ k) 0 a (A ^ k) ha_pos.le fun t ht => by
      simp [f, ht.2]
    have h2 := hint_piece (fun t => t ^ 2 * (f t) ^ k) a τ 1 haτ.le fun t ht => by
      have hna : ¬ t < a := not_lt.mpr ht.1.le
      simp [f, hna, ht.2]
    rw [← intervalIntegral.integral_add_adjacent_intervals h1.1 h2.1, h1.2, h2.2]
    ring
  have hMOM_g : ∀ k : ℝ, MOM g 1 k = (B ^ k * b ^ 3 + (1 - b ^ 3)) / 3 := by
    intro k
    dsimp only [MOM]
    have h1 := hint_piece (fun t => t ^ 2 * (g t) ^ k) 0 b (B ^ k) hb_pos.le fun t ht => by
      simp [g, ht.2]
    have h2 := hint_piece (fun t => t ^ 2 * (g t) ^ k) b 1 1 (by linarith) fun t ht => by
      have hnb : ¬ t < b := not_lt.mpr ht.1.le
      simp [g, hnb, ht.2]
    rw [← intervalIntegral.integral_add_adjacent_intervals h1.1 h2.1, h1.2, h2.2]
    ring
  have hM1 : MOM f τ (1 / 3) = MOM g 1 (1 / 3) := by
    rw [hMOM_f, hMOM_g, hA13, hB13, hτ3, ha3, hb3]; norm_num
  have hM2 : MOM f τ (5 / 3) = 7 * MOM f τ (1 / 3) := by
    rw [hMOM_f, hMOM_f, hA53, hA13, hτ3, ha3]; norm_num
  have hM3 : MOM g 1 (5 / 3) = 7 * MOM g 1 (1 / 3) := by
    rw [hMOM_g, hMOM_g, hB53, hB13, hb3]; norm_num
  -- Compute E f and E g exactly
  have hEf : E f = 3055646585 / 4712584212 := by
    dsimp only [E]
    have h1 := hint_piece (fun t => t ^ 2 * f t * e t) 0 b (A * (556 / 475)) hb_pos.le fun t ht => by
      have hta : t < a := lt_trans ht.2 hba
      simp only [f, e, if_pos hta, if_pos ht.2]; ring
    have h2 := hint_piece (fun t => t ^ 2 * f t * e t) b a (A * (761 / 1225)) hba.le fun t ht => by
      have hnb : ¬ t < b := not_lt.mpr ht.1.le
      simp only [f, e, if_pos ht.2, if_neg hnb]; ring
    have h3 := hint_piece (fun t => t ^ 2 * f t * e t) a τ (5 / 9) haτ.le fun t ht => by
      have hna : ¬ t < a := not_lt.mpr ht.1.le
      have hnb : ¬ t < b := not_lt.mpr (le_trans hba.le ht.1.le)
      simp only [f, e, if_neg hna, if_neg hnb, if_pos ht.2]; ring
    rw [← intervalIntegral.integral_add_adjacent_intervals (h1.1.trans h2.1) h3.1,
      ← intervalIntegral.integral_add_adjacent_intervals h1.1 h2.1,
      h1.2, h2.2, h3.2, hτ3, ha3, hb3]
    dsimp only [A]; norm_num
  have hEg : E g = 43555592987 / 78543070200 := by
    dsimp only [E]
    have h1 := hint_piece (fun t => t ^ 2 * g t * e t) 0 b (B * (556 / 475)) hb_pos.le fun t ht => by
      simp only [g, e, if_pos ht.2]; ring
    have h2 := hint_piece (fun t => t ^ 2 * g t * e t) b a (761 / 1225) hba.le fun t ht => by
      have hnb : ¬ t < b := not_lt.mpr ht.1.le
      have ht1 : t < 1 := lt_trans ht.2 (lt_trans haτ hτ1)
      simp only [g, e, if_neg hnb, if_pos ht1, if_pos ht.2]; ring
    have h3 := hint_piece (fun t => t ^ 2 * g t * e t) a τ (5 / 9) haτ.le fun t ht => by
      have hna : ¬ t < a := not_lt.mpr ht.1.le
      have hnb : ¬ t < b := not_lt.mpr (le_trans hba.le ht.1.le)
      have ht1 : t < 1 := lt_trans ht.2 hτ1
      simp only [g, e, if_neg hna, if_neg hnb, if_pos ht1]; ring
    rw [← intervalIntegral.integral_add_adjacent_intervals (h1.1.trans h2.1) h3.1,
      ← intervalIntegral.integral_add_adjacent_intervals h1.1 h2.1,
      h1.2, h2.2, h3.2, hτ3, ha3, hb3]
    dsimp only [B]; norm_num
  -- Compute G f and G g in exact closed form via I(R) = PFun 1 R - PFun τ R
  let I : ℝ → ℝ := fun R => PFun 1 R - PFun τ R
  have hint_col : ∀ (s : ℝ → ℝ) (c d C : ℝ), 0 ≤ c → c ≤ d → d ≤ τ →
      (∀ t ∈ Set.Ioo c d, s t = C) →
      IntervalIntegrable (fun t => t * s t * col t) volume c d ∧
        (∫ t in c..d, t * s t * col t) = C * (I d - I c) := by
    intro s c d C hc hcd hdτ hsEq
    have hbase_int : IntervalIntegrable (fun t => t * col t) volume c d := by
      have h1 : IntervalIntegrable (fun t => t * HFun t 1 - t * HFun t τ) volume c d := by
        have ha1 : IntervalIntegrable (fun t => t * HFun t 1) volume c d := by
          let g1 : ℝ → ℝ := fun t => if t = 1 then (1 : ℝ) ^ 3 else t * HFun t 1
          refine (((continuousOn_t_mul_HFun one_pos).mono
            (Set.Icc_subset_Icc hc (le_trans hdτ hτ1.le))).intervalIntegrable_of_Icc hcd).congr_ae ?_
          have hne : ∀ᵐ t : ℝ ∂volume, t ≠ (1 : ℝ) := by rw [ae_iff]; simp
          filter_upwards [ae_restrict_of_ae hne] with t ht; simp [g1, ht]
        have ha2 : IntervalIntegrable (fun t => t * HFun t τ) volume c d := by
          let g2 : ℝ → ℝ := fun t => if t = τ then τ ^ 3 else t * HFun t τ
          refine (((continuousOn_t_mul_HFun hτ_pos).mono
            (Set.Icc_subset_Icc hc hdτ)).intervalIntegrable_of_Icc hcd).congr_ae ?_
          have hne : ∀ᵐ t : ℝ ∂volume, t ≠ τ := by rw [ae_iff]; simp
          filter_upwards [ae_restrict_of_ae hne] with t ht; simp [g2, ht]
        exact ha1.sub ha2
      refine h1.congr_ae ?_
      have hne : ∀ᵐ t ∂volume, t ≠ τ := by rw [ae_iff]; simp
      filter_upwards [ae_restrict_mem measurableSet_uIoc, ae_restrict_of_ae hne] with t hmem ht
      rw [Set.uIoc_of_le hcd] at hmem
      have ht0 : 0 ≤ t := le_trans hc hmem.1.le
      have htτ : t < τ := lt_of_le_of_ne (le_trans hmem.2 hdτ) ht
      dsimp only [col]
      rw [col_eq_HFun_sub hτ1.le ht0 htτ, mul_sub]
    have hC_int : IntervalIntegrable (fun t => C * (t * col t)) volume c d :=
      hbase_int.const_mul C
    have hae_s : ∀ᵐ t ∂volume, t ∈ Set.uIoc c d → t * s t * col t = C * (t * col t) := by
      have hne : ∀ᵐ t ∂volume, t ≠ d := by rw [ae_iff]; simp
      filter_upwards [hne] with t ht hmem
      rw [Set.uIoc_of_le hcd] at hmem
      rw [hsEq t ⟨hmem.1, lt_of_le_of_ne hmem.2 ht⟩]; ring
    have hint_s : IntervalIntegrable (fun t => t * s t * col t) volume c d := by
      refine hC_int.congr_ae ?_
      have hne : ∀ᵐ t ∂volume, t ≠ d := by rw [ae_iff]; simp
      filter_upwards [ae_restrict_mem measurableSet_uIoc, ae_restrict_of_ae hne] with t hmem ht
      rw [Set.uIoc_of_le hcd] at hmem
      rw [hsEq t ⟨hmem.1, lt_of_le_of_ne hmem.2 ht⟩]; ring
    refine ⟨hint_s, ?_⟩
    rw [intervalIntegral.integral_congr_ae hae_s, intervalIntegral.integral_const_mul]
    congr 1
    exact integral_t_mul_col hτ_pos hτ1.le hc hcd hdτ
  have hI0 : I 0 = 0 := by
    simp only [I, PFun_zero 1 one_pos, PFun_zero τ hτ_pos, sub_self]
  have hGf_eq : G f = (A - 1) * I a + I τ := by
    dsimp only [G]
    have h1 := hint_col f 0 a A le_rfl ha_pos.le haτ.le fun t ht => by simp [f, ht.2]
    have h2 := hint_col f a τ 1 ha_pos.le haτ.le le_rfl fun t ht => by
      have hna : ¬ t < a := not_lt.mpr ht.1.le
      simp [f, hna, ht.2]
    rw [← intervalIntegral.integral_add_adjacent_intervals h1.1 h2.1, h1.2, h2.2, hI0]
    ring
  have hGg_eq : G g = (B - 1) * I b + I τ := by
    dsimp only [G]
    have h1 := hint_col g 0 b B le_rfl hb_pos.le (le_trans hba.le haτ.le) fun t ht => by simp [g, ht.2]
    have h2 := hint_col g b τ 1 hb_pos.le (le_trans hba.le haτ.le) le_rfl fun t ht => by
      have hnb : ¬ t < b := not_lt.mpr ht.1.le
      have ht1 : t < 1 := lt_trans ht.2 hτ1
      simp [g, hnb, ht1]
    rw [← intervalIntegral.integral_add_adjacent_intervals h1.1 h2.1, h1.2, h2.2, hI0]
    ring
  -- 4-decimal rational enclosures for b, a, τ
  have hbL : (4114 / 10000 : ℝ) < b := by
    have h3 : (4114 / 10000 : ℝ) ^ 3 < b ^ 3 := by rw [hb3]; norm_num
    nlinarith only [h3, sq_nonneg (4114 / 10000 - b), hb_pos]
  have hbU : b < (4115 / 10000 : ℝ) := by
    have h3 : b ^ 3 < (4115 / 10000 : ℝ) ^ 3 := by rw [hb3]; norm_num
    nlinarith only [h3, sq_nonneg (4115 / 10000 - b), hb_pos]
  have haL : (8396 / 10000 : ℝ) < a := by
    have h3 : (8396 / 10000 : ℝ) ^ 3 < a ^ 3 := by rw [ha3]; norm_num
    nlinarith only [h3, sq_nonneg (8396 / 10000 - a), ha_pos]
  have haU : a < (8397 / 10000 : ℝ) := by
    have h3 : a ^ 3 < (8397 / 10000 : ℝ) ^ 3 := by rw [ha3]; norm_num
    nlinarith only [h3, sq_nonneg (8397 / 10000 - a), ha_pos]
  have hτL : (8920 / 10000 : ℝ) < τ := by
    have h3 : (8920 / 10000 : ℝ) ^ 3 < τ ^ 3 := by rw [hτ3]; norm_num
    nlinarith only [h3, sq_nonneg (8920 / 10000 - τ), hτ_pos]
  have hτU : τ < (8921 / 10000 : ℝ) := by
    have h3 : τ ^ 3 < (8921 / 10000 : ℝ) ^ 3 := by rw [hτ3]; norm_num
    nlinarith only [h3, sq_nonneg (8921 / 10000 - τ), hτ_pos]
  -- Logarithm bounds for the 5 ratios
  have hL1b_lo : (874 / 1000 : ℝ) < Real.log ((1 + b) / (1 - b)) := by
    have hr : 0 < (1 + b) / (1 - b) := div_pos (by linarith only [hb_pos]) (by linarith only [hbU])
    have hrat : (1 + 4114 / 10000 : ℝ) / (1 - 4114 / 10000) < (1 + b) / (1 - b) := by
      rw [div_lt_div_iff₀ (by norm_num) (by linarith only [hbU])]; linarith only [hbL]
    exact lt_log_of_chain hr (by norm_num) hrat (by norm_num)
      (q1 := 94683 / 100000) (q2 := 5603 / 6250) (q3 := 80367 / 100000) (q4 := 16147 / 25000)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hLtb_hi : Real.log ((τ + b) / (τ - b)) < (1000 / 1000 : ℝ) := by
    have hr : 0 < (τ + b) / (τ - b) := div_pos (by linarith only [hτ_pos, hb_pos]) (by linarith only [hτL, hbU])
    have hrat : (τ + b) / (τ - b) < (8920 / 10000 + 4115 / 10000 : ℝ) / (8920 / 10000 - 4115 / 10000) := by
      rw [div_lt_div_iff₀ (by linarith only [hτL, hbU]) (by norm_num)]; linarith only [hτL, hbU]
    exact log_lt_of_chain hr (by norm_num) hrat
      (q1 := 106449 / 100000) (q2 := 113313 / 100000) (q3 := 64199 / 50000) (q4 := 8243 / 5000)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hL1a_lo : (2439 / 1000 : ℝ) < Real.log ((1 + a) / (1 - a)) := by
    have hr : 0 < (1 + a) / (1 - a) := div_pos (by linarith only [ha_pos]) (by linarith only [haU])
    have hrat : (1 + 8396 / 10000 : ℝ) / (1 - 8396 / 10000) < (1 + a) / (1 - a) := by
      rw [div_lt_div_iff₀ (by norm_num) (by linarith only [haU])]; linarith only [haL]
    exact lt_log_of_chain hr (by norm_num) hrat (by norm_num)
      (q1 := 85859 / 100000) (q2 := 73717 / 100000) (q3 := 54341 / 100000) (q4 := 29529 / 100000)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hL1a_hi : Real.log ((1 + a) / (1 - a)) < (2444 / 1000 : ℝ) := by
    have hr : 0 < (1 + a) / (1 - a) := div_pos (by linarith only [ha_pos]) (by linarith only [haU])
    have hrat : (1 + a) / (1 - a) < (1 + 8397 / 10000 : ℝ) / (1 - 8397 / 10000) := by
      rw [div_lt_div_iff₀ (by linarith only [haU]) (by norm_num)]; linarith only [haU]
    exact log_lt_of_chain hr (by norm_num) hrat
      (q1 := 116501 / 100000) (q2 := 33931 / 25000) (q3 := 18421 / 10000) (q4 := 339333 / 100000)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hLta_lo : (3490 / 1000 : ℝ) < Real.log ((τ + a) / (τ - a)) := by
    have hr : 0 < (τ + a) / (τ - a) := div_pos (by linarith only [hτ_pos, ha_pos]) (by linarith only [hτL, haU])
    have hrat : (8921 / 10000 + 8396 / 10000 : ℝ) / (8921 / 10000 - 8396 / 10000) < (τ + a) / (τ - a) := by
      rw [div_lt_div_iff₀ (by norm_num) (by linarith only [hτL, haU])]; linarith only [hτU, haL]
    exact lt_log_of_chain hr (by norm_num) hrat (by norm_num)
      (q1 := 80393 / 100000) (q2 := 6463 / 10000) (q3 := 4177 / 10000) (q4 := 17447 / 100000)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hLta_hi : Real.log ((τ + a) / (τ - a)) < (3505 / 1000 : ℝ) := by
    have hr : 0 < (τ + a) / (τ - a) := div_pos (by linarith only [hτ_pos, ha_pos]) (by linarith only [hτL, haU])
    have hrat : (τ + a) / (τ - a) < (8920 / 10000 + 8397 / 10000 : ℝ) / (8920 / 10000 - 8397 / 10000) := by
      rw [div_lt_div_iff₀ (by linarith only [hτL, haU]) (by norm_num)]; linarith only [hτL, haU]
    exact log_lt_of_chain hr (by norm_num) hrat
      (q1 := 778 / 625) (q2 := 19369 / 12500) (q3 := 240101 / 100000) (q4 := 144121 / 25000)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hL1t_lo : (2862 / 1000 : ℝ) < Real.log ((1 + τ) / (1 - τ)) := by
    have hr : 0 < (1 + τ) / (1 - τ) := div_pos (by linarith only [hτ_pos]) (by linarith only [hτU])
    have hrat : (1 + 8920 / 10000 : ℝ) / (1 - 8920 / 10000) < (1 + τ) / (1 - τ) := by
      rw [div_lt_div_iff₀ (by norm_num) (by linarith only [hτU])]; linarith only [hτL]
    exact lt_log_of_chain hr (by norm_num) hrat (by norm_num)
      (q1 := 2613 / 3125) (q2 := 17479 / 25000) (q3 := 24441 / 50000) (q4 := 11947 / 50000)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hL1t_hi : Real.log ((1 + τ) / (1 - τ)) < (2868 / 1000 : ℝ) := by
    have hr : 0 < (1 + τ) / (1 - τ) := div_pos (by linarith only [hτ_pos]) (by linarith only [hτU])
    have hrat : (1 + τ) / (1 - τ) < (1 + 8921 / 10000 : ℝ) / (1 - 8921 / 10000) := by
      rw [div_lt_div_iff₀ (by linarith only [hτU]) (by norm_num)]; linarith only [hτU]
    exact log_lt_of_chain hr (by norm_num) hrat
      (q1 := 119627 / 100000) (q2 := 71553 / 50000) (q3 := 204793 / 100000) (q4 := 419401 / 100000)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  -- Bound I b (upper), I a (both), I τ (both)
  have hb2_lo : (4114 / 10000 : ℝ) ^ 2 ≤ b ^ 2 := sq_le_sq_of_nonneg (by norm_num) hbL.le
  have hb2_hi : b ^ 2 ≤ (4115 / 10000 : ℝ) ^ 2 := sq_le_sq_of_nonneg hb_pos.le hbU.le
  have ha2_lo : (8396 / 10000 : ℝ) ^ 2 ≤ a ^ 2 := sq_le_sq_of_nonneg (by norm_num) haL.le
  have ha2_hi : a ^ 2 ≤ (8397 / 10000 : ℝ) ^ 2 := sq_le_sq_of_nonneg ha_pos.le haU.le
  have hτ2_lo : (8920 / 10000 : ℝ) ^ 2 ≤ τ ^ 2 := sq_le_sq_of_nonneg (by norm_num) hτL.le
  have hτ2_hi : τ ^ 2 ≤ (8921 / 10000 : ℝ) ^ 2 := sq_le_sq_of_nonneg hτ_pos.le hτU.le
  have hIb_hi : I b < 55 / 10000 := by
    have hne1 : b ≠ 1 := (lt_trans hba (lt_trans haτ hτ1)).ne
    have hneτ : b ≠ τ := (lt_trans hba haτ).ne
    have hIeq : I b = -(1 - b ^ 2) ^ 2 / 8 * Real.log ((1 + b) / (1 - b)) + b / 4 + b ^ 3 / 4 +
        (τ ^ 2 - b ^ 2) ^ 2 / 8 * Real.log ((τ + b) / (τ - b)) - τ ^ 3 * b / 4 - τ * b ^ 3 / 4 := by
      simp only [I, PFun, if_neg hne1, if_neg hneτ]; ring
    rw [hIeq, hb3, hτ3]
    have h1 : (1 - (4115 / 10000 : ℝ) ^ 2) ^ 2 ≤ (1 - b ^ 2) ^ 2 :=
      sq_le_sq_of_nonneg (by norm_num) (by linarith only [hb2_hi])
    have h2 : (τ ^ 2 - b ^ 2) ^ 2 ≤ ((8921 / 10000 : ℝ) ^ 2 - (4114 / 10000) ^ 2) ^ 2 :=
      sq_le_sq_of_nonneg (by linarith only [hτ2_lo, hb2_hi]) (by linarith only [hτ2_hi, hb2_lo])
    have h3 : (1 - (4115 / 10000 : ℝ) ^ 2) ^ 2 * (874 / 1000) ≤
        (1 - b ^ 2) ^ 2 * Real.log ((1 + b) / (1 - b)) :=
      mul_le_mul h1 hL1b_lo.le (by norm_num) (sq_nonneg _)
    have h4 : (τ ^ 2 - b ^ 2) ^ 2 * Real.log ((τ + b) / (τ - b)) ≤
        ((8921 / 10000 : ℝ) ^ 2 - (4114 / 10000) ^ 2) ^ 2 * (1000 / 1000) := by
      have hlog_nn : 0 ≤ Real.log ((τ + b) / (τ - b)) :=
        Real.log_nonneg (by rw [one_le_div (by linarith only [hτL, hbU])]; linarith only [hb_pos])
      exact mul_le_mul h2 hLtb_hi.le hlog_nn (sq_nonneg _)
    linarith only [h3, h4, hbL, hbU, hτL]
  have hIa_hi : I a < 542 / 10000 := by
    have hne1 : a ≠ 1 := (lt_trans haτ hτ1).ne
    have hneτ : a ≠ τ := haτ.ne
    have hIeq : I a = -(1 - a ^ 2) ^ 2 / 8 * Real.log ((1 + a) / (1 - a)) + a / 4 + a ^ 3 / 4 +
        (τ ^ 2 - a ^ 2) ^ 2 / 8 * Real.log ((τ + a) / (τ - a)) - τ ^ 3 * a / 4 - τ * a ^ 3 / 4 := by
      simp only [I, PFun, if_neg hne1, if_neg hneτ]; ring
    rw [hIeq, ha3, hτ3]
    have h1 : (1 - (8397 / 10000 : ℝ) ^ 2) ^ 2 ≤ (1 - a ^ 2) ^ 2 :=
      sq_le_sq_of_nonneg (by norm_num) (by linarith only [ha2_hi])
    have h2 : (τ ^ 2 - a ^ 2) ^ 2 ≤ ((8921 / 10000 : ℝ) ^ 2 - (8396 / 10000) ^ 2) ^ 2 :=
      sq_le_sq_of_nonneg (by linarith only [hτ2_lo, ha2_hi]) (by linarith only [hτ2_hi, ha2_lo])
    have h3 : (1 - (8397 / 10000 : ℝ) ^ 2) ^ 2 * (2439 / 1000) ≤
        (1 - a ^ 2) ^ 2 * Real.log ((1 + a) / (1 - a)) :=
      mul_le_mul h1 hL1a_lo.le (by norm_num) (sq_nonneg _)
    have h4 : (τ ^ 2 - a ^ 2) ^ 2 * Real.log ((τ + a) / (τ - a)) ≤
        ((8921 / 10000 : ℝ) ^ 2 - (8396 / 10000) ^ 2) ^ 2 * (3505 / 1000) := by
      have hlog_nn : 0 ≤ Real.log ((τ + a) / (τ - a)) :=
        Real.log_nonneg (by rw [one_le_div (by linarith only [hτL, haU])]; linarith only [ha_pos])
      exact mul_le_mul h2 hLta_hi.le hlog_nn (sq_nonneg _)
    linarith only [h3, h4, haL, haU, hτL]
  have hIa_lo : (537 / 10000 : ℝ) < I a := by
    have hne1 : a ≠ 1 := (lt_trans haτ hτ1).ne
    have hneτ : a ≠ τ := haτ.ne
    have hIeq : I a = -(1 - a ^ 2) ^ 2 / 8 * Real.log ((1 + a) / (1 - a)) + a / 4 + a ^ 3 / 4 +
        (τ ^ 2 - a ^ 2) ^ 2 / 8 * Real.log ((τ + a) / (τ - a)) - τ ^ 3 * a / 4 - τ * a ^ 3 / 4 := by
      simp only [I, PFun, if_neg hne1, if_neg hneτ]; ring
    rw [hIeq, ha3, hτ3]
    have h1 : (1 - a ^ 2) ^ 2 ≤ (1 - (8396 / 10000 : ℝ) ^ 2) ^ 2 :=
      sq_le_sq_of_nonneg (by linarith only [ha2_hi]) (by linarith only [ha2_lo])
    have h2 : ((8920 / 10000 : ℝ) ^ 2 - (8397 / 10000) ^ 2) ^ 2 ≤ (τ ^ 2 - a ^ 2) ^ 2 :=
      sq_le_sq_of_nonneg (by norm_num) (by linarith only [hτ2_lo, ha2_hi])
    have h3 : (1 - a ^ 2) ^ 2 * Real.log ((1 + a) / (1 - a)) ≤
        (1 - (8396 / 10000 : ℝ) ^ 2) ^ 2 * (2444 / 1000) := by
      have hlog_nn : 0 ≤ Real.log ((1 + a) / (1 - a)) :=
        Real.log_nonneg (by rw [one_le_div (by linarith only [haU])]; linarith only [ha_pos])
      exact mul_le_mul h1 hL1a_hi.le hlog_nn (sq_nonneg _)
    have h4 : ((8920 / 10000 : ℝ) ^ 2 - (8397 / 10000) ^ 2) ^ 2 * (3490 / 1000) ≤
        (τ ^ 2 - a ^ 2) ^ 2 * Real.log ((τ + a) / (τ - a)) :=
      mul_le_mul h2 hLta_lo.le (by norm_num) (sq_nonneg _)
    linarith only [h3, h4, haL, haU, hτU]
  have hIτ_hi : I τ < 691 / 10000 := by
    have hne1 : τ ≠ 1 := hτ1.ne
    have hIeq : I τ = -(1 - τ ^ 2) ^ 2 / 8 * Real.log ((1 + τ) / (1 - τ)) +
        τ / 4 + τ ^ 3 / 4 - τ ^ 3 * τ / 2 := by
      dsimp only [I]; unfold PFun; rw [if_neg hne1, if_pos rfl]; ring
    rw [hIeq, hτ3]
    have h1 : (1 - (8921 / 10000 : ℝ) ^ 2) ^ 2 ≤ (1 - τ ^ 2) ^ 2 :=
      sq_le_sq_of_nonneg (by norm_num) (by linarith only [hτ2_hi])
    have h3 : (1 - (8921 / 10000 : ℝ) ^ 2) ^ 2 * (2862 / 1000) ≤
        (1 - τ ^ 2) ^ 2 * Real.log ((1 + τ) / (1 - τ)) :=
      mul_le_mul h1 hL1t_lo.le (by norm_num) (sq_nonneg _)
    linarith only [h3, hτL, hτU]
  have hIτ_lo : (687 / 10000 : ℝ) < I τ := by
    have hne1 : τ ≠ 1 := hτ1.ne
    have hIeq : I τ = -(1 - τ ^ 2) ^ 2 / 8 * Real.log ((1 + τ) / (1 - τ)) +
        τ / 4 + τ ^ 3 / 4 - τ ^ 3 * τ / 2 := by
      dsimp only [I]; unfold PFun; rw [if_neg hne1, if_pos rfl]; ring
    rw [hIeq, hτ3]
    have h1 : (1 - τ ^ 2) ^ 2 ≤ (1 - (8920 / 10000 : ℝ) ^ 2) ^ 2 :=
      sq_le_sq_of_nonneg (by linarith only [hτ2_hi]) (by linarith only [hτ2_lo])
    have h3 : (1 - τ ^ 2) ^ 2 * Real.log ((1 + τ) / (1 - τ)) ≤
        (1 - (8920 / 10000 : ℝ) ^ 2) ^ 2 * (2868 / 1000) := by
      have hlog_nn : 0 ≤ Real.log ((1 + τ) / (1 - τ)) :=
        Real.log_nonneg (by rw [one_le_div (by linarith only [hτU])]; linarith only [hτ_pos])
      exact mul_le_mul h1 hL1t_hi.le hlog_nn (sq_nonneg _)
    linarith only [h3, hτL, hτU]
  -- Combine bounds for G f, G g, radius, and determinant
  have hGf_lo : (263 / 1000 : ℝ) < G f := by
    rw [hGf_eq]; dsimp only [A]; linarith only [hIa_lo, hIτ_lo]
  have hGf_hi : G f < (266 / 1000 : ℝ) := by
    rw [hGf_eq]; dsimp only [A]; linarith only [hIa_hi, hIτ_hi]
  have hGg_hi : G g < (150 / 1000 : ℝ) := by
    rw [hGg_eq]; dsimp only [B]; linarith only [hIb_hi, hIτ_hi]
  have hGf_pos : 0 < G f := by linarith only [hGf_lo]
  have hRad_gt : 1 < radius := by
    dsimp only [radius]
    rw [one_lt_div hGf_pos, hEf, hEg]
    linarith only [hGf_hi]
  have hEll : ∀ ℓ : ℝ, 0 < ℓ → (ℓ ^ 4 * G f = (2887 / 1000) * ℓ ^ 3 * (E f - E g) ↔ ℓ = radius) := by
    intro ℓ hℓ
    have hℓ3 : ℓ ^ 3 ≠ 0 := (pow_pos hℓ 3).ne'
    dsimp only [radius]
    constructor
    · intro hEq
      have h1 : ℓ ^ 3 * (ℓ * G f) = ℓ ^ 3 * ((2887 / 1000) * (E f - E g)) := by linarith only [hEq]
      have h2 : ℓ * G f = (2887 / 1000) * (E f - E g) := mul_left_cancel₀ hℓ3 h1
      exact (eq_div_iff hGf_pos.ne').mpr h2
    · intro hEq
      rw [hEq]
      field_simp [hGf_pos.ne']
  have hDet : 0 < E g * G f - E f * G g := by
    rw [hEf, hEg]
    linarith only [hGf_lo, hGg_hi]
  exact ⟨hM1, hM2, hM3, hRad_gt, hEll, hDet⟩

end
