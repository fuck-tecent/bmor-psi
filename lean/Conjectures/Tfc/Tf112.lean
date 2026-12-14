import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

noncomputable section

private def KFun (s : ℝ) : ℝ :=
  if s = 1 then 2 else s + s⁻¹ - (s - s⁻¹) ^ 2 / 2 * Real.log ((s + 1) / (s - 1))

private def FFun (s : ℝ) : ℝ :=
  (1 + s⁻¹ ^ 2) ^ (4 / 3 : ℝ) + s ^ (1 / 3 : ℝ) - s ^ (-8 / 3 : ℝ)

private def GFun (s : ℝ) : ℝ :=
  (1 + s⁻¹ ^ 2) ^ (8 / 3 : ℝ) + s ^ (-7 / 3 : ℝ) - s ^ (-16 / 3 : ℝ)

private def PhiFun (s : ℝ) : ℝ :=
  (FFun s) ^ (7 / 2 : ℝ) * (GFun s) ^ (1 / 2 : ℝ) / (2 + KFun s) ^ 3

private lemma log_ratio_lt {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) :
    Real.log ((1 + u) / (1 - u)) < 2 * u / (1 - u ^ 2) := by
  let g : ℝ → ℝ := fun t => 2 * t / (1 - t ^ 2) - Real.log ((1 + t) / (1 - t))
  have hderiv : ∀ t ∈ Set.Icc (0 : ℝ) u,
      HasDerivAt g (4 * t ^ 2 / (1 - t ^ 2) ^ 2) t := by
    intro t ht
    have ht1 : t < 1 := lt_of_le_of_lt ht.2 hu1
    have h1mt : 0 < 1 - t := sub_pos.mpr ht1
    have h1pt : 0 < 1 + t := by linarith [ht.1]
    have h1mt2 : 1 - t ^ 2 ≠ 0 := by nlinarith
    have d1 : HasDerivAt (fun x : ℝ => 2 * x / (1 - x ^ 2))
        (2 * (1 + t ^ 2) / (1 - t ^ 2) ^ 2) t := by
      have ha : HasDerivAt (fun x : ℝ => 2 * x) 2 t := by
        simpa using (hasDerivAt_id' t).const_mul (2 : ℝ)
      have hb : HasDerivAt (fun x : ℝ => 1 - x ^ 2) (-2 * t) t := by
        have h0 := (hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_pow 2 t)
        convert h0 using 1; ring
      convert ha.div hb h1mt2 using 1
      field_simp [h1mt2]
      ring
    have d2 : HasDerivAt (fun x : ℝ => Real.log ((1 + x) / (1 - x))) (2 / (1 - t ^ 2)) t := by
      have hdiv : HasDerivAt (fun x : ℝ => (1 + x) / (1 - x)) (2 / (1 - t) ^ 2) t := by
        have ha : HasDerivAt (fun x : ℝ => 1 + x) 1 t := by
          convert (hasDerivAt_const t (1 : ℝ)).add (hasDerivAt_id' t) using 1; simp
        have hb : HasDerivAt (fun x : ℝ => 1 - x) (-1) t := by
          convert (hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id' t) using 1; simp
        convert ha.div hb h1mt.ne' using 1
        field_simp [h1mt.ne']
        ring
      have hpos : (1 + t) / (1 - t) ≠ 0 := (div_pos h1pt h1mt).ne'
      convert hdiv.log hpos using 1
      field_simp [h1mt.ne', h1pt.ne', h1mt2]
      ring
    convert d1.sub d2 using 1
    field_simp [h1mt2]
    ring
  have hmono : StrictMonoOn g (Set.Icc 0 u) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc 0 u) ?_ ?_
    · exact fun t ht => (hderiv t ht).continuousAt.continuousWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      rw [(hderiv t ⟨ht.1.le, ht.2.le⟩).deriv]
      have ht0 : 0 < t := ht.1
      have h1mt2 : 0 < 1 - t ^ 2 := by nlinarith [ht.1, ht.2, hu1]
      positivity
  have hlt := hmono (Set.left_mem_Icc.mpr hu0.le) (Set.right_mem_Icc.mpr hu0.le) hu0
  have hg0 : g 0 = 0 := by simp [g]
  rw [hg0] at hlt
  dsimp only [g] at hlt
  linarith

private lemma KFun_pos {s : ℝ} (hs : 1 ≤ s) : 0 < KFun s := by
  by_cases h1 : s = 1
  · simp [KFun, h1]
  · have hs1 : 1 < s := lt_of_le_of_ne hs (Ne.symm h1)
    have hs0 : 0 < s := by linarith
    have hu0 : 0 < s⁻¹ := inv_pos.mpr hs0
    have hu1 : s⁻¹ < 1 := inv_lt_one_of_one_lt₀ hs1
    have hlog := log_ratio_lt hu0 hu1
    have hratio : (s + 1) / (s - 1) = (1 + s⁻¹) / (1 - s⁻¹) := by
      field_simp [hs0.ne', (sub_pos.mpr hs1).ne']
    have hcoef_pos : 0 < (s - s⁻¹) ^ 2 / 2 := by
      have hne : 0 < s - s⁻¹ := by
        rw [sub_pos]
        exact lt_trans hu1 hs1
      positivity
    have hmul : (s - s⁻¹) ^ 2 / 2 * Real.log ((s + 1) / (s - 1)) <
        (s - s⁻¹) ^ 2 / 2 * (2 * s⁻¹ / (1 - (s⁻¹) ^ 2)) := by
      rw [hratio]
      exact mul_lt_mul_of_pos_left hlog hcoef_pos
    have hsimp : (s - s⁻¹) ^ 2 / 2 * (2 * s⁻¹ / (1 - (s⁻¹) ^ 2)) = s - s⁻¹ := by
      have hne1 : 1 - (s⁻¹) ^ 2 ≠ 0 := by nlinarith
      field_simp [hs0.ne', hne1]
    rw [hsimp] at hmul
    simp only [KFun, if_neg h1]
    linarith

private lemma FFun_pos {s : ℝ} (hs : 1 ≤ s) : 0 < FFun s := by
  unfold FFun
  have h1 : 0 < (1 + s⁻¹ ^ 2) ^ (4 / 3 : ℝ) := Real.rpow_pos_of_pos (by positivity) _
  have h2 : s ^ (-8 / 3 : ℝ) ≤ s ^ (1 / 3 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hs (by norm_num)
  linarith

private lemma GFun_pos {s : ℝ} (hs : 1 ≤ s) : 0 < GFun s := by
  unfold GFun
  have h1 : 0 < (1 + s⁻¹ ^ 2) ^ (8 / 3 : ℝ) := Real.rpow_pos_of_pos (by positivity) _
  have h2 : s ^ (-16 / 3 : ℝ) ≤ s ^ (-7 / 3 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hs (by norm_num)
  linarith

private lemma tendsto_mul_log_zero_right :
    Filter.Tendsto (fun u : ℝ => u * Real.log u) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  have hsq : Filter.Tendsto (fun u : ℝ => 2 * Real.sqrt u) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    simpa using ((Real.continuous_sqrt.const_mul 2).tendsto 0).mono_left nhdsWithin_le_nhds
  refine squeeze_zero_norm' (a := fun u : ℝ => 2 * Real.sqrt u) ?_ hsq
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with u hu
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos hu.1]
  have hlog_neg : Real.log u ≤ 0 := Real.log_nonpos hu.1.le hu.2.le
  rw [abs_of_nonpos hlog_neg]
  have hsq_pos : 0 < Real.sqrt u := Real.sqrt_pos.mpr hu.1
  have hle := Real.log_le_sub_one_of_pos (inv_pos.mpr hsq_pos)
  rw [Real.log_inv, Real.log_sqrt hu.1.le] at hle
  have h1 : -Real.log u ≤ 2 / Real.sqrt u := by
    have : -(Real.log u / 2) ≤ (Real.sqrt u)⁻¹ := by linarith
    rw [inv_eq_one_div] at this
    have h2 : 2 / Real.sqrt u = 2 * (1 / Real.sqrt u) := by ring
    linarith
  have hmul := mul_le_mul_of_nonneg_left h1 hu.1.le
  have hsimp : u * (2 / Real.sqrt u) = 2 * Real.sqrt u := by
    have hsq2 : Real.sqrt u * Real.sqrt u = u := Real.mul_self_sqrt hu.1.le
    field_simp [hsq_pos.ne']
    nlinarith
  linarith

private lemma hasDerivWithinAt_KFun_one : HasDerivWithinAt KFun 0 (Set.Ici 1) 1 := by
  rw [hasDerivWithinAt_iff_tendsto_slope]
  have hdiff : Set.Ici (1 : ℝ) \ {1} = Set.Ioi 1 := by
    ext x; simp [lt_iff_le_and_ne, eq_comm]
  rw [hdiff]
  have h1 : Filter.Tendsto (fun s : ℝ => (s - 1) / s) (nhdsWithin 1 (Set.Ioi 1)) (nhds 0) := by
    have hc : ContinuousAt (fun s : ℝ => (s - 1) / s) 1 :=
      (continuousAt_id.sub continuousAt_const).div continuousAt_id one_ne_zero
    simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
  have h2 : Filter.Tendsto (fun s : ℝ => (s + 1) ^ 2 / (2 * s ^ 2))
      (nhdsWithin 1 (Set.Ioi 1)) (nhds 2) := by
    have hc : ContinuousAt (fun s : ℝ => (s + 1) ^ 2 / (2 * s ^ 2)) 1 :=
      ((continuousAt_id.add continuousAt_const).pow 2).div
        (continuousAt_const.mul (continuousAt_id.pow 2)) (by change (2 : ℝ) * (1 : ℝ) ^ 2 ≠ 0; norm_num)
    convert hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (1 : ℝ))) using 1
    norm_num
  have h3 : Filter.Tendsto (fun s : ℝ => (s - 1) * Real.log (s + 1))
      (nhdsWithin 1 (Set.Ioi 1)) (nhds 0) := by
    have hc : ContinuousAt (fun s : ℝ => (s - 1) * Real.log (s + 1)) 1 :=
      (continuousAt_id.sub continuousAt_const).mul
        ((continuousAt_id.add continuousAt_const).log (by change (1 : ℝ) + 1 ≠ 0; norm_num))
    simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
  have h4 : Filter.Tendsto (fun s : ℝ => (s - 1) * Real.log (s - 1))
      (nhdsWithin 1 (Set.Ioi 1)) (nhds 0) := by
    have hsub : Filter.Tendsto (fun s : ℝ => s - 1) (nhdsWithin 1 (Set.Ioi 1))
        (nhdsWithin 0 (Set.Ioi 0)) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · have hc : ContinuousAt (fun s : ℝ => s - 1) 1 := continuousAt_id.sub continuousAt_const
        simpa using hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (1 : ℝ)))
      · filter_upwards [self_mem_nhdsWithin] with s hs
        exact Set.mem_Ioi.mpr (sub_pos.mpr (Set.mem_Ioi.mp hs))
    exact tendsto_mul_log_zero_right.comp hsub
  have hcomb : Filter.Tendsto
      (fun s : ℝ => (s - 1) / s - (s + 1) ^ 2 / (2 * s ^ 2) *
        ((s - 1) * Real.log (s + 1) - (s - 1) * Real.log (s - 1)))
      (nhdsWithin 1 (Set.Ioi 1)) (nhds 0) := by
    simpa using h1.sub (h2.mul (h3.sub h4))
  refine hcomb.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hs' : 1 < s := Set.mem_Ioi.mp hs
  have hs1 : s ≠ 1 := ne_of_gt hs'
  have hs0 : s ≠ 0 := by linarith
  have hsm1 : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
  have hsp1 : s + 1 ≠ 0 := by linarith
  rw [slope_def_field, KFun, if_neg hs1, KFun, if_pos rfl]
  rw [Real.log_div hsp1 hsm1]
  field_simp [hs0, hsm1]
  ring

private lemma hasDerivAt_FFun_one :
    HasDerivAt FFun (3 - (8 / 3 : ℝ) * (2 : ℝ) ^ (1 / 3 : ℝ)) 1 := by
  unfold FFun
  have d1 : HasDerivAt (fun s : ℝ => (1 + s⁻¹ ^ 2) ^ (4 / 3 : ℝ))
      (-(8 / 3 : ℝ) * (2 : ℝ) ^ (1 / 3 : ℝ)) 1 := by
    have hbase : HasDerivAt (fun s : ℝ => 1 + s⁻¹ ^ 2) (-2) 1 := by
      have hi : HasDerivAt (fun s : ℝ => s⁻¹) (-1) 1 := by
        simpa using hasDerivAt_inv (one_ne_zero : (1 : ℝ) ≠ 0)
      have hsq := hi.pow 2
      have hadd := (hasDerivAt_const (1 : ℝ) (1 : ℝ)).add hsq
      convert hadd using 1; norm_num
    have hrp := hbase.rpow_const (p := (4 / 3 : ℝ)) (Or.inl (by norm_num))
    convert hrp using 1
    norm_num
  have d2 : HasDerivAt (fun s : ℝ => s ^ (1 / 3 : ℝ)) (1 / 3 : ℝ) 1 := by
    have hrp := (hasDerivAt_id' (1 : ℝ)).rpow_const (p := (1 / 3 : ℝ)) (Or.inl one_ne_zero)
    simpa using hrp
  have d3 : HasDerivAt (fun s : ℝ => s ^ (-8 / 3 : ℝ)) (-8 / 3 : ℝ) 1 := by
    have hrp := (hasDerivAt_id' (1 : ℝ)).rpow_const (p := (-8 / 3 : ℝ)) (Or.inl one_ne_zero)
    simpa using hrp
  convert (d1.add d2).sub d3 using 1
  ring

private lemma hasDerivAt_GFun_one :
    HasDerivAt GFun (3 - (16 / 3 : ℝ) * (2 : ℝ) ^ (5 / 3 : ℝ)) 1 := by
  unfold GFun
  have d1 : HasDerivAt (fun s : ℝ => (1 + s⁻¹ ^ 2) ^ (8 / 3 : ℝ))
      (-(16 / 3 : ℝ) * (2 : ℝ) ^ (5 / 3 : ℝ)) 1 := by
    have hbase : HasDerivAt (fun s : ℝ => 1 + s⁻¹ ^ 2) (-2) 1 := by
      have hi : HasDerivAt (fun s : ℝ => s⁻¹) (-1) 1 := by
        simpa using hasDerivAt_inv (one_ne_zero : (1 : ℝ) ≠ 0)
      have hsq := hi.pow 2
      have hadd := (hasDerivAt_const (1 : ℝ) (1 : ℝ)).add hsq
      convert hadd using 1; norm_num
    have hrp := hbase.rpow_const (p := (8 / 3 : ℝ)) (Or.inl (by norm_num))
    convert hrp using 1
    norm_num
  have d2 : HasDerivAt (fun s : ℝ => s ^ (-7 / 3 : ℝ)) (-7 / 3 : ℝ) 1 := by
    have hrp := (hasDerivAt_id' (1 : ℝ)).rpow_const (p := (-7 / 3 : ℝ)) (Or.inl one_ne_zero)
    simpa using hrp
  have d3 : HasDerivAt (fun s : ℝ => s ^ (-16 / 3 : ℝ)) (-16 / 3 : ℝ) 1 := by
    have hrp := (hasDerivAt_id' (1 : ℝ)).rpow_const (p := (-16 / 3 : ℝ)) (Or.inl one_ne_zero)
    simpa using hrp
  convert (d1.add d2).sub d3 using 1
  ring

private lemma PhiFun_one : PhiFun 1 = 1 := by
  have hF1 : FFun 1 = (2 : ℝ) ^ (4 / 3 : ℝ) := by simp [FFun]; norm_num
  have hG1 : GFun 1 = (2 : ℝ) ^ (8 / 3 : ℝ) := by simp [GFun]; norm_num
  have hK1 : KFun 1 = 2 := by simp [KFun]
  rw [PhiFun, hF1, hG1, hK1]
  rw [← Real.rpow_mul (by norm_num), ← Real.rpow_mul (by norm_num), ← Real.rpow_add (by norm_num)]
  norm_num

private lemma exists_delta_PhiFun_lt_one :
    ∃ δ : ℝ, 0 < δ ∧ ∀ s ∈ Set.Ioo 1 (1 + δ), PhiFun s < 1 := by
  have hF1_pos : 0 < FFun 1 := FFun_pos le_rfl
  have hG1_pos : 0 < GFun 1 := GFun_pos le_rfl
  have hK1 : KFun 1 = 2 := by simp [KFun]
  set F' : ℝ := 3 - (8 / 3 : ℝ) * (2 : ℝ) ^ (1 / 3 : ℝ)
  set G' : ℝ := 3 - (16 / 3 : ℝ) * (2 : ℝ) ^ (5 / 3 : ℝ)
  have hF'_neg : F' < 0 := by
    have h2 : (9 / 8 : ℝ) < (2 : ℝ) ^ (1 / 3 : ℝ) := by
      have hpow : ((9 / 8 : ℝ) ^ (3 : ℝ)) ^ (1 / 3 : ℝ) < (2 : ℝ) ^ (1 / 3 : ℝ) :=
        Real.rpow_lt_rpow (by positivity) (by norm_num) (by norm_num)
      rw [← Real.rpow_mul (by norm_num)] at hpow
      norm_num at hpow
      exact hpow
    dsimp only [F']
    linarith
  have hG'_neg : G' < 0 := by
    have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ (5 / 3 : ℝ) := Real.one_le_rpow (by norm_num) (by norm_num)
    dsimp only [G']
    linarith
  have dF : HasDerivWithinAt (fun s => (FFun s) ^ (7 / 2 : ℝ))
      ((7 / 2 : ℝ) * (FFun 1) ^ ((7 / 2 : ℝ) - 1) * F') (Set.Ici 1) 1 := by
    have h0 := (hasDerivAt_FFun_one.rpow_const (p := (7 / 2 : ℝ)) (Or.inl hF1_pos.ne')).hasDerivWithinAt (s := Set.Ici 1)
    convert h0 using 1; ring
  have dG : HasDerivWithinAt (fun s => (GFun s) ^ (1 / 2 : ℝ))
      ((1 / 2 : ℝ) * (GFun 1) ^ ((1 / 2 : ℝ) - 1) * G') (Set.Ici 1) 1 := by
    have h0 := (hasDerivAt_GFun_one.rpow_const (p := (1 / 2 : ℝ)) (Or.inl hG1_pos.ne')).hasDerivWithinAt (s := Set.Ici 1)
    convert h0 using 1; ring
  have dDen : HasDerivWithinAt (fun s => (2 + KFun s) ^ 3) 0 (Set.Ici 1) 1 := by
    have h0 := ((hasDerivWithinAt_const 1 (Set.Ici 1) (2 : ℝ)).add hasDerivWithinAt_KFun_one).pow 3
    convert h0 using 1; ring
  have dNum := dF.mul dG
  have hden_ne : (2 + KFun 1) ^ 3 ≠ 0 := by rw [hK1]; norm_num
  have dPhi := dNum.div dDen hden_ne
  set D : ℝ := (((7 / 2 : ℝ) * (FFun 1) ^ ((7 / 2 : ℝ) - 1) * F' * (GFun 1) ^ (1 / 2 : ℝ) +
      (FFun 1) ^ (7 / 2 : ℝ) * ((1 / 2 : ℝ) * (GFun 1) ^ ((1 / 2 : ℝ) - 1) * G')) *
      (2 + KFun 1) ^ 3 - (FFun 1) ^ (7 / 2 : ℝ) * (GFun 1) ^ (1 / 2 : ℝ) * 0) /
      ((2 + KFun 1) ^ 3) ^ 2
  have hD_neg : D < 0 := by
    have hp1 : 0 < (FFun 1) ^ ((7 / 2 : ℝ) - 1) := Real.rpow_pos_of_pos hF1_pos _
    have hp2 : 0 < (GFun 1) ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hG1_pos _
    have hp3 : 0 < (FFun 1) ^ (7 / 2 : ℝ) := Real.rpow_pos_of_pos hF1_pos _
    have hp4 : 0 < (GFun 1) ^ ((1 / 2 : ℝ) - 1) := Real.rpow_pos_of_pos hG1_pos _
    have ht1 : (7 / 2 : ℝ) * (FFun 1) ^ ((7 / 2 : ℝ) - 1) * F' * (GFun 1) ^ (1 / 2 : ℝ) < 0 := by
      have hpos : 0 < (7 / 2 : ℝ) * (FFun 1) ^ ((7 / 2 : ℝ) - 1) * (GFun 1) ^ (1 / 2 : ℝ) := by positivity
      nlinarith
    have ht2 : (FFun 1) ^ (7 / 2 : ℝ) * ((1 / 2 : ℝ) * (GFun 1) ^ ((1 / 2 : ℝ) - 1) * G') < 0 := by
      have hpos : 0 < (FFun 1) ^ (7 / 2 : ℝ) * ((1 / 2 : ℝ) * (GFun 1) ^ ((1 / 2 : ℝ) - 1)) := by positivity
      nlinarith
    dsimp only [D]
    rw [hK1]
    have hnum_neg : ((7 / 2 : ℝ) * (FFun 1) ^ ((7 / 2 : ℝ) - 1) * F' * (GFun 1) ^ (1 / 2 : ℝ) +
        (FFun 1) ^ (7 / 2 : ℝ) * ((1 / 2 : ℝ) * (GFun 1) ^ ((1 / 2 : ℝ) - 1) * G')) *
        (2 + 2 : ℝ) ^ 3 - (FFun 1) ^ (7 / 2 : ℝ) * (GFun 1) ^ (1 / 2 : ℝ) * 0 < 0 := by linarith
    exact div_neg_of_neg_of_pos hnum_neg (by norm_num)
  rw [hasDerivWithinAt_iff_tendsto_slope] at dPhi
  have hdiff : Set.Ici (1 : ℝ) \ {1} = Set.Ioi 1 := by
    ext x; simp [lt_iff_le_and_ne, eq_comm]
  rw [hdiff] at dPhi
  have hev : ∀ᶠ s in nhdsWithin 1 (Set.Ioi 1), slope PhiFun 1 s < 0 :=
    dPhi.eventually (Iio_mem_nhds hD_neg)
  rcases Metric.mem_nhdsWithin_iff.mp hev with ⟨δ, hδ, hspec⟩
  refine ⟨δ, hδ, fun s hs => ?_⟩
  have hball : s ∈ Metric.ball (1 : ℝ) δ := by
    rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr hs.1)]
    linarith [hs.2]
  have hsl : slope PhiFun 1 s < 0 := hspec ⟨hball, hs.1⟩
  rw [slope_def_field, PhiFun_one, div_lt_iff₀ (sub_pos.mpr hs.1)] at hsl
  linarith

private lemma continuousOn_PhiFun_Ioi : ContinuousOn PhiFun (Set.Ioi 1) := by
  have hcid : ContinuousOn (fun s : ℝ => s) (Set.Ioi 1) := continuousOn_id
  have hcinv : ContinuousOn (fun s : ℝ => s⁻¹) (Set.Ioi 1) :=
    hcid.inv₀ fun s hs => ne_of_gt (lt_trans zero_lt_one (Set.mem_Ioi.mp hs))
  have hK : ContinuousOn KFun (Set.Ioi 1) := by
    have hK' : ContinuousOn
        (fun s : ℝ => s + s⁻¹ - (s - s⁻¹) ^ 2 / 2 * Real.log ((s + 1) / (s - 1))) (Set.Ioi 1) := by
      refine (hcid.add hcinv).sub ?_
      refine (((hcid.sub hcinv).pow 2).div_const 2).mul ?_
      refine ((hcid.add continuousOn_const).div (hcid.sub continuousOn_const)
        (fun s hs => sub_ne_zero.mpr (ne_of_gt (Set.mem_Ioi.mp hs)))).log ?_
      intro s hs
      have hs' : 1 < s := Set.mem_Ioi.mp hs
      change (s + 1) / (s - 1) ≠ 0
      exact (div_pos (by linarith) (sub_pos.mpr hs')).ne'
    refine hK'.congr fun s hs => ?_
    have hs1 : s ≠ 1 := ne_of_gt (Set.mem_Ioi.mp hs)
    simp [KFun, hs1]
  have hF : ContinuousOn FFun (Set.Ioi 1) := by
    unfold FFun
    have h1 : ContinuousOn (fun s : ℝ => (1 + s⁻¹ ^ 2) ^ (4 / 3 : ℝ)) (Set.Ioi 1) :=
      (continuousOn_const.add (hcinv.pow 2)).rpow_const fun s _ => Or.inl (by change 1 + s⁻¹ ^ 2 ≠ 0; positivity)
    have h2 : ContinuousOn (fun s : ℝ => s ^ (1 / 3 : ℝ)) (Set.Ioi 1) :=
      hcid.rpow_const fun s hs => Or.inl (ne_of_gt (lt_trans zero_lt_one (Set.mem_Ioi.mp hs)))
    have h3 : ContinuousOn (fun s : ℝ => s ^ (-8 / 3 : ℝ)) (Set.Ioi 1) :=
      hcid.rpow_const fun s hs => Or.inl (ne_of_gt (lt_trans zero_lt_one (Set.mem_Ioi.mp hs)))
    exact (h1.add h2).sub h3
  have hG : ContinuousOn GFun (Set.Ioi 1) := by
    unfold GFun
    have h1 : ContinuousOn (fun s : ℝ => (1 + s⁻¹ ^ 2) ^ (8 / 3 : ℝ)) (Set.Ioi 1) :=
      (continuousOn_const.add (hcinv.pow 2)).rpow_const fun s _ => Or.inl (by change 1 + s⁻¹ ^ 2 ≠ 0; positivity)
    have h2 : ContinuousOn (fun s : ℝ => s ^ (-7 / 3 : ℝ)) (Set.Ioi 1) :=
      hcid.rpow_const fun s hs => Or.inl (ne_of_gt (lt_trans zero_lt_one (Set.mem_Ioi.mp hs)))
    have h3 : ContinuousOn (fun s : ℝ => s ^ (-16 / 3 : ℝ)) (Set.Ioi 1) :=
      hcid.rpow_const fun s hs => Or.inl (ne_of_gt (lt_trans zero_lt_one (Set.mem_Ioi.mp hs)))
    exact (h1.add h2).sub h3
  unfold PhiFun
  refine ((hF.rpow_const fun s hs => Or.inl (FFun_pos (le_of_lt hs)).ne').mul
    (hG.rpow_const fun s hs => Or.inl (GFun_pos (le_of_lt hs)).ne')).div
    ((continuousOn_const.add hK).pow 3) ?_
  intro s hs
  have hpos : 0 < 2 + KFun s := by linarith [KFun_pos (le_of_lt hs)]
  positivity

private lemma one_lt_PhiFun_four : 1 < PhiFun 4 := by
  have hlog : (1 / 2 : ℝ) < Real.log (5 / 3) := by
    rw [Real.lt_log_iff_exp_lt (by norm_num)]
    have he := Real.exp_one_lt_d9
    have hsq : Real.exp (1 / 2 : ℝ) ^ 2 = Real.exp 1 := by
      rw [sq, ← Real.exp_add]; norm_num
    have hlt : Real.exp (1 / 2 : ℝ) ^ 2 < (5 / 3 : ℝ) ^ 2 := by rw [hsq]; linarith
    nlinarith [Real.exp_pos (1 / 2 : ℝ)]
  have hK4 : KFun 4 < 3 / 4 := by
    have h4 : (4 : ℝ) ≠ 1 := by norm_num
    simp only [KFun, if_neg h4]
    have hrat : ((4 : ℝ) + 1) / (4 - 1) = 5 / 3 := by norm_num
    rw [hrat]
    linarith
  have hden_pos : 0 < 2 + KFun 4 := by linarith [KFun_pos (show (1 : ℝ) ≤ 4 by norm_num)]
  have hden_lt : (2 + KFun 4) ^ 3 < 21 := by
    have h1 : 2 + KFun 4 < 11 / 4 := by linarith
    have h2 : (2 + KFun 4) ^ 3 < (11 / 4 : ℝ) ^ 3 := by nlinarith [sq_nonneg (2 + KFun 4)]
    linarith [show (11 / 4 : ℝ) ^ 3 < 21 by norm_num]
  have hF4 : (39 / 16 : ℝ) < FFun 4 := by
    unfold FFun
    have h1 : (1 : ℝ) < (1 + (4 : ℝ)⁻¹ ^ 2) ^ (4 / 3 : ℝ) :=
      Real.one_lt_rpow (by norm_num) (by norm_num)
    have h2 : (3 / 2 : ℝ) < (4 : ℝ) ^ (1 / 3 : ℝ) := by
      have hpow : ((3 / 2 : ℝ) ^ (3 : ℝ)) ^ (1 / 3 : ℝ) < (4 : ℝ) ^ (1 / 3 : ℝ) :=
        Real.rpow_lt_rpow (by positivity) (by norm_num) (by norm_num)
      rw [← Real.rpow_mul (by norm_num)] at hpow
      norm_num at hpow
      exact hpow
    have h3 : (4 : ℝ) ^ (-8 / 3 : ℝ) < 1 / 16 := by
      have hlt : (4 : ℝ) ^ (-8 / 3 : ℝ) < (4 : ℝ) ^ (-2 : ℝ) :=
        Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by norm_num)
      have heq : (4 : ℝ) ^ (-2 : ℝ) = 1 / 16 := by
        rw [show (-2 : ℝ) = ((-2 : ℤ) : ℝ) by norm_num, Real.rpow_intCast]; norm_num
      linarith
    linarith
  have hG4 : (1 : ℝ) < GFun 4 := by
    unfold GFun
    have h1 : (1 : ℝ) < (1 + (4 : ℝ)⁻¹ ^ 2) ^ (8 / 3 : ℝ) :=
      Real.one_lt_rpow (by norm_num) (by norm_num)
    have h2 : (4 : ℝ) ^ (-16 / 3 : ℝ) ≤ (4 : ℝ) ^ (-7 / 3 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
    linarith
  have hnum_gt : (21 : ℝ) < (FFun 4) ^ (7 / 2 : ℝ) * (GFun 4) ^ (1 / 2 : ℝ) := by
    have hFpow : (39 / 16 : ℝ) ^ (7 / 2 : ℝ) < (FFun 4) ^ (7 / 2 : ℝ) :=
      Real.rpow_lt_rpow (by norm_num) hF4 (by norm_num)
    have hGpow : (1 : ℝ) < (GFun 4) ^ (1 / 2 : ℝ) :=
      Real.one_lt_rpow hG4 (by norm_num)
    have h21 : (21 : ℝ) < (39 / 16 : ℝ) ^ (7 / 2 : ℝ) := by
      have hsq : ((39 / 16 : ℝ) ^ (7 / 2 : ℝ)) ^ 2 = (39 / 16 : ℝ) ^ 7 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
        norm_num
      have hpos : 0 < (39 / 16 : ℝ) ^ (7 / 2 : ℝ) := Real.rpow_pos_of_pos (by norm_num) _
      nlinarith [show (21 : ℝ) ^ 2 < (39 / 16 : ℝ) ^ 7 by norm_num]
    have hmul : (39 / 16 : ℝ) ^ (7 / 2 : ℝ) * 1 < (FFun 4) ^ (7 / 2 : ℝ) * (GFun 4) ^ (1 / 2 : ℝ) :=
      mul_lt_mul'' hFpow hGpow (by positivity) (by norm_num)
    linarith
  unfold PhiFun
  rw [one_lt_div (by positivity)]
  linarith

theorem Conjectures.Tfc.Tf112 : (by
    classical
    exact
    let K := fun s : ℝ => if s = 1 then 2 else
      s+s⁻¹-(s-s⁻¹)^2/2*Real.log ((s+1)/(s-1));
    let F := fun s : ℝ => (1+s⁻¹^2)^(4/3 : ℝ) + s^(1/3 : ℝ)-s^(-8/3 : ℝ);
    let G := fun s : ℝ => (1+s⁻¹^2)^(8/3 : ℝ) + s^(-7/3 : ℝ)-s^(-16/3 : ℝ);
    let Φ := fun s : ℝ => (F s)^(7/2 : ℝ)*(G s)^(1/2 : ℝ)/(2+K s)^3;
    let θ := fun s : ℝ => (2*(2+K s))^(-1/2 : ℝ);
    let ω := 4*Real.pi/3;
    let Λ := (9/16 : ℝ)*(6/7)^4*Real.sqrt (7/2);
    let opt := fun (r s : ℝ) =>
      let A := ω*(θ s)^(4/3 : ℝ)*r^(1/3 : ℝ)*F s;
      let B := ω*(θ s)^(8/3 : ℝ)*r^(-7/3 : ℝ)*G s;
      let D := 2*(θ s)^2*(2+K s);
      Λ*A^(7/2 : ℝ)*B^(1/2 : ℝ)/D^3;
    ∃ b : ℝ, 1 < b ∧ b < 4 ∧ Φ b = 1 ∧ (∀ s ∈ Set.Ioo 1 b, Φ s < 1) ∧
      let r := (G b / (F b)^2)^(1/3 : ℝ);
      let m := ((1+r^3)/2)^(1/3 : ℝ);
      let n := ((1+b^3*r^3)/2)^(1/3 : ℝ);
      0 < r ∧ 0 < m ∧ 1 < n/m ∧ n/m < b ∧
      opt 1 1 = opt r b ∧ opt m (n/m) < opt 1 1 ∧ opt m (n/m) < opt r b) := by
  intro K F G Φ θ ω Λ opt
  have hKeq : K = KFun := rfl
  have hFeq : F = FFun := rfl
  have hGeq : G = GFun := rfl
  have hPeq : Φ = PhiFun := rfl
  rcases exists_delta_PhiFun_lt_one with ⟨δ, hδ, hδ_lt⟩
  let δ' : ℝ := min (δ / 2) 1
  have hδ'_pos : 0 < δ' := lt_min (by linarith) zero_lt_one
  have hδ'_lt_δ : δ' < δ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hδ'_le1 : δ' ≤ 1 := min_le_right _ _
  have ha4 : 1 + δ' < 4 := by linarith
  let S : Set ℝ := Set.Icc (1 + δ') 4 ∩ PhiFun ⁻¹' Set.Ici 1
  have h4S : (4 : ℝ) ∈ S := ⟨⟨ha4.le, le_rfl⟩, one_lt_PhiFun_four.le⟩
  have hS_ne : S.Nonempty := ⟨4, h4S⟩
  have hS_bdd : BddBelow S := ⟨1 + δ', fun s hs => hs.1.1⟩
  have hIcc_sub : Set.Icc (1 + δ') 4 ⊆ Set.Ioi 1 :=
    fun s hs => lt_of_lt_of_le (show (1 : ℝ) < 1 + δ' by linarith) hs.1
  have hcont_Icc : ContinuousOn PhiFun (Set.Icc (1 + δ') 4) :=
    continuousOn_PhiFun_Ioi.mono hIcc_sub
  have hS_closed : IsClosed S :=
    hcont_Icc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
  let b : ℝ := sInf S
  have hbS : b ∈ S := hS_closed.csInf_mem hS_ne hS_bdd
  have hb_ge : 1 + δ' ≤ b := hbS.1.1
  have hb_le4 : b ≤ 4 := hbS.1.2
  have hb_Phi_ge : 1 ≤ PhiFun b := hbS.2
  have h1_lt_b : 1 < b := by linarith
  have ha_lt_b : 1 + δ' < b := by
    refine lt_of_le_of_ne hb_ge ?_
    intro heq
    have hlt := hδ_lt (1 + δ') ⟨by linarith, by linarith⟩
    rw [heq] at hlt
    linarith
  have hb_lt4 : b < 4 := by
    have hcont4 : ContinuousAt PhiFun 4 :=
      continuousOn_PhiFun_Ioi.continuousAt (Ioi_mem_nhds (by norm_num))
    have hev : ∀ᶠ x in nhds (4 : ℝ), 1 < PhiFun x :=
      hcont4.eventually (Ioi_mem_nhds one_lt_PhiFun_four)
    rw [Metric.eventually_nhds_iff] at hev
    rcases hev with ⟨ε, hε, hspec⟩
    let c : ℝ := 4 - min (ε / 2) ((4 - (1 + δ')) / 2)
    have hmin_pos : 0 < min (ε / 2) ((4 - (1 + δ')) / 2) := lt_min (by linarith) (by linarith)
    have hc_dist : dist c 4 < ε := by
      rw [Real.dist_eq, abs_of_neg (by linarith)]
      linarith [min_le_left (ε / 2) ((4 - (1 + δ')) / 2)]
    have hcS : c ∈ S := by
      refine ⟨⟨by linarith [min_le_right (ε / 2) ((4 - (1 + δ')) / 2)], by linarith⟩, ?_⟩
      exact (hspec hc_dist).le
    have hble : b ≤ c := csInf_le hS_bdd hcS
    linarith
  have hb_Phi_eq : PhiFun b = 1 := by
    by_contra hne
    have hgt : 1 < PhiFun b := lt_of_le_of_ne hb_Phi_ge (Ne.symm hne)
    have hcontb : ContinuousAt PhiFun b :=
      continuousOn_PhiFun_Ioi.continuousAt (Ioi_mem_nhds h1_lt_b)
    have hev : ∀ᶠ x in nhds b, 1 < PhiFun x :=
      hcontb.eventually (Ioi_mem_nhds hgt)
    rw [Metric.eventually_nhds_iff] at hev
    rcases hev with ⟨ε, hε, hspec⟩
    let c : ℝ := b - min (ε / 2) ((b - (1 + δ')) / 2)
    have hmin_pos : 0 < min (ε / 2) ((b - (1 + δ')) / 2) := lt_min (by linarith) (by linarith)
    have hc_dist : dist c b < ε := by
      rw [Real.dist_eq, abs_of_neg (by linarith)]
      linarith [min_le_left (ε / 2) ((b - (1 + δ')) / 2)]
    have hcS : c ∈ S := by
      refine ⟨⟨by linarith [min_le_right (ε / 2) ((b - (1 + δ')) / 2)], by linarith⟩, ?_⟩
      exact (hspec hc_dist).le
    have hble : b ≤ c := csInf_le hS_bdd hcS
    linarith
  have hPhi_lt_on : ∀ s ∈ Set.Ioo 1 b, PhiFun s < 1 := by
    intro s hs
    by_cases hlt : s < 1 + δ'
    · exact hδ_lt s ⟨hs.1, lt_trans hlt (by linarith)⟩
    · push_neg at hlt
      by_contra hge
      push_neg at hge
      have hsS : s ∈ S := ⟨⟨hlt, le_trans hs.2.le hb_le4⟩, hge⟩
      have hble : b ≤ s := csInf_le hS_bdd hsS
      linarith [hs.2]
  -- Algebraic reduction: opt r s = Λ * ω^4 / 8 * Φ s for all 0 < r and 1 ≤ s
  have hopt_eq : ∀ r s : ℝ, 0 < r → 1 ≤ s → opt r s = Λ * ω ^ 4 / 8 * PhiFun s := by
    intro r s hr hs
    have hKpos : 0 < 2 + KFun s := by linarith [KFun_pos hs]
    have h2Kpos : 0 < 2 * (2 + KFun s) := by positivity
    have hθpos : 0 < θ s := Real.rpow_pos_of_pos h2Kpos _
    have hFpos : 0 < FFun s := FFun_pos hs
    have hGpos : 0 < GFun s := GFun_pos hs
    have hωpos : 0 < ω := by dsimp only [ω]; positivity
    have hD1 : 2 * (θ s) ^ 2 * (2 + KFun s) = 1 := by
      dsimp only [θ]
      rw [hKeq, ← Real.rpow_natCast, ← Real.rpow_mul h2Kpos.le]
      norm_num
      rw [Real.rpow_neg_one]
      field_simp [hKpos.ne']
    have hθ6 : (θ s) ^ (6 : ℝ) = (8 * (2 + KFun s) ^ 3)⁻¹ := by
      dsimp only [θ]
      rw [hKeq, ← Real.rpow_mul h2Kpos.le]
      norm_num
      field_simp [hKpos.ne']
      ring
    dsimp only [opt]
    rw [hKeq, hFeq, hGeq, hD1, one_pow, div_one]
    have hA : (ω * (θ s) ^ (4 / 3 : ℝ) * r ^ (1 / 3 : ℝ) * FFun s) ^ (7 / 2 : ℝ) =
        ω ^ (7 / 2 : ℝ) * (θ s) ^ (14 / 3 : ℝ) * r ^ (7 / 6 : ℝ) * (FFun s) ^ (7 / 2 : ℝ) := by
      rw [Real.mul_rpow (by positivity) hFpos.le,
          Real.mul_rpow (by positivity) (Real.rpow_nonneg hr.le _),
          Real.mul_rpow hωpos.le (Real.rpow_nonneg hθpos.le _),
          ← Real.rpow_mul hθpos.le, ← Real.rpow_mul hr.le]
      norm_num
    have hB : (ω * (θ s) ^ (8 / 3 : ℝ) * r ^ (-7 / 3 : ℝ) * GFun s) ^ (1 / 2 : ℝ) =
        ω ^ (1 / 2 : ℝ) * (θ s) ^ (4 / 3 : ℝ) * r ^ (-7 / 6 : ℝ) * (GFun s) ^ (1 / 2 : ℝ) := by
      rw [Real.mul_rpow (by positivity) hGpos.le,
          Real.mul_rpow (by positivity) (Real.rpow_nonneg hr.le _),
          Real.mul_rpow hωpos.le (Real.rpow_nonneg hθpos.le _),
          ← Real.rpow_mul hθpos.le, ← Real.rpow_mul hr.le]
      norm_num
    rw [hA, hB]
    have hω4 : ω ^ (7 / 2 : ℝ) * ω ^ (1 / 2 : ℝ) = ω ^ 4 := by
      rw [← Real.rpow_add hωpos]; norm_num
    have hθsum : (θ s) ^ (14 / 3 : ℝ) * (θ s) ^ (4 / 3 : ℝ) = (θ s) ^ (6 : ℝ) := by
      rw [← Real.rpow_add hθpos]; norm_num
    have hr0 : r ^ (7 / 6 : ℝ) * r ^ (-7 / 6 : ℝ) = 1 := by
      rw [← Real.rpow_add hr]; norm_num
    calc Λ * (ω ^ (7 / 2 : ℝ) * (θ s) ^ (14 / 3 : ℝ) * r ^ (7 / 6 : ℝ) * (FFun s) ^ (7 / 2 : ℝ)) *
          (ω ^ (1 / 2 : ℝ) * (θ s) ^ (4 / 3 : ℝ) * r ^ (-7 / 6 : ℝ) * (GFun s) ^ (1 / 2 : ℝ))
        = Λ * (ω ^ (7 / 2 : ℝ) * ω ^ (1 / 2 : ℝ)) *
          ((θ s) ^ (14 / 3 : ℝ) * (θ s) ^ (4 / 3 : ℝ)) *
          (r ^ (7 / 6 : ℝ) * r ^ (-7 / 6 : ℝ)) *
          ((FFun s) ^ (7 / 2 : ℝ) * (GFun s) ^ (1 / 2 : ℝ)) := by ring
      _ = Λ * ω ^ 4 * (8 * (2 + KFun s) ^ 3)⁻¹ * 1 *
          ((FFun s) ^ (7 / 2 : ℝ) * (GFun s) ^ (1 / 2 : ℝ)) := by rw [hω4, hθsum, hθ6, hr0]
      _ = Λ * ω ^ 4 / 8 * PhiFun s := by
          unfold PhiFun
          field_simp [hKpos.ne']
  -- Conclude with the witness b
  refine ⟨b, h1_lt_b, hb_lt4, hb_Phi_eq, hPhi_lt_on, ?_⟩
  dsimp only
  set r : ℝ := (G b / (F b) ^ 2) ^ (1 / 3 : ℝ)
  set m : ℝ := ((1 + r ^ 3) / 2) ^ (1 / 3 : ℝ)
  set n : ℝ := ((1 + b ^ 3 * r ^ 3) / 2) ^ (1 / 3 : ℝ)
  have hr_pos : 0 < r := Real.rpow_pos_of_pos (div_pos (GFun_pos h1_lt_b.le) (pow_pos (FFun_pos h1_lt_b.le) 2)) _
  have hm_pos : 0 < m := Real.rpow_pos_of_pos (by positivity) _
  have hm3 : m ^ 3 = (1 + r ^ 3) / 2 := by
    dsimp only [m]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    norm_num
  have hn3 : n ^ 3 = (1 + b ^ 3 * r ^ 3) / 2 := by
    dsimp only [n]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    norm_num
  have hb3_gt1 : 1 < b ^ 3 := by nlinarith [sq_nonneg b]
  have hm_lt_n : m < n := by
    have hlt3 : m ^ 3 < n ^ 3 := by
      rw [hm3, hn3]
      have : r ^ 3 < b ^ 3 * r ^ 3 := by nlinarith [pow_pos hr_pos 3]
      linarith
    have hn_pos : 0 < n := Real.rpow_pos_of_pos (by positivity) _
    exact lt_of_pow_lt_pow_left₀ 3 hn_pos.le hlt3
  have hn_lt_bm : n < b * m := by
    have hlt3 : n ^ 3 < (b * m) ^ 3 := by
      rw [hn3, mul_pow, hm3]
      nlinarith
    have hbm_pos : 0 < b * m := by positivity
    exact lt_of_pow_lt_pow_left₀ 3 hbm_pos.le hlt3
  have hnm_gt1 : 1 < n / m := (one_lt_div hm_pos).mpr hm_lt_n
  have hnm_ltb : n / m < b := (div_lt_iff₀ hm_pos).mpr hn_lt_bm
  have hC_pos : 0 < Λ * ω ^ 4 / 8 := by
    dsimp only [Λ, ω]
    have hpi : 0 < Real.pi := Real.pi_pos
    have hsq : 0 < Real.sqrt (7 / 2) := Real.sqrt_pos.mpr (by norm_num)
    positivity
  have hopt11 : opt 1 1 = Λ * ω ^ 4 / 8 := by
    rw [hopt_eq 1 1 one_pos le_rfl, PhiFun_one, mul_one]
  have hoptrb : opt r b = Λ * ω ^ 4 / 8 := by
    rw [hopt_eq r b hr_pos h1_lt_b.le, hb_Phi_eq, mul_one]
  have hoptmn : opt m (n / m) < Λ * ω ^ 4 / 8 := by
    rw [hopt_eq m (n / m) hm_pos hnm_gt1.le]
    have hphi := hPhi_lt_on (n / m) ⟨hnm_gt1, hnm_ltb⟩
    nlinarith
  exact ⟨hr_pos, hm_pos, hnm_gt1, hnm_ltb, by rw [hopt11, hoptrb], by linarith, by linarith⟩

end
