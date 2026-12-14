import Conjectures.Goldbach.AlpogeAquilaOddQuadraticSplineCapFourVariation.RowIntegral

section

noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace AquilaSpline
namespace HardFloor

def vetoTable (pair : Bool) := if pair then pairTable else highTable

def vetoAmp (pair : Bool) : ℝ := if pair then 64/27 else 16/9

theorem vetoAmp_nonnegative (pair : Bool) : 0 ≤ vetoAmp pair := by cases pair <;> norm_num [vetoAmp]

theorem vetoTable_checks (pair : Bool) {i : ℕ} (hi : i < (vetoTable pair).length) :
    gridCheck pair (vetoTable pair) i = true := by
  cases pair
  · exact high_valid_at i hi
  · exact pair_valid_at i hi

theorem veto_fields (pair : Bool) {i : ℕ} (hi : i < (vetoTable pair).length) :
    let q := (vetoTable pair)[i]!
    (if pair then 10000 else 20000) ≤ q.x ∧ q.x < q.y ∧
    q.share ≤ (if pair then 64*q.gain*q.value/(27*fixedScale) else 16*q.gain*q.value/(9*fixedScale)) ∧
    (q.value = 0 ∨ (145000 < q.t ∧ q.t^3*(100000*(q.y+10000)) ≤
      (50421*10000-842*(q.y+10000))*1000000^3)) ∧
    (q.value = 0 ∨ (q.value:ℚ) ≤ rationalValue pair q.y q.t) := by
  have h := vetoTable_checks pair hi
  unfold gridCheck at h
  simp only [decide_eq_true_eq] at h
  refine ⟨h.1,h.2.1,h.2.2.2.2.2.1,h.2.2.2.2.2.2.1,?_⟩
  simpa only [evalCheck,decide_eq_true_eq] using h.2.2.2.2.2.2.2

def microRoot (n : ℕ) := (n:ℝ)/1000000

theorem vetoRoot_bound (n y : ℕ) (ht : 145000 < n)
    (hv : n^3*(100000*(y+10000)) ≤ (50421*10000-842*(y+10000))*1000000^3) :
    rootLo ≤ microRoot n ∧ (microRoot n)^3 ≤ thresholdTop (gridPt y) := by
  have hp : 842*(y+10000) ≤ 50421*10000 := by
    by_contra h
    rw [Nat.sub_eq_zero_of_le (le_of_not_ge h),zero_mul] at hv
    have hk : 0 < n^3*(100000*(y+10000)) := Nat.mul_pos (Nat.pow_pos (by omega)) (by positivity)
    omega
  have hc := (Nat.cast_le (α := ℝ)).mpr hv
  push_cast [Nat.cast_sub hp] at hc
  have hn : (145000:ℝ) < n := by exact_mod_cast ht
  refine ⟨by dsimp [rootLo,microRoot]; linarith,?_⟩
  have hden : 0 < gridPt y+1 := by dsimp [gridPt]; positivity
  change (microRoot n)^3 ≤ vetoUpper/(gridPt y+1)-(vetoUpper-vetoLower)
  rw [le_sub_iff_add_le,le_div_iff₀ hden]
  dsimp [vetoLower,vetoUpper,gridPt,microRoot]
  nlinarith only [hc]

theorem vetoGrid_threshold (pair : Bool) {x y : ℕ} (hx : (if pair then 10000 else 20000) ≤ x)
    (hy : x < y) : thresholdMin pair ≤ gridPt y := by
  cases pair <;> simp only [Bool.false_eq_true,ite_false,ite_true] at hx <;>
    dsimp [thresholdMin,gridPt] <;> apply (le_div_iff₀ (by norm_num)).mpr <;>
    norm_num <;> exact_mod_cast (hx.trans hy.le)

theorem veto_value (pair : Bool) {i : ℕ} (hi : i < (vetoTable pair).length) :
    let q := (vetoTable pair)[i]!
    ENNReal.ofReal (scaledInt q.value) ≤ rowMass pair (gridPt q.y) := by
  dsimp only
  let q := (vetoTable pair)[i]!
  obtain ⟨hx,hy,_,hP,hR⟩ := veto_fields pair hi
  change q.value = 0 ∨ _ at hP hR
  by_cases h : q.value = 0
  · change ENNReal.ofReal (scaledInt q.value) ≤ _
    simp [h,scaledInt]
  obtain ⟨ht,hv⟩ := hP.resolve_left h
  obtain ⟨hT,hZ⟩ := vetoRoot_bound q.t q.y ht hv
  have H := threshold_row_mass pair (vetoGrid_threshold pair hx hy) hT hZ
  have he : (q.value : ℝ) ≤ (rationalValue pair q.y q.t : ℝ) := by exact_mod_cast hR.resolve_left h
  rw [rationalValue_cast,lowerPoly_quad] at he
  apply (ENNReal.ofReal_le_ofReal ?_).trans H
  apply (div_le_iff₀ (by norm_num [fixedScale] : (0:ℝ)<fixedScale)).mpr
  change _ ≤ (microRoot q.t-rootLo)*quadEval (lowerPoly pair (gridPt q.y) (microRoot q.t))*(fixedScale:ℝ)
  simpa only [microRoot,gridPt,mul_assoc,mul_comm,mul_left_comm] using he

theorem veto_share_real (pair : Bool) {i : ℕ} (hi : i < (vetoTable pair).length) :
    let q := (vetoTable pair)[i]!
    scaledInt q.share ≤ vetoAmp pair*scaledInt q.gain*scaledInt q.value := by
  let q := (vetoTable pair)[i]!
  have h := (veto_fields pair hi).2.2.1
  change q.share ≤ (if pair then _ else _) at h
  cases pair
  · have H := (scaledInt_mono h)
    change scaledInt q.share ≤ scaledInt (16*q.gain*q.value/(9*fixedScale)) at H
    apply H.trans
    have hr := realNatDiv (16*q.gain*q.value) (d := 9*fixedScale) (by decide)
    change ((16*q.gain*q.value/(9*fixedScale) : ℕ):ℝ)/(fixedScale:ℝ) ≤ _
    calc
      _ ≤ ((16*q.gain*q.value:ℕ):ℝ)/(9*fixedScale:ℕ)/(fixedScale:ℝ) := div_le_div_of_nonneg_right hr (Nat.cast_nonneg _)
      _ = _ := by simp only [vetoAmp,scaledInt,fixedScale,Bool.false_eq_true,ite_false]; push_cast; ring
  · have H := (scaledInt_mono h)
    change scaledInt q.share ≤ scaledInt (64*q.gain*q.value/(27*fixedScale)) at H
    apply H.trans
    have hr := realNatDiv (64*q.gain*q.value) (d := 27*fixedScale) (by decide)
    change ((64*q.gain*q.value/(27*fixedScale) : ℕ):ℝ)/(fixedScale:ℝ) ≤ _
    calc
      _ ≤ ((64*q.gain*q.value:ℕ):ℝ)/(27*fixedScale:ℕ)/(fixedScale:ℝ) := div_le_div_of_nonneg_right hr (Nat.cast_nonneg _)
      _ = _ := by simp only [vetoAmp,scaledInt,fixedScale,ite_true]; push_cast; ring

theorem veto_share (pair : Bool) {i : ℕ} (hi : i < (vetoTable pair).length) :
    let q := (vetoTable pair)[i]!
    ENNReal.ofReal (scaledInt q.share) ≤
      ENNReal.ofReal (vetoAmp pair*scaledInt q.gain)*rowMass pair (gridPt q.y) := by
  have h := ENNReal.ofReal_le_ofReal (veto_share_real pair hi)
  rw [ENNReal.ofReal_mul (mul_nonneg (vetoAmp_nonnegative _) (scaledInt_nonneg _))] at h
  exact h.trans (mul_le_mul_right (veto_value pair hi) _)

end HardFloor
end AquilaSpline

end
end

section

noncomputable section

open Set MeasureTheory Finset
open scoped ENNReal

namespace AquilaSpline
namespace HardFloor

def markTail (pair : Bool) (t : ℝ) := if pair then Real.log (max 1 t) else mediumTail (4/3) t

def lineField (pair : Bool) (a z : ℝ) := by
  classical
  exact if inWindow a z then ENNReal.ofReal (vetoAmp pair*markTail pair (markPotential pair a z))*rowWeight z a else 0

def lineMass (pair : Bool) := ∫⁻ a, ∫⁻ z, lineField pair a z

theorem lineField_measurable (pair : Bool) : Measurable (fun p : ℝ × ℝ ↦ lineField pair p.2 p.1) := by
  classical
  have ht : Measurable (markTail pair) := by
    cases pair
    · change Measurable (fun x ↦ cumulative (4/3) x-1-(4/3)*Real.log x)
      exact ((cumulative_continuous _).measurable.sub measurable_const).sub (measurable_const.mul Real.measurable_log)
    · change Measurable (fun x : ℝ ↦ Real.log (max 1 x))
      fun_prop
  exact Measurable.ite inWindow_measurable
    ((measurable_const.mul (ht.comp (markPotential_measurable pair))).ennreal_ofReal.mul rowWeight_measurable) measurable_const

theorem mark_high_one {a z : ℝ} (h : inWindow a z) : 1 ≤ markPotential false a z := by
  have hz := (by norm_num [rootLo] : (0:ℝ) < rootLo^3).trans_le h.1
  have hhalf := h.2.1
  have hal := h.2.2
  change 1 ≤ (vetoLower-z)/(vetoUpper-a)
  have hL : vetoLower < vetoUpper := by norm_num [vetoLower,vetoUpper]
  apply (one_le_div (by linarith : 0 < vetoUpper-a)).mpr
  linarith

theorem veto_envelope (pair : Bool) {a z : ℝ} (h : inWindow a z) :
    (∑ i ∈ range (vetoTable pair).length, if gridPt (vetoTable pair)[i]!.y ≤ markPotential pair a z
      then scaledInt (vetoTable pair)[i]!.gain else 0) ≤ markTail pair (markPotential pair a z) := by
  cases pair
  · exact high_envelope _ (mark_high_one h)
  · exact pair_envelope _

def shareField (pair : Bool) (i : ℕ) (p : ℝ × ℝ) :=
  let q := (vetoTable pair)[i]!
  ENNReal.ofReal (vetoAmp pair*scaledInt q.gain)*rowMask pair (gridPt q.y) p.1 p.2

theorem shareField_measurable (pair : Bool) (i : ℕ) : Measurable (shareField pair i) :=
  measurable_const.mul (rowMask_measurable _ _)

def stepGain (q : DustLine) (t : ℝ) := if gridPt q.y ≤ t then scaledInt q.gain else 0

theorem stepGain_nonnegative (q : DustLine) (t : ℝ) : 0 ≤ stepGain q t := by
  by_cases h : gridPt q.y ≤ t
  · simpa only [stepGain,ite_eq_left h] using scaledInt_nonneg q.gain
  · simp only [stepGain,ite_eq_right h,le_refl]

theorem rowMask_step (pair : Bool) (q : DustLine) {a z : ℝ} (h : inWindow a z) :
    ENNReal.ofReal (vetoAmp pair*scaledInt q.gain)*rowMask pair (gridPt q.y) z a =
      ENNReal.ofReal (vetoAmp pair*stepGain q (markPotential pair a z))*rowWeight z a := by
  by_cases hh : gridPt q.y ≤ markPotential pair a z
  · simp only [rowMask,ite_eq_left (And.intro h hh),stepGain,ite_eq_left hh]
  · simp only [rowMask,ite_eq_right (not_and_of_not_right _ hh),stepGain,ite_eq_right hh,mul_zero,zero_mul,ENNReal.ofReal_zero]

theorem fields_below (pair : Bool) (a z : ℝ) :
    (∑ i ∈ range (vetoTable pair).length, shareField pair i (z,a)) ≤ lineField pair a z := by
  classical
  by_cases h : inWindow a z
  · let ls := vetoTable pair
    let t := markPotential pair a z
    have he (i : ℕ) : shareField pair i (z,a) = ENNReal.ofReal (vetoAmp pair*stepGain ls[i]! t)*rowWeight z a :=
      rowMask_step pair ls[i]! h
    have hn (i : ℕ) (_ : i ∈ range ls.length) : 0 ≤ vetoAmp pair*stepGain ls[i]! t :=
      mul_nonneg (vetoAmp_nonnegative pair) (stepGain_nonnegative _ _)
    change (∑ i ∈ range ls.length, shareField pair i (z,a)) ≤ _
    rw [Finset.sum_congr rfl (fun i _ ↦ he i),← Finset.sum_mul,← ENNReal.ofReal_sum_of_nonneg hn,← Finset.mul_sum]
    change _ ≤ (if inWindow a z then _ else 0)
    rw [ite_eq_left h]
    exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (veto_envelope pair h) (vetoAmp_nonnegative pair))) _
  · have hz (i : ℕ) : shareField pair i (z,a) = 0 := by
      simp only [shareField,rowMask,ite_eq_right (not_and_of_not_left _ h),mul_zero]
    simp only [hz,Finset.sum_const_zero,lineField,ite_eq_right h,le_refl]

theorem gridShare_range (ls : List DustLine) :
    (∑ i ∈ range ls.length, ls[i]!.share) = gridShare ls := by
  induction ls with
  | nil => simp [gridShare]
  | cons x xs ih =>
    rw [List.length_cons,Finset.sum_range_succ']
    simpa [gridShare,add_comm] using congrArg (fun t : ℕ ↦ t+x.share) ih

theorem gridShare_ofReal (ls : List DustLine) :
    ENNReal.ofReal (scaledInt (gridShare ls)) = ∑ i ∈ range ls.length, ENNReal.ofReal (scaledInt ls[i]!.share) := by
  rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ scaledInt_nonneg _)]
  congr 1
  rw [← gridShare_range]
  simp [scaledInt,Finset.sum_div]

theorem veto_rows_integral (pair : Bool) :
    ENNReal.ofReal (scaledInt (gridShare (vetoTable pair))) ≤ lineMass pair := by
  classical
  let ν := (volume : Measure ℝ).prod (volume : Measure ℝ)
  let s := range (vetoTable pair).length
  have hr (i : ℕ) (hi : i ∈ s) : ENNReal.ofReal (scaledInt (vetoTable pair)[i]!.share) ≤
      ∫⁻ p, shareField pair i p ∂ν := by
    let q := (vetoTable pair)[i]!
    have hv := veto_share pair (Finset.mem_range.mp hi)
    have hm := lintegral_prod (fun p : ℝ × ℝ ↦ rowMask pair (gridPt q.y) p.1 p.2)
      (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ)) (rowMask_measurable _ _).aemeasurable
    change ENNReal.ofReal (scaledInt q.share) ≤ ∫⁻ p, ENNReal.ofReal (vetoAmp pair*scaledInt q.gain)*rowMask pair (gridPt q.y) p.1 p.2 ∂ν
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    rw [hm]
    exact hv
  rw [gridShare_ofReal]
  calc
    _ ≤ ∑ i ∈ s, ∫⁻ p, shareField pair i p ∂ν := Finset.sum_le_sum hr
    _ = ∫⁻ p, ∑ i ∈ s, shareField pair i p ∂ν := (lintegral_finsetSum s (fun i _ ↦ shareField_measurable pair i)).symm
    _ ≤ ∫⁻ p, lineField pair p.2 p.1 ∂ν := lintegral_mono (fun p ↦ fields_below pair p.2 p.1)
    _ = _ := lintegral_prod_symm _ (lineField_measurable pair).aemeasurable

theorem total_grid_integral :
    ENNReal.ofReal (scaledInt (gridShare highTable+gridShare pairTable)) ≤ lineMass false+lineMass true := by
  rw [scaledInt_add,ENNReal.ofReal_add (scaledInt_nonneg _) (scaledInt_nonneg _)]
  exact add_le_add (veto_rows_integral false) (veto_rows_integral true)

def combinedTail (a z : ℝ) :=
  mediumTail (4/3) ((vetoLower-z)/(vetoUpper-a))+(4/3)*Real.log (max 1 (a/(1-2*a-z)))

def combinedField (a z : ℝ) := by
  classical
  exact if inWindow a z then ENNReal.ofReal ((4/3)^2*combinedTail a z)*rowWeight z a else 0

theorem lineField_add (a z : ℝ) : lineField false a z+lineField true a z = combinedField a z := by
  by_cases h : inWindow a z
  · have hh := mediumTail_nonneg (by norm_num : (0:ℝ) ≤ 4/3) (mark_high_one h)
    have hp := Real.log_nonneg (le_max_left (1:ℝ) (a/(1-2*a-z)))
    change 0 ≤ mediumTail (4/3) ((vetoLower-z)/(vetoUpper-a)) at hh
    simp only [lineField,combinedField,ite_eq_left h,vetoAmp,markTail,markPotential,Bool.false_eq_true,ite_false,ite_true,
      ← add_mul,← ENNReal.ofReal_add (mul_nonneg (by norm_num : (0:ℝ) ≤ 16/9) hh)
        (mul_nonneg (by norm_num : (0:ℝ) ≤ 64/27) hp)]
    congr 2
    dsimp [combinedTail]
    ring
  · simp only [lineField,combinedField,ite_eq_right h,add_zero]

theorem combined_numeric :
    ENNReal.ofReal (8059206/100000000) ≤ ∫⁻ a, ∫⁻ z, combinedField a z := by
  have hh := total_grid_integral
  have hnum : gridShare highTable+gridShare pairTable = 8059206 := by have h := total_grid_share; omega
  rw [hnum] at hh
  have hc : scaledInt 8059206 = 8059206/100000000 := by norm_num [scaledInt,fixedScale]
  rw [hc] at hh
  apply hh.trans_eq
  dsimp only [lineMass]
  have hm (pair : Bool) : Measurable (fun p : ℝ × ℝ ↦ lineField pair p.1 p.2) :=
    (lineField_measurable pair).comp measurable_swap
  rw [← lintegral_add_left (hm false).lintegral_prod_right']
  apply lintegral_congr
  intro a
  rw [← lintegral_add_left ((hm false).of_uncurry_left)]
  exact lintegral_congr (fun z ↦ lineField_add a z)

end HardFloor
end AquilaSpline

end
end
