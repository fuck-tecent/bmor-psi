import Conjectures.Goldbach.DeshouillersIwaniec1982AdditiveDivisor2over3.Part002
import Conjectures.Goldbach.DeshouillersIwaniec1982AdditiveDivisor2over3.Part003

section
namespace DiAdditiveResearch.Stationary
open Set Real MeasureTheory Complex Filter
open scoped ContDiff Topology
noncomputable section

theorem rad_smooth : ContDiff ℝ ∞ rad := by
  unfold rad
  exact ((contDiff_id.pow 2).add contDiff_const).sqrt (fun x => by positivity)
theorem radius_smooth (r₀ : ℝ) : ContDiff ℝ ∞ (radius r₀) := by
  unfold radius root
  exact contDiff_const.mul (((contDiff_id.add rad_smooth).div_const 2).pow 2)
theorem radius_strict {r₀ : ℝ} (hr : 0 < r₀) : StrictMono (radius r₀) := by
  apply strictMono_of_deriv_pos
  intro y
  rw [(radius_hasDerivAt r₀ y).deriv]
  exact div_pos (mul_pos (by norm_num) (radius_pos hr y)) (rad_pos y)

def chartWeight (w : ℝ → ℂ) (r₀ y : ℝ) := (2/rad y:ℝ) • w (radius r₀ y)
theorem chartWeight_smooth {w : ℝ → ℂ} (hw : ContDiff ℝ ∞ w) (r₀ : ℝ) :
    ContDiff ℝ ∞ (chartWeight w r₀) :=
  (contDiff_const.div rad_smooth (fun y => (rad_pos y).ne')).smul (hw.comp (radius_smooth r₀))

theorem radius_edges {r₀ : ℝ} (hl : 1/8 ≤ r₀) (hh : r₀ ≤ 8) :
    radius r₀ (-7) < 1/2 ∧ 4 < radius r₀ 7 := by
  have ht := root_pos (-7)
  have h1 := root_quad (-7)
  have hm : root (-7) ≤ 1/7 := by nlinarith [sq_nonneg (root (-7))]
  have hp := root_pos 7
  have h2 := root_sub_inv 7
  have ht2 : 7 ≤ root 7 := by linarith [inv_pos.mpr hp]
  constructor
  · unfold radius
    have h := mul_le_mul_of_nonneg_right hh (sq_nonneg (root (-7)))
    nlinarith only [h, pow_le_pow_left₀ ht.le hm 2]
  · unfold radius
    have h := mul_le_mul_of_nonneg_right hl (sq_nonneg (root 7))
    nlinarith only [h, pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 7) ht2 2]

theorem chartWeight_support {r₀ : ℝ} (hl : 1/8 ≤ r₀) (hh : r₀ ≤ 8)
    {w : ℝ → ℂ} (hs : ∀ r ∉ Ioo (1/2:ℝ) 4, w r = 0) :
    ∀ y ∉ Ioo (-7:ℝ) 7, chartWeight w r₀ y = 0 := by
  have hm := (radius_strict (show 0 < r₀ by linarith)).monotone
  have he := radius_edges hl hh
  intro y hy
  have h : radius r₀ y ∉ Ioo (1/2:ℝ) 4 := by
    by_cases ha : y ≤ -7
    · exact fun h => (not_lt_of_ge (hm ha)) (he.1.trans h.1)
    · have hb : 7 ≤ y := le_of_not_gt fun hb => hy ⟨lt_of_not_ge ha,hb⟩
      exact fun h => (not_lt_of_ge (hm hb)) (h.2.trans he.2)
  simp [chartWeight,hs _ h]

theorem profile_fixed_window {r₀ : ℝ} (hl : 1/8 ≤ r₀) (hh : r₀ ≤ 8)
    {w : ℝ → ℂ} (hw : Continuous w) (hs : ∀ r ∉ Ioo (1/2:ℝ) 4, w r = 0) (v : ℝ) :
    quadraticProfile w r₀ v = moment (-8) 8 v 0 (chartWeight w r₀) := by
  let L := ordinate r₀ (1/2)
  let H := ordinate r₀ 4
  have hr : 0 < r₀ := by linarith
  have hm := radius_strict hr
  have hlr : radius r₀ L = 1/2 := radius_ordinate hr (by norm_num)
  have hhr : radius r₀ H = 4 := radius_ordinate hr (by norm_num)
  have he := radius_edges hl hh
  have hL : -8 ≤ L := by
    have hh : -7 < L := hm.lt_iff_lt.mp (hlr ▸ he.1)
    linarith
  have hH : H ≤ 8 := by
    have hh : H < 7 := hm.lt_iff_lt.mp (hhr ▸ he.2)
    linarith
  let G (y : ℝ) := chartWeight w r₀ y * wave v y
  have hg : Continuous G := ((continuous_const.div rad_smooth.continuous fun y => (rad_pos y).ne').smul
    (hw.comp (radius_smooth r₀).continuous)).mul
    (continuous_iff_continuousAt.mpr fun y => (wave_hasDerivAt v y).continuousAt)
  have hleft : (∫ y in (-8:ℝ)..L, G y) = 0 := by
    apply intervalIntegral.integral_zero_ae
    filter_upwards with y hy
    rw [uIoc_of_le hL] at hy
    have h := (hm.monotone hy.2).trans_eq hlr
    simp [G,chartWeight,hs _ (fun h' => not_lt_of_ge h h'.1)]
  have hright : (∫ y in H..8, G y) = 0 := by
    apply intervalIntegral.integral_zero_ae
    filter_upwards with y hy
    rw [uIoc_of_le hH] at hy
    have h := hhr ▸ (hm.monotone hy.1.le)
    simp [G,chartWeight,hs _ (fun h' => not_lt_of_ge h h'.2)]
  have hsum := intervalIntegral.integral_add_adjacent_intervals (μ:=volume) (hg.intervalIntegrable (-8) L) (hg.intervalIntegrable L H)
  have hsum' := intervalIntegral.integral_add_adjacent_intervals (μ:=volume) (hg.intervalIntegrable (-8) H) (hg.intervalIntegrable H 8)
  rw [hleft,zero_add] at hsum
  rw [hright,add_zero] at hsum'
  simpa only [quadraticProfile,moment,Nat.mul_zero,pow_zero,one_mul,G,L,H,chartWeight,wave] using hsum.trans hsum'
end
end DiAdditiveResearch.Stationary
end

section
namespace DiAdditiveResearch.Stationary
open Set MeasureTheory Complex Filter
open scoped ContDiff Topology
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem joint_y_deriv {F : E → ℝ → ℂ} (hF : ContDiff ℝ ∞ (Function.uncurry F)) :
    ContDiff ℝ ∞ (fun p : E × ℝ => deriv (F p.1) p.2) := by
  let G := fun (p : E × ℝ) (t : ℝ) => F p.1 t
  have hg : ContDiff ℝ ∞ (Function.uncurry G) :=
    hF.comp ((contDiff_fst.comp contDiff_fst).prodMk contDiff_snd)
  exact hg.fderiv_apply (g:=Prod.snd) (k:=fun _ => (1:ℝ)) contDiff_snd contDiff_const (by simp)

theorem joint_lowerAll {F : E → ℝ → ℂ} (hF : ContDiff ℝ ∞ (Function.uncurry F)) (j : ℕ) :
    ContDiff ℝ ∞ (fun p : E × ℝ => lowerAll j (F p.1) p.2) := by
  induction j generalizing F with
  | zero => exact hF
  | succ j ih =>
    apply ih (F:=fun z => lowerWeight j (F z))
    exact (contDiff_const.mul hF).add ((Complex.ofRealCLM.contDiff.comp contDiff_snd).mul (joint_y_deriv hF))

/-- The constants in the quadratic symbol estimate are uniform across every
compact smooth family of windows with a common support. -/
theorem compact_quadratic_symbol {F : E → ℝ → ℂ} (hF : ContDiff ℝ ∞ (Function.uncurry F))
    {K : Set E} (hc : IsCompact K) (hs : ∀ p ∈ K, ∀ y ∉ Ioo (-7:ℝ) 7, F p y = 0)
    (j : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ p ∈ K, ∀ v : ℝ, v ≠ 0 →
    (2*|v|)^j * ‖iteratedDeriv j (fun u => moment (-8) 8 u 0 (F p)) v‖ ≤ C/Real.sqrt |v| := by
  let J := Icc (-8:ℝ) 8
  have hK : IsCompact (K ×ˢ J) := hc.prod isCompact_Icc
  have hL := joint_lowerAll hF j
  have hD := joint_y_deriv (F:=fun z => lowerAll j (F z)) hL
  obtain ⟨U,hU⟩ := hK.exists_bound_of_continuousOn hL.continuous.continuousOn
  obtain ⟨D,hD'⟩ := hK.exists_bound_of_continuousOn hD.continuous.continuousOn
  refine ⟨(max 0 U + 16*max 0 D)*8,by positivity,?_⟩
  intro p hp v hv
  have hsm : ContDiff ℝ ∞ (F p) := hF.comp (contDiff_const.prodMk contDiff_id)
  have ha : F p =ᶠ[𝓝 (-8:ℝ)] 0 := by
    filter_upwards [gt_mem_nhds (show (-8:ℝ)< -7 by norm_num)] with y hy
    exact hs p hp y (fun h => (not_lt_of_ge hy.le) h.1)
  have hb : F p =ᶠ[𝓝 (8:ℝ)] 0 := by
    filter_upwards [lt_mem_nhds (show (7:ℝ)<8 by norm_num)] with y hy
    exact hs p hp y (fun h => (not_lt_of_ge hy.le) h.2)
  have hh := quadratic_symbol_bound (a:=-8) (b:=8) (by norm_num) j _ hsm ha hb (D:=max 0 D)
    (fun y hy => (hD' (p,y) ⟨hp,hy⟩).trans (le_max_right _ _)) v hv
  have hB : ‖lowerAll j (F p) 8‖ ≤ max 0 U := (hU (p,8) ⟨hp,by norm_num [J]⟩).trans (le_max_right _ _)
  refine hh.trans ?_
  rw [show (8:ℝ)- -8 = 16 by norm_num,mul_div_assoc]
  exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)

theorem joint_chartWeight_smooth {w : ℝ → ℂ} (hw : ContDiff ℝ ∞ w) :
    ContDiff ℝ ∞ (Function.uncurry (chartWeight w)) := by
  have hroot : ContDiff ℝ ∞ root := (contDiff_id.add rad_smooth).div_const 2
  have hR : ContDiff ℝ ∞ (Function.uncurry radius) :=
    contDiff_fst.mul ((hroot.comp contDiff_snd).pow 2)
  exact ((contDiff_const.div (rad_smooth.comp contDiff_snd)
    (fun p => (rad_pos p.2).ne')).smul (hw.comp hR))

theorem profile_frequency_symbol {w : ℝ → ℂ} (hw : ContDiff ℝ ∞ w) (hs : ∀ r ∉ Ioo (1/2:ℝ) 4, w r = 0)
    (j : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ r₀ ∈ Icc (1/8:ℝ) 8, ∀ v : ℝ, v ≠ 0 →
      (2*|v|)^j * ‖iteratedDeriv j (quadraticProfile w r₀) v‖ ≤ C/Real.sqrt |v| := by
  obtain ⟨C,hC,h⟩ := compact_quadratic_symbol (joint_chartWeight_smooth hw) (K:=Icc (1/8:ℝ) 8)
    isCompact_Icc (fun R hR => chartWeight_support hR.1 hR.2 hs) j
  refine ⟨C,hC,?_⟩
  intro R hR v hv
  rw [show quadraticProfile w R = (fun u => moment (-8) 8 u 0 (chartWeight w R)) from
    funext (profile_fixed_window hR.1 hR.2 hw.continuous hs)]
  exact h R hR v hv
end
end DiAdditiveResearch.Stationary
end

section
namespace DiAdditiveResearch.Stationary
open Complex MeasureTheory Filter Set
open scoped ContDiff Topology
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

set_option maxHeartbeats 900000 in
theorem joint_y_iter {F : E → ℝ → ℂ} (hF : ContDiff ℝ ∞ (Function.uncurry F)) (i : ℕ) :
    ContDiff ℝ ∞ (fun p : E × ℝ => iteratedDeriv i (F p.1) p.2) := by
  induction i with
  | zero =>
    change ContDiff ℝ ∞ (fun p : E × ℝ => F p.1 p.2) at hF
    simpa only [iteratedDeriv_zero] using hF
  | succ i ih => simp only [iteratedDeriv_succ]; exact joint_y_deriv (F:=fun z => iteratedDeriv i (F z)) ih

set_option maxHeartbeats 900000 in
def parameterJet (i : ℕ) (F : E × ℝ → ℝ → ℂ) (p : E × ℝ) (y : ℝ) : ℂ :=
  iteratedDeriv i (fun R => F (p.1,R) y) p.2

set_option maxHeartbeats 900000 in
theorem parameterJet_smooth {F : E × ℝ → ℝ → ℂ} (hF : ContDiff ℝ ∞ (Function.uncurry F))
    (i : ℕ) : ContDiff ℝ ∞ (Function.uncurry (parameterJet i F)) := by
  let G (p : E × ℝ) (R : ℝ) := F (p.1,R) p.2
  have hG : ContDiff ℝ ∞ (Function.uncurry G) :=
    hF.comp (((contDiff_fst.comp contDiff_fst).prodMk contDiff_snd).prodMk
      (contDiff_snd.comp contDiff_fst))
  exact (joint_y_iter hG i).comp (((contDiff_fst.comp contDiff_fst).prodMk contDiff_snd).prodMk
    (contDiff_snd.comp contDiff_fst))

set_option maxHeartbeats 900000 in
theorem moment_amplitude_derivative {F : ℝ → ℝ → ℂ} (hF : ContDiff ℝ ∞ (Function.uncurry F))
    (a b v R : ℝ) (j : ℕ) :
    HasDerivAt (fun s => moment a b v j (F s))
      (moment a b v j (fun y => deriv (fun s => F s y) R)) R := by
  let K (y : ℝ) := (y:ℂ)^(2*j)*wave v y
  let T (s y : ℝ) := F s y * K y
  let G (s y : ℝ) := deriv (fun t => F t y) s * K y
  have hK : Continuous K := (Complex.continuous_ofReal.pow _).mul
    (continuous_iff_continuousAt.mpr fun y => (wave_hasDerivAt v y).continuousAt)
  have hFx : ContDiff ℝ ∞ (fun p : ℝ × ℝ => deriv (fun s => F s p.2) p.1) :=
    (joint_y_deriv (F:=fun y s => F s y) (hF.comp (contDiff_snd.prodMk contDiff_fst))).comp
      (contDiff_snd.prodMk contDiff_fst)
  have hG : Continuous (Function.uncurry G) := hFx.continuous.mul (hK.comp continuous_snd)
  have hT (s : ℝ) : Continuous (T s) := (hF.continuous.comp (continuous_const.prodMk continuous_id)).mul hK
  obtain ⟨C,hC⟩ := (isCompact_Icc (a:=R-1) (b:=R+1) |>.prod (isCompact_uIcc (a:=a) (b:=b))).exists_bound_of_continuousOn hG.continuousOn
  have hd (s y : ℝ) : HasDerivAt (fun t => T t y) (G s y) s :=
    (((hF.comp (contDiff_id.prodMk contDiff_const)).differentiable (by simp) s).hasDerivAt).mul_const _
  have hder := (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ:=volume) (F:=T) (F':=G) (a:=a) (b:=b) (bound:=fun _ => C)
    (Ioo_mem_nhds (by linarith : R-1<R) (by linarith : R<R+1))
    (Eventually.of_forall fun t => (hT t).aestronglyMeasurable)
    ((hT R).intervalIntegrable _ _) ((hG.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
    (Eventually.of_forall fun y hy s hs => hC (s,y) ⟨Ioo_subset_Icc_self hs,uIoc_subset_uIcc hy⟩)
    intervalIntegrable_const (Eventually.of_forall fun y _ s _ => hd s y)).2
  have eqT (s : ℝ) : (∫ y in a..b,T s y) = moment a b v j (F s) := by
    unfold moment; apply intervalIntegral.integral_congr; intro y _; dsimp [T,K]; ring
  have eqG : (∫ y in a..b,G R y) = moment a b v j (fun y => deriv (fun s => F s y) R) := by
    unfold moment; apply intervalIntegral.integral_congr; intro y _; dsimp [G,K]; ring
  simpa only [eqT,eqG] using hder

set_option maxHeartbeats 900000 in
theorem mixed_jets {F : E × ℝ → ℝ → ℂ} (hF : ContDiff ℝ ∞ (Function.uncurry F))
    (a b v : ℝ) (p : E) (i j : ℕ) :
    iteratedDeriv i (fun R => iteratedDeriv j (fun u => moment a b u 0 (F (p,R))) v) =
      fun R => Complex.I^j * moment a b v j (parameterJet i F (p,R)) := by
  induction i with
  | zero =>
    funext R
    have h := quadratic_frequency_jets a b j (w:=F (p,R)) (hF.continuous.comp (continuous_const.prodMk continuous_id))
    have eq0 : parameterJet 0 F (p,R) = F (p,R) := by
      funext y; exact congrFun (iteratedDeriv_zero (f:=fun r => F (p,r) y)) R
    rw [iteratedDeriv_zero,h,eq0]
  | succ i ih =>
    rw [iteratedDeriv_succ,ih]
    funext R
    have hg : ContDiff ℝ ∞ (Function.uncurry (fun r => parameterJet i F (p,r))) :=
      (parameterJet_smooth hF i).comp ((contDiff_const.prodMk contDiff_fst).prodMk contDiff_snd)
    have h := ((moment_amplitude_derivative hg a b v R j).const_mul (Complex.I^j)).deriv
    have eq1 : (fun y => deriv (fun r => parameterJet i F (p,r) y) R) = parameterJet (i+1) F (p,R) := by
      funext y; unfold parameterJet; rw [iteratedDeriv_succ]
    rw [eq1] at h
    exact h
end
end DiAdditiveResearch.Stationary
end
