import Conjectures.TwinPrimes.GouRatiosFixedShifts.CompactMellin

open scoped Topology ContDiff
open Complex Set Filter MeasureTheory Real
namespace GouFixed.Window
noncomputable section

def shape : ContDiffBump (3/2:ℝ) := ⟨1/8,1/4,by norm_num,by norm_num⟩
def density := shape.normed volume
def box (κ ρ u : ℝ) := ∫ v : ℝ, if v^ρ < u ∧ u ≤ κ*v^ρ then density v else 0
def radial (κ ρ u : ℝ) := Real.sqrt u * box κ ρ u

lemma density_supp : Function.support density ⊆ Icc 1 2 := by
  intro t ht
  change t ∈ Function.support (shape.normed volume) at ht
  rw [shape.support_normed_eq,Metric.mem_ball,Real.dist_eq] at ht
  change |t-3/2| < 1/4 at ht
  have ⟨_,_⟩ := abs_lt.mp ht
  constructor <;> linarith

lemma density_nonneg (v:ℝ) : 0≤density v := shape.nonneg_normed v
lemma density_mass : (∫ v, density v) = 1 := shape.integral_normed
lemma density_smooth : ContDiff ℝ ∞ density := shape.contDiff_normed

private lemma hset (κ ρ u : ℝ) : MeasurableSet {v:ℝ | v^ρ<u ∧ u≤κ*v^ρ} :=
  (measurableSet_lt (show Measurable (fun v : ℝ => v^ρ) by fun_prop) (measurable_const (a:=u))).inter
    (measurableSet_le (measurable_const (a:=u)) (show Measurable (fun v:ℝ => κ*v^ρ) by fun_prop))

lemma box_bounds (κ ρ u : ℝ) : 0≤box κ ρ u ∧ box κ ρ u ≤1 := by
  have he : box κ ρ u = ∫ v in {v:ℝ | v^ρ<u ∧ u≤κ*v^ρ}, density v := by
    rw [← integral_indicator (hset κ ρ u)]
    unfold box
    apply integral_congr_ae
    exact .of_forall fun v => by simp [Set.indicator_apply]
  rw [he]
  exact ⟨integral_nonneg (fun _ => density_nonneg _), (setIntegral_le_integral shape.integrable_normed
    (.of_forall density_nonneg)).trans_eq density_mass⟩

lemma box_vanish {κ ρ u : ℝ} (hκ : 0≤κ) (hρ : 0≤ρ) (hu : u≤1 ∨ κ*2^ρ<u) :
    box κ ρ u=0 := by
  apply integral_eq_zero_of_ae
  refine .of_forall fun v => ?_
  change (if v^ρ < u ∧ u≤κ*v^ρ then density v else 0) = 0
  split_ifs with hv
  · by_contra hn
    have hb := density_supp hn
    rcases hu with hl | hr
    · linarith [Real.one_le_rpow hb.1 hρ, hv.1]
    · have h := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (zero_le_one.trans hb.1) hb.2 hρ) hκ
      linarith [hv.2]
  · rfl

lemma box_plateau {κ ρ u : ℝ} (hκ : 0≤κ) (hρ : 0≤ρ) (hu : 2^ρ<u) (hu' : u≤κ) :
    box κ ρ u=1 := by
  rw [← density_mass]
  apply integral_congr_ae
  refine .of_forall fun v => ?_
  by_cases hv : density v=0
  · simp [hv]
  · have hb := density_supp hv
    have hlo := (Real.rpow_le_rpow (zero_le_one.trans hb.1) hb.2 hρ).trans_lt hu
    have hhi := hu'.trans (le_mul_of_one_le_right hκ (Real.one_le_rpow hb.1 hρ))
    simp [hlo,hhi]

def primitive (x : ℝ) := ∫ v in (0:ℝ)..x, density v

lemma primitive_smooth : ContDiff ℝ ∞ primitive := by
  have hd (x:ℝ) : HasDerivAt primitive (density x) x :=
    intervalIntegral.integral_hasDerivAt_right (shape.continuous_normed.intervalIntegrable 0 x)
      (shape.continuous_normed.stronglyMeasurableAtFilter volume (𝓝 x)) shape.continuous_normed.continuousAt
  rw [contDiff_infty_iff_deriv]
  refine ⟨fun x => (hd x).differentiableAt, ?_⟩
  simpa only [funext fun x => (hd x).deriv] using density_smooth

lemma box_eq_primitive {κ ρ u : ℝ} (hk : 1≤κ) (hr : 0<ρ) (hu : 0<u) :
    box κ ρ u=primitive (u^ρ⁻¹)-primitive ((u/κ)^ρ⁻¹) := by
  let A := (u/κ)^ρ⁻¹
  let B := u^ρ⁻¹
  have hk0 := zero_lt_one.trans_le hk
  have hAB : A≤B := Real.rpow_le_rpow (div_nonneg hu.le hk0.le) (div_le_self hu.le hk) (inv_pos.mpr hr).le
  have hden : Continuous density := shape.continuous_normed
  rw [primitive,primitive, intervalIntegral.integral_interval_sub_left (hden.intervalIntegrable 0 B)
    (hden.intervalIntegrable 0 A),intervalIntegral.integral_of_le hAB, ← integral_Ico_eq_integral_Ioc,
    ← integral_indicator measurableSet_Ico]
  apply integral_congr_ae
  refine .of_forall fun v => ?_
  by_cases hv : density v=0
  · simp [Set.indicator_apply,hv]
  · have hb := density_supp hv
    have hv0 := zero_le_one.trans hb.1
    have hA : A≤v ↔ u≤κ*v^ρ := by
      rw [show A=(u/κ)^ρ⁻¹ from rfl, Real.rpow_inv_le_iff_of_pos (div_nonneg hu.le hk0.le) hv0 hr, div_le_iff₀ hk0]
      rw [mul_comm]
    have hB : v<B ↔ v^ρ<u := Real.lt_rpow_inv_iff_of_pos hv0 hu.le hr
    simp only [Set.indicator, Set.mem_Ico, hA, hB, and_comm]

lemma radial_smooth {κ ρ : ℝ} (hk : 1≤κ) (hr : 0<ρ) : ContDiff ℝ ∞ (radial κ ρ) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : 0<x
  · have he : radial κ ρ =ᶠ[𝓝 x] fun u : ℝ =>
        Real.sqrt u * (primitive (u^ρ⁻¹)-primitive ((u/κ)^ρ⁻¹)) := by
      filter_upwards [lt_mem_nhds hx] with u hu
      rw [radial,box_eq_primitive hk hr hu]
    apply ContDiffAt.congr_of_eventuallyEq _ he
    have hd1 : ContDiffAt ℝ ∞ (fun u:ℝ=>u^ρ⁻¹) x := Real.contDiffAt_rpow_const_of_ne hx.ne'
    have hd2 : ContDiffAt ℝ ∞ (fun u:ℝ=>(u/κ)^ρ⁻¹) x :=
      (Real.contDiffAt_rpow_const_of_ne (div_pos hx (zero_lt_one.trans_le hk)).ne').comp x (contDiffAt_id.div_const κ)
    exact (Real.contDiffAt_sqrt hx.ne').mul ((primitive_smooth.contDiffAt.comp x hd1).sub (primitive_smooth.contDiffAt.comp x hd2))
  · apply (contDiffAt_const (c:=(0:ℝ))).congr_of_eventuallyEq
    filter_upwards [gt_mem_nhds (show x<1 by linarith)] with u hu
    simp [radial,box_vanish (zero_le_one.trans hk) hr.le (Or.inl hu.le)]

lemma radial_support {κ ρ : ℝ} (hk : 1≤κ) (hr : 0≤ρ) :
    Function.support (radial κ ρ) ⊆ Icc 1 (κ*2^ρ) := by
  intro u hu
  by_contra hn
  have hh : u≤1 ∨ κ*2^ρ<u := by
    by_cases h:u<1
    · exact .inl h.le
    · exact .inr (lt_of_not_ge (fun e => hn ⟨le_of_not_gt h,e⟩))
  exact hu (by rw [radial,box_vanish (zero_le_one.trans hk) hr hh,mul_zero])

def area (κ ρ : ℝ) := ∫ u in Ioi (0:ℝ), (box κ ρ u)^2

theorem area_complex (κ ρ : ℝ) :
    (∫ u in Ioi (0:ℝ), (radial κ ρ u:ℂ)*(radial κ ρ u:ℂ)/(u:ℂ)) = (area κ ρ:ℂ) := by
  rw [area,←integral_complex_ofReal]
  refine setIntegral_congr_fun measurableSet_Ioi fun u hu => ?_
  have hu' : u≠0 := ne_of_gt hu
  norm_cast
  unfold radial
  field_simp
  nlinarith only [congrArg (fun r:ℝ=>r*box κ ρ u^2) (Real.sq_sqrt hu.le)]

lemma two_pow_le_one_add {ρ : ℝ} (hr : 0≤ρ) (hr' : ρ≤1) : (2:ℝ)^ρ ≤ 1+ρ := by
  simpa only [one_add_one_eq_two,mul_one] using rpow_one_add_le_one_add_mul_self
    (by norm_num : (-1:ℝ)≤1) hr hr'

theorem area_error {κ ρ:ℝ} (hk : 1≤κ) (hk' : κ≤2) (hr : 0<ρ) (hr' : ρ≤1)
    (hwin : (2:ℝ)^ρ≤κ) : |area κ ρ-(κ-1)|≤2*ρ := by
  let b := box κ ρ
  let E := κ*2^ρ
  have h2 := Real.one_le_rpow (by norm_num : (1:ℝ)≤2) hr.le
  have hE : 1≤E := one_le_mul_of_one_le_of_one_le hk h2
  have hc : ContinuousOn b (Ioi 0) := by
    intro u hu
    have he : b =ᶠ[𝓝 u] fun x:ℝ => primitive (x^ρ⁻¹)-primitive ((x/κ)^ρ⁻¹) := by
      filter_upwards [lt_mem_nhds (show 0<u from hu)] with x hx
      exact box_eq_primitive hk hr hx
    apply ContinuousAt.continuousWithinAt
    apply ContinuousAt.congr_of_eventuallyEq _ he
    exact (primitive_smooth.continuous.continuousAt.comp (f:=fun x:ℝ=>x^ρ⁻¹)
      (Real.continuousAt_rpow_const _ _ (.inl hu.ne'))).sub
      (primitive_smooth.continuous.continuousAt.comp (f:=fun x:ℝ=>(x/κ)^ρ⁻¹)
        ((Real.continuousAt_rpow_const _ _ (.inl (div_pos hu (zero_lt_one.trans_le hk)).ne')).comp
          (f:=fun x:ℝ=>x/κ) (continuousAt_id.div_const _)))
  let f (u:ℝ) := b u^2
  have hs (u:ℝ) (hu:u∉Ioc 1 E) : f u=0 := by
    have h : u≤1 ∨ E<u := by by_cases h1 : 1<u; exact .inr (lt_of_not_ge fun h2 => hu ⟨h1,h2⟩); exact .inl (le_of_not_gt h1)
    simp [f,b,box_vanish (zero_le_one.trans hk) hr.le h]
  have hEq : area κ ρ = ∫ u in Ioc 1 E, f u := by
    change (∫u in Ioi (0:ℝ), f u) = _
    rw [← integral_indicator measurableSet_Ioi]
    apply Eq.symm
    rw [← integral_indicator measurableSet_Ioc]
    exact integral_congr_ae (.of_forall fun u=>by
      by_cases h:u∈Ioc 1 E
      · have h0 : u∈Ioi (0:ℝ) := zero_lt_one.trans h.1
        simp [h,h0]
      · simp [indicator_apply,h,hs u h])
  have hfc : ContinuousOn f (Icc 1 E) := (hc.mono (show Icc 1 E ⊆ Ioi (0:ℝ) from fun _ hu=>zero_lt_one.trans_le hu.1)).pow 2
  have hi : IntegrableOn f (Ioc 1 E) := (hfc.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
  have hU : area κ ρ ≤ E-1 := by
    rw [hEq]
    calc _ ≤ ∫ _u in Ioc (1:ℝ) E,(1:ℝ) := by
               apply integral_mono_ae hi (integrableOn_const (measure_Ioc_lt_top.ne))
               exact .of_forall fun u => by
                 have hb := box_bounds κ ρ u
                 exact (pow_le_pow_left₀ hb.1 hb.2 2).trans_eq (one_pow 2)
         _ = _ := by simp [Real.volume_real_Ioc_of_le hE]
  have hsub : Ioc ((2:ℝ)^ρ) κ ⊆ Ioc 1 E := fun _ hu=> ⟨h2.trans_lt hu.1,
      hu.2.trans (le_mul_of_one_le_right (zero_le_one.trans hk) h2)⟩
  have hlo : κ-2^ρ ≤ area κ ρ := by
    rw [hEq]
    calc _ = ∫ _u in Ioc ((2:ℝ)^ρ) κ,(1:ℝ) := by simp [Real.volume_real_Ioc_of_le hwin]
         _ = ∫ u in Ioc ((2:ℝ)^ρ) κ,f u := setIntegral_congr_fun measurableSet_Ioc fun u hu=> by
               simp [f,b,box_plateau (zero_le_one.trans hk) hr.le hu.1 hu.2]
         _ ≤ _ := setIntegral_mono_set hi (.of_forall fun u=>sq_nonneg (b u)) (Filter.Eventually.of_forall hsub)
  have hρ := two_pow_le_one_add hr.le hr'
  rw [abs_le]; dsimp [E] at hU
  constructor
  · linarith
  · nlinarith [mul_le_mul_of_nonneg_left hρ (zero_le_one.trans hk),mul_le_mul_of_nonneg_right hk' hr.le]

end
end GouFixed.Window
