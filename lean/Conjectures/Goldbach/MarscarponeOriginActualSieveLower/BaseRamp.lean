import Conjectures.Goldbach.MarscarponeOriginActualSieveLower.BasePolynomial

namespace OriginSieve
open Finset Filter MeasureTheory intervalIntegral
open BuchstabSwitching ChenCore BjsBridge ChenMertens SieveDirect
open scoped BigOperators Classical Topology
noncomputable section

def ramp (u v : ℝ) := min 1 (max 0 ((1-u-2*v)*1000000+1)) / (1-u-v)

lemma ramp_cont : ContinuousOn (fun p : ℝ × ℝ => ramp p.1 p.2)
    (Set.Icc αg (1/3) ×ˢ Set.Icc (1/3) (1/2)) := by
  unfold ramp
  refine ContinuousOn.div (f := fun p : ℝ × ℝ => min 1 (max 0 ((1-p.1-2*p.2)*1000000+1)))
    (g := fun p => 1-p.1-p.2) (by fun_prop) (by fun_prop) ?_
  intro p hp
  change 1-p.1-p.2 ≠ 0
  linarith [hp.1.2,hp.2.2]

lemma outer_cont : ContinuousOn outer (Set.Icc αg (1/3)) := by
  unfold outer
  refine ContinuousOn.div (f := fun u : ℝ => Real.log (2-3*u) + 4/100000) (g := fun u => 1-u)
    (ContinuousOn.add (ContinuousOn.log (f := fun u => 2-3*u) (by fun_prop) ?_)
    continuousOn_const) (by fun_prop) ?_
  all_goals intro u hu; linarith [hu.2]

lemma outer_bound : (∫ u in αg..(1/3 : ℝ), 1/u * outer u) ≤ 5296/10000 := by
  have hab : αg ≤ 1/3 := by norm_num [αg]
  have hc : ContinuousOn (fun u : ℝ => 1/u) (Set.Icc αg (1/3)) :=
    continuousOn_const.div continuousOn_id (by
      intro u hu; change u ≠ 0; unfold αg at hu; linarith [hu.1])
  have hd : ContinuousOn (fun u : ℝ => approx u / (1-u)) (Set.Icc αg (1/3)) :=
    ContinuousOn.div (f := approx) (g := fun u => 1-u) (by unfold approx; fun_prop) (by fun_prop) (by
      intro u hu; linarith [hu.2])
  have hi := (hc.mul hd).intervalIntegrable_of_Icc (μ := volume) hab
  refine le_trans (intervalIntegral.integral_mono_on hab
    ((hc.mul outer_cont).intervalIntegrable_of_Icc hab) hi ?_) ?_
  · intro u hu
    have : 0 < u := by unfold αg at hu; linarith [hu.1]
    exact mul_le_mul_of_nonneg_left (approx_le u hu) (by positivity)
  · rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := primitive) (by
      intro u hu; rw [Set.uIcc_of_le hab] at hu; exact primitive_deriv u hu) hi]
    exact end_bound

def prim (u v : ℝ) := (Real.log v - Real.log (1-u-v))/(1-u)

lemma prim_deriv {u v : ℝ} (hu : u ≤ 1/3) (hv : v ∈ Set.Icc (1/3 : ℝ) (1/2)) :
    HasDerivAt (prim u) (1/v*(1/(1-u-v))) v := by
  have hp : 0 < v := by linarith [hv.1]
  have hq : 0 < 1-u-v := by linarith [hv.2]
  have hr : 0 < 1-u := by linarith
  convert! ((Real.hasDerivAt_log hp.ne').sub
    (((hasDerivAt_id' v).const_sub (1-u)).log hq.ne')).div_const (1-u) using 1
  field_simp
  ring

set_option maxHeartbeats 500000 in
lemma ramp_integral (u : ℝ) (hu : u ∈ Set.Icc αg (1/3)) :
    (∫ v in (1/3 : ℝ)..(1/2), 1/v*ramp u v) + 1/100000 ≤ outer u := by
  obtain ⟨ha,hb⟩ := hu
  unfold αg at ha
  let w := (1-u+1/1000000)/2
  have hl : 1/3 ≤ w := by unfold w; linarith
  have hr : w ≤ 1/2 := by unfold w; linarith
  have hc : ContinuousOn (fun v : ℝ => 1/v) (Set.Icc (1/3) (1/2)) :=
    continuousOn_const.div continuousOn_id (by intro v h; change v ≠ 0; linarith [h.1])
  have hf : ContinuousOn (fun v => 1/v * ramp u v) (Set.Icc (1/3) (1/2)) := hc.mul (ramp_cont.comp (f := fun v : ℝ => (u,v))
    (continuousOn_const.prodMk continuousOn_id) (s := Set.Icc (1/3) (1/2)) (fun v hv => ⟨⟨ha,hb⟩,hv⟩))
  have hg : ContinuousOn (fun v : ℝ => 1/(1-u-v)) (Set.Icc (1/3) (1/2)) :=
    ContinuousOn.div (g := fun v => 1-u-v) continuousOn_const (by fun_prop) (by intro v h; change 1-u-v ≠ 0; linarith [h.2])
  have h1 := (hf.mono (Set.Icc_subset_Icc le_rfl hr)).intervalIntegrable_of_Icc (μ := volume) hl
  have h2 := (hf.mono (Set.Icc_subset_Icc hl le_rfl)).intervalIntegrable_of_Icc (μ := volume) hr
  have h3 := ((hc.mul hg).mono (Set.Icc_subset_Icc le_rfl hr)).intervalIntegrable_of_Icc (μ := volume) hl
  have hi := intervalIntegral.integral_mono_on hl h1 h3 (by
    intro v hv
    have hv0 : 0 < v := by linarith [hv.1]
    change 1/v * (min 1 (max 0 ((1-u-2*v)*1000000+1)) / (1-u-v)) ≤ 1/v * (1/(1-u-v))
    exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (min_le_left (1 : ℝ) (max 0 ((1-u-2*v)*1000000+1)))
      (by linarith [hv.2] : 0 ≤ 1-u-v)) (by positivity))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := prim u) (by
    intro v hv; rw [Set.uIcc_of_le hl] at hv; exact prim_deriv hb ⟨hv.1,hv.2.trans hr⟩) h3] at hi
  have he : (∫ v in w..(1/2 : ℝ), 1/v*ramp u v) = 0 := by
    rw [← intervalIntegral.integral_zero (a := w) (b := (1/2 : ℝ)) (μ := volume) (E := ℝ)]
    refine intervalIntegral.integral_congr (fun v hv => ?_)
    rw [Set.uIcc_of_le hr] at hv
    have hx : (1-u-2*v)*1000000+1 ≤ 0 := by unfold w at hv; linarith [hv.1]
    simp [ramp,max_eq_left hx]
  rw [← intervalIntegral.integral_add_adjacent_intervals h1 h2, he, add_zero]
  have hp : 0 < 1-u := by linarith
  have hq : 0 < 1-u-w := by linarith
  have hv : 0 < w := by linarith
  have hk := Real.log_le_sub_one_of_pos (div_pos hv hq)
  rw [Real.log_div hv.ne' hq.ne'] at hk
  have hd : w/(1-u-w) ≤ 1+1/100000 := by
    rw [div_le_iff₀ hq]; unfold w; linarith
  have hj : Real.log (2-3*u) = Real.log (1-u-1/3) - Real.log (1/3) := by
    rw [← Real.log_div (by linarith) (by norm_num), show (1-u-1/3)/(1/3) = 2-3*u by ring]
  refine (add_le_add_left hi _).trans ?_
  unfold prim outer
  rw [hj]
  field_simp
  linarith

end
end OriginSieve
