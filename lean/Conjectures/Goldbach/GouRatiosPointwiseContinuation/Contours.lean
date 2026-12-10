import Mathlib
import Conjectures.Goldbach.GouRatiosPointwiseContinuation.ContourBase
import Conjectures.Goldbach.GouRatiosPointwiseContinuation.ContourIntegrand
open scoped Topology
open Complex Set MeasureTheory Filter
open GouContourIntegrand GouSelectorTransform
namespace GouContours
noncomputable section

theorem line_eq (x:ℝ) {q:ℕ} (hq:1<q) {a:ℝ} (ha:0<a) (ha1:a≠1) :
    (fun y:ℝ=>regular x q ((a:ℂ)+(y:ℂ)*I))=(fun y:ℝ=>integrand x q ((a:ℂ)+(y:ℂ)*I)) := by
  funext y
  apply regular_eq x hq (by simpa using ha)
  intro h
  have hh:=congrArg Complex.re h
  exact ha1 (by simpa using hh)

theorem nonprincipal_shift {x a b:ℝ} (hx:1 ≤ x) (ha:0<a) (hab:a<b) (hb:b ≤ 3/2)
    (ha1:a≠1) (hb1:b≠1) {q:ℕ} (hq:1<q) :
    (∫y:ℝ,integrand x q ((b:ℂ)+(y:ℂ)*I))=(∫y:ℝ,integrand x q ((a:ℂ)+(y:ℂ)*I)) := by
  obtain ⟨C,hC,hdec⟩:=integrand_decay ha hx q
  have hc:ContinuousOn (regular x q) {z:ℂ|a ≤ z.re ∧ z.re ≤ b}:=by
    intro z hz
    exact (regular_analytic (by linarith : 0<x) q (ha.trans_le hz.1)).continuousAt.continuousWithinAt
  have hl:Integrable (fun y:ℝ=>regular x q ((a:ℂ)+(y:ℂ)*I)):=by
    rw [line_eq x hq ha ha1]
    exact integrand_vertical ha ha1 (hab.le.trans hb) hx q
  have hr:Integrable (fun y:ℝ=>regular x q ((b:ℂ)+(y:ℂ)*I)):=by
    rw [line_eq x hq (ha.trans hab) hb1]
    exact integrand_vertical (ha.trans hab) hb1 hb hx q
  have hh:=GouContourBase.vertical_integral_eq_of_simplePole
    (f:=regular x q) (g:=regular x q) (p:=(((a+b)/2:ℝ):ℂ)) (r:=0) (A:=2)
    (by simp; linarith : a<(((a+b)/2:ℝ):ℂ).re)
    (by simp; linarith : (((a+b)/2:ℝ):ℂ).re<b) hC.le hc
    (fun z hz _ _=>(regular_analytic (by linarith : 0<x) q (ha.trans hz)).differentiableAt)
    (fun z _ _ _=>by simp) hl hr ?_
  · simpa only [line_eq x hq ha ha1,line_eq x hq (ha.trans hab) hb1,mul_zero,add_zero] using hh
  · intro u hu y hy
    rw [regular_eq x hq (by simpa using ha.trans_le hu.1) (by
      intro h
      have hh:=congrArg Complex.im h
      simp at hh
      rw [hh,abs_zero] at hy
      norm_num at hy)]
    exact hdec u y ⟨hu.1,hu.2.trans hb⟩ hy

theorem principal_shift {x a b:ℝ} (hx:1 ≤ x) (ha:0<a) (ha1:a<1) (hb1:1<b) (hb:b ≤ 3/2) :
    (∫y:ℝ,integrand x 1 ((b:ℂ)+(y:ℂ)*I))=
      (∫y:ℝ,integrand x 1 ((a:ℂ)+(y:ℂ)*I))+(2*(Real.pi:ℂ))*((x:ℂ)*M 1) := by
  obtain ⟨C,hC,hdec⟩:=integrand_decay ha hx 1
  let g:ℂ→ℂ:=dslope (numerator x) 1
  have hg {z:ℂ} (hz:0<z.re):AnalyticAt ℂ g z:=
    (numerator_analytic (by linarith : 0<x) hz).dslope 1
  apply GouContourBase.vertical_integral_eq_of_simplePole (g:=g) (p:=1) (A:=2)
    (by simpa using ha1) (by simpa using hb1) hC.le
  · intro z hz
    exact (hg (ha.trans_le hz.1)).continuousAt.continuousWithinAt
  · intro z hz _ _
    exact (hg (ha.trans hz)).differentiableAt
  · intro z hz _ hz1
    dsimp [g]
    rw [dslope_of_ne _ hz1,slope_def_field,numerator_eq x (ha.trans_le hz) hz1,numerator_one]
    field_simp [sub_ne_zero.mpr hz1]
    ring
  · exact integrand_vertical ha ha1.ne ((ha1.trans hb1).le.trans hb) hx 1
  · exact integrand_vertical (by linarith) hb1.ne' hb hx 1
  · intro u hu y hy
    exact hdec u y ⟨hu.1,hu.2.trans hb⟩ hy

end
end GouContours
