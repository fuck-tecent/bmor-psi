import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
open MeasureTheory
open intervalIntegral

theorem Conjectures.TriangleLogSaving.F02c : (∀ (K w : ℝ → ℝ) (M0 M2 W2 N y : ℝ),
  0 < N → 0 ≤ W2 →
  (∀ u : ℝ, 0 ≤ K u) →
  (∀ u : ℝ, K (-u) = K u) →
  MeasureTheory.Integrable K MeasureTheory.volume →
  MeasureTheory.Integrable (fun u : ℝ => u ^ 2 * K u) MeasureTheory.volume →
  (∫ u : ℝ, K u) = M0 →
  (∫ u : ℝ, u ^ 2 * K u) = M2 →
  ContDiff ℝ 2 w →
  (∀ x : ℝ, |deriv (deriv w) x| ≤ W2) →
  MeasureTheory.Integrable (fun x : ℝ => K (N * (y - x)) * w x) MeasureTheory.volume →
  |(∫ x : ℝ, K (N * (y - x)) * w x) - (M0 / N) * w y|
    ≤ W2 * M2 / (2 * N ^ 3)) := by
  intro K w M Q W N y pn pw kp even ik iq im iq' hw hd hi
  let R := fun t => w (y+t)+w (y-t)-2*w y
  let D := fun t => deriv w (y+t)-deriv w (y-t)
  have dw := hw.differentiable (by norm_num)
  have cd := hw.continuous_deriv (by norm_num)
  have dd : Differentiable ℝ (deriv w) :=
    ((contDiff_succ_iff_deriv (n:=1)).mp (hw.of_le (by norm_num))).2.2.differentiable one_ne_zero
  have dc : Continuous D := by unfold D;fun_prop
  have dr (t : ℝ) : HasDerivAt R (D t) t := by
    have h := (((dw (y+t)).hasDerivAt.comp t ((hasDerivAt_id' t).const_add y)).add
      ((dw (y-t)).hasDerivAt.comp t ((hasDerivAt_id' t).const_sub y))).sub_const (2*w y)
    simp only [Function.comp_def,Pi.add_apply,mul_one,mul_neg,← sub_eq_add_neg] at h
    exact h
  have pt (t : ℝ) (ht : 0 ≤ t) : |D t| ≤ 2*W*t := by
    rcases ht.eq_or_lt with e|h
    · subst t; simp [D]
    obtain ⟨u,_,he⟩ := exists_deriv_eq_slope (deriv w) (by linarith : y-t < y+t)
      cd.continuousOn dd.differentiableOn
    unfold D
    rw [← (eq_div_iff (by linarith : y+t-(y-t) ≠ 0)).mp he, abs_mul, abs_of_pos (by linarith : 0 < y+t-(y-t))]
    exact (mul_le_mul_of_nonneg_right (hd u) (by linarith : 0 ≤ y+t-(y-t))).trans_eq (by ring)
  have pos (t : ℝ) (ht : 0 ≤ t) : |R t| ≤ W*t^2 := by
    have e : (∫ x in (0:ℝ)..t, D x) = R t := by
      rw [integral_eq_sub_of_hasDerivAt (fun x _ => dr x) (dc.intervalIntegrable _ _)]
      simp [R];ring
    have aux (x : ℝ) : HasDerivAt (fun v : ℝ => W*v^2) (2*W*x) x := by
      convert ((hasDerivAt_id' x).pow 2).const_mul W using 1
      ring
    have cc : Continuous (fun x : ℝ => 2*W*x) := by fun_prop
    rw [← e]
    refine (intervalIntegral.abs_integral_le_integral_abs ht).trans ?_
    refine (integral_mono_on ht (dc.abs.intervalIntegrable 0 t) (cc.intervalIntegrable 0 t)
      (fun x hx => pt x hx.1)).trans_eq ?_
    rw [integral_eq_sub_of_hasDerivAt (fun x _ => aux x) (cc.intervalIntegrable _ _)]
    simp
  have bound (t : ℝ) : |R t| ≤ W*t^2 := by
    rcases le_total 0 t with h|h
    · exact pos t h
    have e : R (-t) = R t := by unfold R;rw [sub_neg_eq_add,← sub_eq_add_neg,add_comm (w _)]
    simpa only [e,neg_sq] using pos (-t) (neg_nonneg.mpr h)
  let f := fun x => K (N*(y-x))*w x
  let p := fun t => K (N*t)*w (y+t)
  let m := fun t => K (N*t)*w (y-t)
  have pdef : p = f ∘ (fun t => y+t) := by
    funext t
    unfold p f
    simp only [Function.comp_apply,show y-(y+t) = -t by ring,mul_neg,even]
  have mdef : m = f ∘ (fun t => y-t) := by
    funext t
    simp [f,m]
  have pi : Integrable p := by
    rw [pdef]
    exact (measurePreserving_add_left volume y).integrable_comp_of_integrable hi
  have mi : Integrable m := by
    simpa [Function.comp_def,p,m,even,← sub_eq_add_neg] using pi.comp_mul_left' (show (-1:ℝ) ≠ 0 by norm_num)
  have pe : (∫ t, p t) = ∫ x, f x := by
    rw [pdef]
    exact integral_add_left_eq_self f y
  have me : (∫ t, m t) = ∫ x, f x := by
    rw [← pe, ← (Measure.integral_comp_mul_left p (-1)).trans (show |(-1:ℝ)⁻¹| • (∫ t, p t) = ∫ t, p t by simp)]
    simp [p,m,even,← sub_eq_add_neg]
  let g := fun t => K (N*t)*(2*w y)
  have gi : Integrable g := (ik.comp_mul_left' pn.ne').mul_const _
  have ge : (∫ t, g t) = M/N*(2*w y) := by
    unfold g
    rw [MeasureTheory.integral_mul_const,Measure.integral_comp_mul_left,im,
      abs_of_pos (inv_pos.mpr pn),smul_eq_mul]
    ring
  let b := fun t => W/N^2*((N*t)^2*K (N*t))
  have bi : Integrable b := (iq.comp_mul_left' pn.ne').const_mul _
  have be : (∫ t, b t) = W*Q/N^3 := by
    change (∫ t : ℝ, W/N^2*((fun u => u^2*K u) (N*t))) = _
    rw [MeasureTheory.integral_const_mul,Measure.integral_comp_mul_left (fun u => u^2*K u),
      iq',abs_of_pos (inv_pos.mpr pn),smul_eq_mul]
    ring
  have e (t : ℝ) : ‖p t + m t - g t‖ ≤ b t := by
    rw [Real.norm_eq_abs,show p t + m t - g t = K (N*t) * R t by unfold p m g R;ring,
      abs_mul,abs_of_nonneg (kp _)]
    refine (mul_le_mul_of_nonneg_left (bound t) (kp _)).trans_eq ?_
    unfold b
    field_simp
    <;> ring
  have r := (MeasureTheory.norm_integral_le_integral_norm (fun t => p t+m t-g t)).trans
    (MeasureTheory.integral_mono ((pi.add mi).sub gi).norm bi e)
  have pm : Integrable (fun x => p x + m x) volume := pi.add mi
  have E := MeasureTheory.integral_sub pm gi
  rw [E,MeasureTheory.integral_add pi mi,
    pe,me,ge,be,Real.norm_eq_abs] at r
  change |(∫ x, f x) - M/N*w y| ≤ _
  rw [show W*Q/(2*N^3) = (W*Q/N^3)/2 by ring,abs_le]
  constructor <;> linarith only [(abs_le.mp r).1,(abs_le.mp r).2]
