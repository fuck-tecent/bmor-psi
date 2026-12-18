import Conjectures.TriangleLogSaving.Q04.UniformPerron
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Normed.Group.FunctionSeries
namespace CutAvg
open MeasureTheory Set Filter
noncomputable section

theorem L_deriv (c t : ℝ) : HasDerivAt (L c) Complex.I t := by
  have ht := (Complex.ofRealCLM.hasDerivAt (x:=t)).mul_const Complex.I
  unfold L
  simpa only [Complex.ofRealCLM_apply, Complex.ofReal_one,one_mul] using ht.const_add (c:ℂ)

theorem X_deriv {x : ℝ} (hx : 0 < x) (c t : ℝ) :
    HasDerivAt (fun v => (x:ℂ)^L c v) ((x:ℂ)^L c t * ((Real.log x:ℂ)*Complex.I)) t := by
  simp only [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hx.ne'),
    Complex.ofReal_log hx.le]
  exact ((L_deriv c t).const_mul _).cexp

theorem H_norm {x c : ℝ} (hx : 0 < x) (hc : 1/2 ≤ c) {t : ℝ} (ht : 0 ≤ t) :
    ‖H x c t‖ ≤ 3 * x^c / (1+t) := by
  have h₀ : 0 < ‖L c t‖ := norm_pos_iff.mpr (L_nonzero (by linarith) _)
  have h₁ := (le_abs_self (L c t).im).trans (Complex.abs_im_le_norm _)
  rw [L_im] at h₁
  have h₂ : 1+t ≤ 3*‖L c t‖ := by linarith [L_lower c t]
  rw [H,norm_div,norm_cpower hx,div_le_div_iff₀ h₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left h₂ (show 0 ≤ x^c by positivity)]

theorem ibp_aux {p v p' : ℝ → ℂ} {d : ℂ} {a b : ℝ}
    (hp : ∀ t, HasDerivAt p (p' t) t) (hv : ∀ t, HasDerivAt v (v t*d) t)
    (hpc : Continuous p') (hvc : Continuous v) :
    (∫ t in a..b, p t*v t) * d =
    p b*v b - p a*v a - ∫ t in a..b, p' t*v t := by
  have hvg : IntervalIntegrable (fun t : ℝ => v t*d) volume a b :=
    (hvc.mul continuous_const).intervalIntegrable _ _
  have hI := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (u:=p) (v:=v) (u':=p') (v':=fun t => v t*d)
    (fun t (_ : t ∈ uIcc a b) => hp t) (fun t _ => hv t)
    (hpc.intervalIntegrable _ _) hvg
  simp_rw [←mul_assoc] at hI
  rwa [intervalIntegral.integral_mul_const] at hI

theorem p_deriv {c : ℝ} (hc : 0 < c) (t : ℝ) :
    HasDerivAt (fun t => (L c t)⁻¹) (-Complex.I/(L c t)^2) t := by
  exact (L_deriv c t).inv (L_nonzero hc t)

theorem p_cont {c : ℝ} (hc : 0 < c) :
    Continuous (fun t => -Complex.I / (L c t)^2) := by
  have hcL : Continuous (L c) := by unfold L;fun_prop
  exact (continuous_const (y:=-Complex.I)).div (show Continuous (fun t => L c t ^ 2) by fun_prop) (fun t => pow_ne_zero 2 (L_nonzero hc t))

theorem H_ibp {x c : ℝ} (hx₀ : 0 < x) (hc₀ : 0 < c) (a b : ℝ) :
    (∫ t in a..b, H x c t) * ((Real.log x:ℂ)*Complex.I) =
    H x c b - H x c a - ∫ t in a..b, (-Complex.I/(L c t)^2)*(x:ℂ)^L c t := by
  have hI := ibp_aux (a:=a) (b:=b)
    (p:=fun t => (L c t)⁻¹) (v:=fun t => (x:ℂ)^L c t)
    (p':=fun t => -Complex.I / (L c t)^2) (d:=(Real.log x:ℂ)*Complex.I)
    (p_deriv hc₀) (X_deriv hx₀ c) (p_cont hc₀) (power_cont hx₀ c)
  have he (t : ℝ) : (L c t)⁻¹*(x:ℂ)^L c t = H x c t := by
    rw [H,div_eq_mul_inv,mul_comm]
  simp only [he] at hI
  exact hI

theorem H_remainder {x c a b : ℝ} (hx : 2 ≤ x) (hc : 1/2 ≤ c) (ha : 0 ≤ a) (hab : a ≤ b) :
    ‖∫ t in a..b, (-Complex.I/(L c t)^2)*(x:ℂ)^L c t‖ ≤ 9*x^c/(1+a) := by
  have hx₀ : 0 < x := by linarith
  have hc₀ : 0 < c := by linarith
  have hb : 0 ≤ b := ha.trans hab
  let p' (t : ℝ) := -Complex.I / (L c t)^2
  let v (t : ℝ) := (x:ℂ)^L c t
  let g (t : ℝ) := -(9*x^c)/(1+t)
  let g' (t : ℝ) := 9*x^c/(1+t)^2
  have ht (t : ℝ) (h : t ∈ uIcc a b) : 0 ≤ t := by
    rw [uIcc_of_le hab] at h
    exact ha.trans h.1
  have hg (t : ℝ) (h : t ∈ uIcc a b) : HasDerivAt g (g' t) t := by
    have ht' := ht t h
    have hc' := ((hasDerivAt_id' t).const_add (1:ℝ)).inv (by dsimp;positivity)
    convert hc'.const_mul (-(9*x^c)) using 1
    · ext t; simp [g,div_eq_mul_inv]
    · unfold g';ring
  have hgi : IntervalIntegrable g' volume a b :=
    (show ContinuousOn g' (uIcc a b) from continuousOn_const.div
      (((continuous_const (y:=(1:ℝ))).add continuous_id').pow 2).continuousOn (fun t h => by
        have := ht t h
        exact pow_ne_zero 2 (by linarith : (1:ℝ)+t ≠ 0))).intervalIntegrable
  have hbd : ∀ᵐ t ∂(volume : Measure ℝ), t ∈ Ioc a b → ‖p' t*v t‖ ≤ g' t := by
    refine ae_of_all _ ?_
    intro t h
    have hn := ha.trans h.1.le
    have hl := (le_abs_self (L c t).im).trans (Complex.abs_im_le_norm _)
    rw [L_im] at hl
    have ht' : 1+t ≤ 3*‖L c t‖ := by linarith [L_lower c t]
    have hm := pow_le_pow_left₀ (show 0 ≤ 1+t by positivity) ht' 2
    have hL : 0 < ‖L c t‖ := norm_pos_iff.mpr (L_nonzero hc₀ t)
    unfold p' v g'
    rw [norm_mul,norm_div,norm_neg,Complex.norm_I,norm_pow,norm_cpower hx₀,
      div_mul_eq_mul_div,one_mul,div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left hm (show 0 ≤ x^c by positivity)]
  have hk := intervalIntegral.norm_integral_le_of_norm_le hab hbd hgi
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hg hgi] at hk
  unfold g at hk
  rw [neg_div,neg_div] at hk
  change ‖∫ t in a..b, p' t*v t‖ ≤ _
  linarith only [hk,show 0 ≤ (9*x^c)/(1+b) by positivity]

theorem H_tail {x c a b : ℝ} (hx : 2 ≤ x) (hc : 1/2 ≤ c) (ha : 0 ≤ a) (hab : a ≤ b) :
    ‖∫ t in a..b, H x c t‖ ≤ 30 * x^c / (1+a) := by
  have hx₀ : 0 < x := by linarith
  have hc₀ : 0 < c := by linarith
  have hb : 0 ≤ b := ha.trans hab
  let d : ℂ := (Real.log x:ℂ)*Complex.I
  have hd : ‖d‖ = Real.log x := by
    rw [norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (by linarith [logx hx])]
  have hI := H_ibp hx₀ hc₀ a b
  have hk := H_remainder hx hc ha hab
  have hbase := (norm_sub_le _ _).trans
    (add_le_add ((norm_sub_le _ _).trans (add_le_add (H_norm hx₀ hc hb) (H_norm hx₀ hc ha))) hk)
  rw [←hI,norm_mul,hd] at hbase
  have ha' : 3*x^c / (1+b) ≤ 3*x^c / (1+a) :=
    div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
  simp only [div_eq_mul_inv] at ha' hbase ⊢
  linarith only [ha',hbase,mul_le_mul_of_nonneg_left (logx hx)
    (norm_nonneg (∫ t in a..b, H x c t))]

end
end CutAvg

namespace CutAvg
open MeasureTheory Set Filter AnalyticNumberTheory.DirichletSeries
open scoped ComplexConjugate
noncomputable section

def ray (x c T y : ℝ) := ∫ t in (-T-y)..(T-y), H x c t

theorem H_neg {x : ℝ} (hx : 0 < x) (c t : ℝ) :
    H x c (-t) = conj (H x c t) := by
  rw [H,H,map_div₀,Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hx.ne'),
    Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hx.ne'),
    ←Complex.exp_conj,map_mul,←Complex.ofReal_log hx.le]
  simp [L]

theorem int_neg {x : ℝ} (hx : 0 < x) (c : ℝ) {a b : ℝ} (hab : a ≤ b) :
    (∫ t in (-b)..(-a), H x c t) = conj (∫ t in a..b, H x c t) := by
  rw [←intervalIntegral.integral_comp_neg]
  simp_rw [H_neg hx]
  rw [intervalIntegral.integral_of_le hab,intervalIntegral.integral_of_le hab,integral_conj]

theorem ray_neg {x T : ℝ} (hx : 0 < x) (hT : 0 ≤ T) (c y : ℝ) :
    ray x c T (-y) = conj (ray x c T y) := by
  unfold ray
  rw [←int_neg hx c (by linarith : -T-y ≤ T-y)]
  rw [show -T- -y = -(T-y) by ring,show T- -y = -(-T-y) by ring]

theorem twopi : 1 ≤ 2*Real.pi := by linarith [Real.pi_gt_three]

theorem twopi_norm : ‖(2*Real.pi:ℂ)‖ = 2*Real.pi := by
  rw [←show ((2*Real.pi:ℝ):ℂ) = 2*Real.pi by push_cast;rfl,Complex.norm_real,
    Real.norm_eq_abs,abs_of_pos (by positivity)]

theorem H_crude {x c : ℝ} (hx : 0 < x) (hc : 1/2 ≤ c) (t : ℝ) :
    ‖H x c t‖ ≤ 2*x^c := by
  rw [H,norm_div,norm_cpower hx,div_le_iff₀ (norm_pos_iff.mpr (L_nonzero (by linarith) t))]
  have h := mul_le_mul_of_nonneg_left (hc.trans (L_lower c t)) (show 0 ≤ x^c by positivity)
  linarith only [h]

theorem center {x c a : ℝ} (hx : 2 ≤ x) (hc : 1/2 ≤ c) (ha : 0 ≤ a) :
    ‖(∫ t in (-a)..a, H x c t) - (2*Real.pi:ℂ)‖ ≤ 24*x^c/(1+a) := by
  have hx₀ : 0 < x := by linarith
  have hc₀ : 0 < c := by linarith
  have hx₁ : 1 ≤ x^c := Real.one_le_rpow (by linarith) hc₀.le
  by_cases hh : a ≤ 1
  · have h := intervalIntegral.norm_integral_le_of_norm_le_const
      (a:=-a) (b:=a) (fun t _ => H_crude hx₀ hc t)
    rw [abs_of_nonneg (by linarith : 0 ≤ a- -a)] at h
    apply (norm_sub_le _ _).trans
    rw [twopi_norm,le_div_iff₀ (by positivity)]
    have he : ‖∫ t in (-a)..a, H x c t‖ + 2*Real.pi ≤ 12*x^c := by
      nlinarith only [h,hx₁,Real.pi_lt_four,mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ x^c)]
    exact (mul_le_mul_of_nonneg_right he (by positivity)).trans
      (by nlinarith only [mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ x^c)])
  · have ha₀ : 0 < a := by linarith
    have hm := norm_perronKernel_gt_one_sub_one_le (y:=x) (by linarith) hc₀ ha₀
    have hp : (2*Real.pi:ℂ) ≠ 0 := mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
    have heq : (∫ t in (-a)..a, H x c t) - (2*Real.pi:ℂ) =
        (2*Real.pi:ℂ)*(perronKernel x c a - 1) := by
      rw [perronKernel,mul_sub,←mul_assoc,mul_one_div_cancel hp,mul_one,one_mul]
      rfl
    rw [heq,norm_mul,twopi_norm]
    apply (mul_le_mul_of_nonneg_left hm (by positivity)).trans
    have hl := logx hx
    rw [←mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
    have h : 2*(1+a) ≤ 24*a*Real.log x := by nlinarith
    linarith only [mul_le_mul_of_nonneg_left h (show 0 ≤ Real.pi*x^c by positivity)]

end
end CutAvg

namespace CutAvg
open MeasureTheory Set Filter
open scoped ComplexConjugate
noncomputable section

def mainRay (T y : ℝ) : ℂ := if |y| ≤ T then (2*Real.pi:ℂ) else 0

theorem ray_pos {x c T y : ℝ} (hx : 2 ≤ x) (hc : 1/2 ≤ c) (hT : 0 ≤ T) (hy : 0 ≤ y) :
    ‖ray x c T y - mainRay T y‖ ≤ 54*x^c/(1+abs (T - abs y)) := by
  have hx₀ : 0 < x := by linarith
  have hc₀ : 0 < c := by linarith
  rw [mainRay,abs_of_nonneg hy,ray]
  by_cases h : y ≤ T
  · let a := T-y
    let b := T+y
    have ha : 0 ≤ a := sub_nonneg.mpr h
    have hab : a ≤ b := by dsimp [a,b];linarith
    have ht : -T-y = -b := by unfold b;ring
    rw [ite_eq_left h,abs_of_nonneg ha,ht]
    have hi := H_cont hx₀ hc₀
    have he := intervalIntegral.integral_add_adjacent_intervals (μ:=volume)
      (hi.intervalIntegrable (-b) (-a)) (hi.intervalIntegrable (-a) a)
    rw [←he,add_sub_assoc,int_neg hx₀ c hab]
    apply (norm_add_le _ _).trans
    rw [RCLike.norm_conj]
    apply (add_le_add (H_tail hx hc ha hab) (center hx hc ha)).trans
    change _ ≤ 54*x^c/(1+a)
    rw [←add_div]
    exact le_of_eq (by ring)
  · have hy' : T ≤ y := le_of_not_ge h
    have ha : 0 ≤ y-T := sub_nonneg.mpr hy'
    have hab : y-T ≤ T+y := by linarith
    rw [ite_eq_right h,sub_zero,show -T-y = -(T+y) by ring,
      show T-y = -(y-T) by ring,abs_neg,abs_of_nonneg ha,int_neg hx₀ c hab,RCLike.norm_conj]
    apply (H_tail hx hc ha hab).trans
    gcongr
    norm_num

theorem ray_bound {x c T : ℝ} (hx : 2 ≤ x) (hc : 1/2 ≤ c) (hT : 0 ≤ T) (y : ℝ) :
    ‖ray x c T y - mainRay T y‖ ≤ 54*x^c/(1+abs (T - abs y)) := by
  rcases le_total 0 y with hy|hy
  · exact ray_pos hx hc hT hy
  have ht := ray_pos hx hc hT (neg_nonneg.mpr hy)
  have hm : mainRay T (-y) = conj (mainRay T y) := by
    unfold mainRay
    rw [abs_neg]
    split <;> simp [map_ofNat]
  rwa [ray_neg (by linarith) hT,hm,←map_sub,RCLike.norm_conj,abs_neg] at ht

theorem J_eq {x : ℝ} (hx : 0 < x) (c T : ℝ) (w : ℂ) :
    J x c T w = ((x:ℂ)^w / (2*Real.pi:ℂ)) * ray x (c-w.re) T w.im := by
  have h (t : ℝ) : L (c-w.re) (t-w.im) = L c t-w := by
    apply Complex.ext <;> simp
  have he (t : ℝ) : (x:ℂ)^(L c t)/(L c t - w) =
      (x:ℂ)^w * H x (c-w.re) (t-w.im) := by
    rw [H,h,←mul_div_assoc,←Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr hx.ne'), add_sub_cancel]
  unfold J ray
  simp_rw [he]
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_comp_sub_right]
  ring

theorem J_bound {x c T : ℝ} (hx : 2 ≤ x) (hT : 0 ≤ T) (w : ℂ) (hw : 1/2 ≤ c-w.re) :
    ‖J x c T w - (if |w.im| ≤ T then (x:ℂ)^w else 0)‖ ≤ 54*x^c/(1+abs (T - abs w.im)) := by
  have hx₀ : 0 < x := by linarith
  have hp : (2*Real.pi:ℂ) ≠ 0 := mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  have he : (if |w.im| ≤ T then (x:ℂ)^w else 0) =
      ((x:ℂ)^w/(2*Real.pi:ℂ)) * mainRay T w.im := by
    unfold mainRay
    split
    · rw [div_mul_cancel₀ _ hp]
    · rw [mul_zero]
  rw [J_eq hx₀,he,←mul_sub,norm_mul,norm_div,twopi_norm,
    Complex.norm_cpow_eq_rpow_re_of_pos hx₀]
  apply (mul_le_mul (div_le_self (by positivity) twopi) (ray_bound hx hw hT w.im)
    (norm_nonneg _) (by positivity)).trans
  rw [←mul_div_assoc,mul_left_comm,←Real.rpow_add hx₀,add_sub_cancel]

end
end CutAvg

namespace CutAvg
open MeasureTheory Filter Set
open AnalyticNumberTheory.AnalyticTools.EntireFunctions
open AnalyticNumberTheory.RiemannZeta
noncomputable section

def Q (x c : ℝ) (w : ℂ) (t : ℝ) := (x:ℂ)^L c t / (L c t - w) / w

def allQ (x c : ℝ) (w : ℕ → ℂ) (t : ℝ) := ∑' n, Q x c (w n) t

theorem Q_eq {c : ℝ} (hc : 0 < c) (x : ℝ) (w : ℂ) (t : ℝ) :
    Q x c w t = H x c t * centeredPole w (L c t) := by
  unfold Q H centeredPole
  rw [←mul_div_assoc,div_mul_cancel₀ _ (L_nonzero hc t),div_div, mul_comm w]

theorem Q_cont {x c : ℝ} (hx : 0 < x) {w : ℂ} (hw : w.re < c) :
    Continuous (Q x c w) := by
  have hL : Continuous (L c) := by unfold L;fun_prop
  have h' (t : ℝ) : L c t - w ≠ 0 :=
    sub_ne_zero.mpr (fun h => hw.ne (by rw [←h,L_re]))
  exact ((power_cont hx c).div (hL.sub continuous_const) h').div_const w

theorem Q_integral (x c T : ℝ) (w : ℂ) :
    (1/(2*Real.pi:ℂ))*(∫ t in (-T)..T, Q x c w t) = K x c T w := by
  unfold Q K J
  rw [intervalIntegral.integral_div,mul_div_assoc]

theorem Q_bound {x c T : ℝ} (hx : 0 < x) (hc : 1 < c) (hT : 0 ≤ T)
    {w : ℂ} (hw₀ : w ≠ 0) (hw : w.re ≤ 1/2) {t : ℝ} (ht : t ∈ uIcc (-T) T) :
    ‖Q x c w t‖ ≤ (x^c*(1+2*(c+T)))*(‖w‖^2)⁻¹ := by
  rw [uIcc_of_le (by linarith : -T ≤ T)] at ht
  have h₀ : 0 < ‖w‖ := norm_pos_iff.mpr hw₀
  have h₁ := Complex.norm_le_abs_re_add_abs_im (L c t)
  rw [L_re,L_im,abs_of_pos (by linarith : 0 < c)] at h₁
  have h₂ := (le_abs_self (L c t-w).re).trans (Complex.abs_re_le_norm _)
  rw [Complex.sub_re,L_re] at h₂
  have hp : 0 < ‖L c t-w‖ := by linarith
  have he : ‖w‖ ≤ (1+2*(c+T))*‖L c t-w‖ := by
    have hs : ‖L c t‖ ≤ c+T := by linarith only [h₁,abs_le.mpr ht]
    calc
      ‖w‖ = ‖L c t - (L c t-w)‖ := by rw [sub_sub_cancel]
      _ ≤ ‖L c t‖ + ‖L c t-w‖ := norm_sub_le _ _
      _ ≤ _ := by
        have h : 1/2 ≤ ‖L c t-w‖ := by linarith
        nlinarith only [hs,mul_le_mul_of_nonneg_left h (by linarith : 0 ≤ c+T)]
  rw [Q,norm_div,norm_div,norm_cpower hx,←div_eq_mul_inv]
  field_simp
  simpa only [mul_comm (1+2*(c+T))] using he

theorem series_integral {x c T : ℝ} (hx : 0 < x) (hc : 1 < c) (hT : 0 ≤ T)
    (w : ℕ → ℂ) (hw₀ : ∀ n, w n ≠ 0) (hw : ∀ n, (w n).re ≤ 1/2)
    (hs : Summable (fun n => (‖w n‖^2)⁻¹)) :
    IntervalIntegrable (allQ x c w) volume (-T) T ∧
    HasSum (fun n => K x c T (w n))
      ((1/(2*Real.pi:ℂ)) * ∫ t in (-T)..T, allQ x c w t) := by
  let F (n : ℕ) := Q x c (w n)
  let B (n : ℕ) := (x^c*(1+2*(c+T)))*(‖w n‖^2)⁻¹
  have hB : Summable B := hs.mul_left _
  have hF (n : ℕ) : Continuous (F n) := Q_cont hx ((hw n).trans_lt (by linarith))
  have hb (n : ℕ) (t : ℝ) (ht : t ∈ uIcc (-T) T) : ‖F n t‖ ≤ B n :=
    Q_bound hx hc hT (hw₀ n) (hw n) ht
  have hS (t : ℝ) (ht : t ∈ uIcc (-T) T) : Summable fun n => F n t :=
    (hB.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => hb n t ht)).of_norm
  refine ⟨(continuousOn_tsum (fun n => (hF n).continuousOn) hB hb).intervalIntegrable,?_⟩
  have hI : HasSum (fun n => ∫ t in (-T)..T, F n t) (∫ t in (-T)..T, allQ x c w t) :=
    intervalIntegral.hasSum_integral_of_dominated_convergence (F:=F) (fun n _ => B n)
      (fun n => (hF n).aestronglyMeasurable)
      (fun n => ae_of_all _ (fun t ht => hb n t (uIoc_subset_uIcc ht)))
      (ae_of_all _ (fun _ _ => hB)) intervalIntegrable_const
      (ae_of_all _ (fun t ht => (hS t (uIoc_subset_uIcc ht)).hasSum))
  have h := hI.mul_left (1/(2*Real.pi:ℂ))
  simp only [F,Q_integral] at h
  exact h

end
end CutAvg

namespace CutAvg
open MeasureTheory Filter Set
open AnalyticNumberTheory.AnalyticTools.EntireFunctions
open AnalyticNumberTheory.RiemannZeta AnalyticNumberTheory.DirichletSeries
open scoped ArithmeticFunction.vonMangoldt
noncomputable section

def arch : ℝ := Real.log (2*Real.pi)

theorem trivial_re (n : ℕ) : (trivialZetaZero n).re = -2*((n:ℝ)+1) := by
  simp [trivialZetaZero,Complex.mul_re]

theorem trivial_im (n : ℕ) : (trivialZetaZero n).im = 0 := by
  simp [trivialZetaZero,Complex.mul_im]

theorem trivial_norm (n : ℕ) : ‖trivialZetaZero n‖ = 2*((n:ℝ)+1) := by
  rw [trivialZetaZero,norm_mul,←Nat.cast_add_one,Complex.norm_natCast]
  norm_num

theorem integrand (Z : ZetaZeroEnumeration) {c : ℝ} (hc : 1 < c) (x t : ℝ) :
    LSeries (fun n => (Λ n:ℂ)) (L c t) * (x:ℂ)^L c t / L c t =
      H x c t * (-(arch:ℂ)) + Q x c 1 t -
      allQ x c Z.zero t - allQ x c trivialZetaZero t := by
  have hr : 1 < (L c t).re := by rwa [L_re]
  have h1 : L c t ≠ 1 := by intro h;rw [h,Complex.one_re] at hr;exact lt_irrefl _ hr
  have hζ : riemannZeta (L c t) ≠ 0 :=
    AnalyticNumberTheory.RiemannZeta.riemannZeta_ne_zero_of_one_lt_re hr
  have hL : LSeries (fun n => (Λ n:ℂ)) (L c t) = -deriv riemannZeta (L c t) / riemannZeta (L c t) :=
    ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div hr
  have hp : (arch:ℂ) = Complex.log (2*(Real.pi:ℂ)) := by
    rw [arch,Complex.ofReal_log (by positivity)]
    push_cast
    rfl
  rw [hL,Z.neg_logDeriv_eq_centered h1 hζ,hp,mul_div_assoc]
  unfold allQ
  simp_rw [Q_eq (zero_lt_one.trans hc),tsum_mul_left]
  unfold H
  ring

theorem vertical_eq (rh : RiemannHypothesis) (Z : ZetaZeroEnumeration)
    {N x : ℕ} (hN : 4 ≤ N) (hx : 2 ≤ x) :
    let c := abscissa N
    let T := (N:ℝ)
    Summable (fun n => K x c T (Z.zero n)) ∧
    Summable (fun n => K x c T (trivialZetaZero n)) ∧
    vertical N x = perronKernel x c T * (-(arch:ℂ)) + K x c T 1 -
      (∑' n, K x c T (Z.zero n)) - ∑' n, K x c T (trivialZetaZero n) := by
  intro c T
  have hc : 1 < c := abs_pos hN
  have hT : 0 ≤ T := by unfold T;positivity
  have hx' : (0:ℝ) < x := by positivity
  obtain ⟨hz,hzi⟩ := series_integral hx' hc hT Z.zero Z.zero_ne_zero
    (fun n => (strip_re rh (Z.mem_strip n)).le) Z.summable_inv_sq
  obtain ⟨ht,hti⟩ := series_integral hx' hc hT trivialZetaZero trivialZetaZero_ne_zero
    (fun n => by rw [trivial_re];linarith [Nat.cast_nonneg (α:=ℝ) n])
    summable_trivialZetaZero_inv_sq
  refine ⟨hzi.summable,hti.summable,?_⟩
  have hA : IntervalIntegrable (fun t => H x c t * (-(arch:ℂ))) volume (-T) T :=
    ((H_cont hx' (zero_lt_one.trans hc)).mul continuous_const).intervalIntegrable _ _
  have hB : IntervalIntegrable (Q x c 1) volume (-T) T :=
    (Q_cont hx' (by rwa [Complex.one_re])).intervalIntegrable _ _
  change (1/(2*Real.pi:ℂ)) * (∫ t in (-T)..T,
      LSeries (fun n => (Λ n:ℂ)) (L c t) * ((x:ℝ):ℂ)^L c t / L c t) = _
  simp_rw [integrand Z hc]
  rw [intervalIntegral.integral_sub ((hA.add hB).sub hz) ht,
    intervalIntegral.integral_sub (hA.add hB) hz,intervalIntegral.integral_add hA hB,
    intervalIntegral.integral_mul_const,mul_sub,mul_sub,mul_add,←mul_assoc,Q_integral,
    hzi.tsum_eq,hti.tsum_eq]
  rfl

end
end CutAvg

namespace CutAvg
open AnalyticNumberTheory.RiemannZeta AnalyticNumberTheory.DirichletSeries
noncomputable section

theorem K_real {x c T : ℝ} (hx : 0 < x) (w : ℂ) (hw : w.im = 0) :
    K x c T w = (x:ℂ)^w * perronKernel x (c-w.re) T / w := by
  rw [K,J_eq hx,hw,ray,sub_zero,sub_zero,perronKernel]
  unfold H L
  ring

theorem real_pole {x c T : ℝ} (hx : 2 ≤ x) (hT : 0 < T)
    (w : ℂ) (hw : w.im = 0) (hc : w.re < c) :
    ‖K x c T w - (x:ℂ)^w / w‖ ≤ x^c / T / ‖w‖ := by
  have hx₀ : 0 < x := by linarith
  rw [K_real hx₀ w hw,←sub_div,←mul_sub_one,norm_div,norm_mul,
    Complex.norm_cpow_eq_rpow_re_of_pos hx₀]
  apply div_le_div_of_nonneg_right _ (norm_nonneg _)
  have hh := norm_perronKernel_gt_one_sub_one_le (y:=x) (by linarith)
    (sub_pos.mpr hc) hT
  apply (mul_le_mul_of_nonneg_left hh (by positivity)).trans
  rw [←mul_div_assoc,←Real.rpow_add hx₀,add_sub_cancel]
  apply div_le_div_of_nonneg_left (by positivity) hT
  have h : 1 ≤ Real.pi*Real.log x := by nlinarith [Real.pi_gt_three,logx hx]
  linarith only [mul_le_mul_of_nonneg_left h hT.le]

theorem one_pole {N x : ℕ} (hN : 4 ≤ N) (hx : 2 ≤ x) (hxN : x ≤ N) :
    ‖K x (abscissa N) ((N:ℝ)) 1 - (x:ℂ)‖ ≤ 3 := by
  have hx' : (2:ℝ) ≤ x := by exact_mod_cast hx
  have h := real_pole hx' (show 0 < (N:ℝ) by positivity) 1
    Complex.one_im (by rw [Complex.one_re];exact abs_pos hN)
  simp only [Complex.cpow_one,Complex.ofReal_natCast,norm_one,div_one] at h
  apply h.trans
  calc
    _ ≤ 3*N/(N:ℝ) := div_le_div_of_nonneg_right (power_le hN hx hxN) (by positivity)
    _ = _ := by field_simp

theorem origin_pole {N x : ℕ} (hN : 4 ≤ N) (hx : 2 ≤ x) (hxN : x ≤ N) :
    ‖perronKernel x (abscissa N) ((N:ℝ)) - 1‖ ≤ 3 := by
  have hx' : (2:ℝ) ≤ x := by exact_mod_cast hx
  have h := norm_perronKernel_gt_one_sub_one_le (y:=(x:ℝ)) (by linarith)
    (zero_lt_one.trans (abs_pos hN)) (show 0 < (N:ℝ) by positivity)
  have hπ : 1 ≤ Real.pi*Real.log x := by nlinarith [Real.pi_gt_three,logx hx']
  apply h.trans
  have hd : (N:ℝ) ≤ Real.pi*N*Real.log x := by
    linarith only [mul_le_mul_of_nonneg_right hπ (Nat.cast_nonneg (α:=ℝ) N)]
  refine (div_le_div₀ (by positivity) (power_le hN hx hxN) (by positivity) hd).trans ?_
  exact le_of_eq (by field_simp)

theorem trivial_short {N x : ℕ} (hN : 4 ≤ N) (hx : 2 ≤ x) (hxN : x ≤ N)
    (n : ℕ) :
    ‖K x (abscissa N) ((N:ℝ)) (trivialZetaZero n)‖ ≤ 5*((n:ℝ)+1)⁻¹ := by
  have hr : (trivialZetaZero n).re < abscissa N := by
    rw [trivial_re]
    linarith [abs_pos hN,Nat.cast_nonneg (α:=ℝ) n]
  have ht := real_pole (by exact_mod_cast hx : (2:ℝ) ≤ x)
    (show 0 < (N:ℝ) by positivity) _ (trivial_im n) hr
  have hb : (x:ℝ)^abscissa N / (N:ℝ) ≤ 3 :=
    (div_le_div_of_nonneg_right (power_le hN hx hxN) (Nat.cast_nonneg (α:=ℝ) N)).trans (le_of_eq (by field_simp))
  apply (norm_le_norm_sub_add _ _).trans
  apply (add_le_add ht (le_refl _)).trans
  rw [norm_div,←add_div,trivial_norm,←div_eq_mul_inv]
  refine div_le_div₀ (by positivity) ?_ (by positivity) (by linarith [Nat.cast_nonneg (α:=ℝ) n])
  have hm : ‖((x:ℝ):ℂ)^(trivialZetaZero n)‖ ≤ 1 := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos (by positivity),trivial_re]
    exact Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast (show 1 ≤ x by omega))
      (by nlinarith [Nat.cast_nonneg (α:=ℝ) n])
  exact (add_le_add hb hm).trans (by norm_num)

end
end CutAvg

namespace CutAvg
open Finset Filter
open AnalyticNumberTheory.RiemannZeta
noncomputable section

theorem trivial_large {N x : ℕ} (hN : 4 ≤ N) (hx : 2 ≤ x) (hxN : x ≤ N)
    (n : ℕ) :
    ‖K x (abscissa N) ((N:ℝ)) (trivialZetaZero n)‖ ≤ 6*(N:ℝ)^2/((n:ℝ)+1)^2 := by
  let c := abscissa N
  let T := (N:ℝ)
  let w := trivialZetaZero n
  have hn : (0:ℝ) < n+1 := by positivity
  have hq (t : ℝ) : ‖Q x c w t‖ ≤ 3*N/((n:ℝ)+1)^2 := by
    have h₁ : (n:ℝ)+1 ≤ ‖L c t-w‖ := by
      apply le_trans _ ((le_abs_self _).trans (Complex.abs_re_le_norm _))
      rw [Complex.sub_re,L_re]
      dsimp only [w,c]
      rw [trivial_re]
      linarith [abs_pos hN]
    have h₂ : (n:ℝ)+1 ≤ ‖w‖ := by unfold w;rw [trivial_norm];linarith
    rw [Q,norm_div,norm_div,norm_cpower (by positivity),div_div]
    apply div_le_div₀ (by positivity) (power_le hN hx hxN) (by positivity)
    rw [pow_two]
    exact mul_le_mul h₁ h₂ hn.le (norm_nonneg _)
  change ‖K x c T w‖ ≤ _
  rw [←Q_integral,norm_mul,norm_div,norm_one,twopi_norm]
  apply (mul_le_of_le_one_left (norm_nonneg _) (one_div_le_one_div_of_le zero_lt_one twopi
    |>.trans (by norm_num))).trans
  apply (intervalIntegral.norm_integral_le_of_norm_le_const (fun t _ => hq t)).trans
  rw [abs_of_nonneg (show 0 ≤ T - -T by unfold T; linarith [Nat.cast_nonneg (α:=ℝ) N])]
  unfold T
  exact le_of_eq (by ring)

theorem first_sum {N x : ℕ} (hN : 4 ≤ N) (hx : 2 ≤ x) (hxN : x ≤ N) :
    (∑ n ∈ range (N^4), ‖K x (abscissa N) ((N:ℝ)) (trivialZetaZero n)‖) ≤
      25 * budget N := by
  apply (sum_le_sum (fun n _ => trivial_short hN hx hxN n)).trans
  have h₀ := logN hN
  have hsum : (∑ n ∈ range (N^4), ((n:ℝ)+1)⁻¹) ≤ 1+4*Real.log N := by
    have h := harmonic_le_one_add_log (N^4)
    simpa only [harmonic,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast,Rat.cast_add,Rat.cast_one,Nat.cast_add,Nat.cast_one,
      Nat.cast_pow,Real.log_pow,Nat.cast_ofNat] using h
  rw [←mul_sum]
  apply (mul_le_mul_of_nonneg_left hsum (by positivity)).trans
  unfold budget
  nlinarith

theorem last_sum {N x : ℕ} (hN : 4 ≤ N) (hx : 2 ≤ x) (hxN : x ≤ N) (M : ℕ) :
    (∑ n ∈ range M, ‖K x (abscissa N) ((N:ℝ)) (trivialZetaZero (N^4+n))‖) ≤
      6 * budget N := by
  let f (n : ℕ) := 6*(N:ℝ)^2/((N:ℝ)^4+n)
  have hb (n : ℕ) : ‖K x (abscissa N) ((N:ℝ)) (trivialZetaZero (N^4+n))‖ ≤ f n - f (n+1) := by
    apply (trivial_large hN hx hxN _).trans
    unfold f
    push_cast
    rw [←add_assoc]
    field_simp
    nlinarith
  apply (sum_le_sum (fun n _ => hb n)).trans
  rw [sum_range_sub']
  apply (sub_le_self _ (show 0 ≤ f M by unfold f;positivity)).trans
  have h₀ := logN hN
  unfold f budget
  rw [Nat.cast_zero,add_zero]
  have h1 : 1 ≤ (N:ℝ)^2 := one_le_pow₀ (by exact_mod_cast (show 1 ≤ N by omega))
  field_simp
  nlinarith [one_le_pow₀ (n:=2) h₀]

theorem trivial_sum {N x : ℕ} (hN : 4 ≤ N) (hx : 2 ≤ x) (hxN : x ≤ N)
    (hs : Summable (fun n => K x (abscissa N) ((N:ℝ)) (trivialZetaZero n))) :
    ‖∑' n, K x (abscissa N) ((N:ℝ)) (trivialZetaZero n)‖ ≤ 31*budget N := by
  apply (norm_tsum_le_tsum_norm hs.norm).trans
  have ht := hs.norm.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat (N^4))
  apply le_of_tendsto ht
  filter_upwards with M
  simp only [Function.comp_apply,add_comm M (N^4),sum_range_add]
  exact (add_le_add (first_sum hN hx hxN) (last_sum hN hx hxN M)).trans_eq (by ring)

end
end CutAvg

namespace CutAvg
open MeasureTheory Set Filter
open AnalyticNumberTheory.AnalyticTools.Summation AnalyticNumberTheory.RiemannZeta
noncomputable section

theorem center_nonzero : riemannZeta (1/2) ≠ 0 := by
  let s : ℂ := 1/2
  have hs : s.re = 1/2 := by norm_num [s]
  have h := riemannZeta_eq_eulerMaclaurin_of_re_pos (s:=s) (by rw [hs];norm_num)
    (by norm_num [s])
  let f (u : ℝ) := (sawtooth u:ℂ) * (u:ℂ)^(-s-1)
  have h₁ : ∀ᵐ u ∂(volume.restrict (Ioi (1:ℝ))), ‖f u‖ ≤ u^(-(3/2):ℝ) := by
    refine (ae_restrict_mem measurableSet_Ioi).mono ?_
    intro u hu
    have hu₀ := zero_lt_one.trans (show 1 < u from hu)
    unfold f
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,
      Complex.norm_cpow_eq_rpow_re_of_pos hu₀,show (-s-1).re = -(3/2) by
        rw [Complex.sub_re,Complex.neg_re,Complex.one_re,hs];ring]
    exact mul_le_of_le_one_left (by positivity) ((sawtooth_abs_le u).trans (by norm_num))
  have h₂ : ‖∫ u in Ioi (1:ℝ), f u‖ ≤ 2 := by
    refine (norm_integral_le_of_norm_le
      (integrableOn_Ioi_rpow_of_lt (by norm_num : -(3/2:ℝ) < -1) zero_lt_one) h₁).trans ?_
    rw [integral_Ioi_rpow_of_lt (by norm_num : -(3/2:ℝ) < -1) zero_lt_one]
    norm_num
  change riemannZeta s = 1/(s-1) + 1/2 - s * ∫ u in Ioi (1:ℝ), f u at h
  intro he
  rw [show riemannZeta s = 0 from he,show 1/(s-1) + 1/2 = -(3/2) by unfold s;norm_num] at h
  have hh : (∫ u in Ioi (1:ℝ), f u) = -3 := by
    unfold s at h
    linear_combination 2 * h
  rw [hh] at h₂
  norm_num at h₂

end
end CutAvg


namespace CutAvg
open Filter MeasureTheory Set
open AnalyticNumberTheory.RiemannZeta
open AnalyticNumberTheory.AnalyticTools.EntireFunctions
noncomputable section

theorem point_re (y : ℝ) : (point y).re = 1/2 := by norm_num [point,Complex.mul_re]
theorem point_im (y : ℝ) : (point y).im = y := by norm_num [point,Complex.mul_im]

theorem point_eta {w : ℂ} (hw : w.re = 1/2) : point w.im = w := by
  apply Complex.ext <;> simp [point_re,point_im,hw]

theorem ord_pos_iff (y : ℝ) : 0 < ord y ↔ point y ∈ CriticalStripZeros := by
  rw [mem_criticalStripZeros,point_re]
  simp only [show 0 < (1/2:ℝ) by norm_num,show (1/2:ℝ) < 1 by norm_num,and_true]
  constructor
  · exact fun h => apply_eq_zero_of_analyticOrderNatAt_ne_zero h.ne'
  intro h
  have hx : xi ≠ 0 := by
    intro he
    have hv := congrFun he 0
    rw [xi_zero] at hv
    norm_num at hv
  have htop := analyticOrderAt_ne_top_of_differentiable_ne_zero differentiable_xi hx (point y)
  have ha : AnalyticAt ℂ xi (point y) := analyticOnNhd_xi _ trivial
  have h0 : xi (point y) = 0 := by
    have hh : point y ∈ CriticalStripZeros := ⟨h,by rw [point_re]; norm_num,
      by rw [point_re]; norm_num⟩
    rw [criticalStripZeros_eq_xi_zeros] at hh
    exact hh
  have hn := ha.analyticOrderAt_ne_zero.mpr h0
  rw [←Nat.cast_analyticOrderNatAt htop] at hn
  have hN : 0 < analyticOrderNatAt xi (point y) := by
    exact Nat.pos_of_ne_zero (fun he => hn (by simp [he]))
  unfold ord
  rw [analyticOrderNatAt_riemannZeta_eq_xi (by rw [point_re]; norm_num)
    (by rw [point_re]; norm_num)]
  exact hN

theorem finite_complex_window (H : ℝ) :
    {ρ : CriticalStripZeros | |(ρ:ℂ).im| ≤ H}.Finite := by
  have hs : {ρ : ℂ | ρ ∈ CriticalStripZeros ∧ |ρ.im| ≤ H}.Finite :=
    (criticalStripZeros_strip_finite (-H) H).subset (fun ρ h =>
      ⟨h.1,(abs_le.mp h.2).1,(abs_le.mp h.2).2⟩)
  exact (hs.preimage Subtype.val_injective.injOn).subset (fun ρ h => ⟨ρ.property,h⟩)

def complexWindow (H : ℝ) : Finset CriticalStripZeros := (finite_complex_window H).toFinset

def posPart (H : ℝ) : Finset CriticalStripZeros :=
  (complexWindow H).filter (fun ρ => 0 < (ρ:ℂ).im)

def negPart (H : ℝ) : Finset CriticalStripZeros :=
  (complexWindow H).filter (fun ρ => (ρ:ℂ).im < 0)

def centerPart (H : ℝ) : Finset CriticalStripZeros :=
  (complexWindow H).filter (fun ρ => (ρ:ℂ).im = 0)

noncomputable def imEmbedding (hRH : RiemannHypothesis) : CriticalStripZeros ↪ ℝ :=
  ⟨fun ρ => (ρ:ℂ).im,fun a b h => by
    apply Subtype.ext
    exact Complex.ext ((strip_re hRH a.property).trans (strip_re hRH b.property).symm) h⟩

def positiveOrdinates (hRH : RiemannHypothesis) (H : ℝ) : Finset ℝ :=
  (posPart H).map (imEmbedding hRH)

theorem positiveOrdinates_spec (hRH : RiemannHypothesis) (H y : ℝ) :
    y ∈ positiveOrdinates hRH H ↔ y ∈ Ioc 0 H ∧ 0 < ord y := by
  unfold positiveOrdinates
  rw [Finset.mem_map]
  constructor
  · rintro ⟨ρ,hρ,rfl⟩
    have hp := (Finset.mem_filter.mp hρ).2
    have hw : |(ρ:ℂ).im| ≤ H := (finite_complex_window H).mem_toFinset.mp (Finset.mem_filter.mp hρ).1
    change ((ρ:ℂ).im ∈ Ioc 0 H) ∧ 0 < ord (ρ:ℂ).im
    refine ⟨⟨hp,(le_abs_self _).trans hw⟩,(ord_pos_iff _).mpr ?_⟩
    rw [point_eta (strip_re hRH ρ.property)]
    exact ρ.property
  · rintro ⟨hy,ho⟩
    have hρ := (ord_pos_iff y).mp ho
    let ρ : CriticalStripZeros := ⟨point y,hρ⟩
    have hi : (ρ:ℂ).im = y := point_im y
    refine ⟨ρ,Finset.mem_filter.mpr ⟨(finite_complex_window H).mem_toFinset.mpr ?_,?_⟩,hi⟩
    · change |(ρ:ℂ).im| ≤ H
      rw [hi,abs_of_pos hy.1]
      exact hy.2
    · exact hi.symm ▸ hy.1

def conjugateRoot (ρ : CriticalStripZeros) : CriticalStripZeros :=
  ⟨star (ρ:ℂ),star_mem_criticalStripZeros ρ.property⟩

theorem conjugateRoot_involutive : Function.Involutive conjugateRoot := by
  intro ρ
  apply Subtype.ext
  exact star_star (ρ:ℂ)

theorem conjugateRoot_im (ρ : CriticalStripZeros) :
    (conjugateRoot ρ:ℂ).im = -(ρ:ℂ).im := Complex.conj_im _

theorem conjugateRoot_mem_neg {H : ℝ} {ρ : CriticalStripZeros} :
    conjugateRoot ρ ∈ negPart H ↔ ρ ∈ posPart H := by
  unfold posPart negPart complexWindow
  rw [Finset.mem_filter,Finset.mem_filter,(finite_complex_window H).mem_toFinset,
    (finite_complex_window H).mem_toFinset]
  change (|(conjugateRoot ρ:ℂ).im| ≤ H ∧ (conjugateRoot ρ:ℂ).im < 0) ↔
    (|(ρ:ℂ).im| ≤ H ∧ 0 < (ρ:ℂ).im)
  rw [conjugateRoot_im,abs_neg,neg_lt_zero]

def mult (ρ : CriticalStripZeros) : ℕ := analyticOrderNatAt riemannZeta (ρ:ℂ)

theorem conjugateRoot_mult (ρ : CriticalStripZeros) : mult (conjugateRoot ρ) = mult ρ :=
  analyticOrderNatAt_riemannZeta_star ρ.property.2.1 ρ.property.2.2

theorem complexWindow_split (H : ℝ) (F : CriticalStripZeros → ℝ) :
    ∑ ρ ∈ complexWindow H, F ρ =
      (∑ ρ ∈ posPart H, F ρ)+(∑ ρ ∈ negPart H, F ρ)+(∑ ρ ∈ centerPart H, F ρ) := by
  classical
  have hP := Finset.sum_filter_add_sum_filter_not (complexWindow H) (fun ρ : CriticalStripZeros =>
    0 < (ρ:ℂ).im) F
  have hN := Finset.sum_filter_add_sum_filter_not
    ((complexWindow H).filter (fun ρ : CriticalStripZeros => ¬ 0 < (ρ:ℂ).im))
    (fun ρ => (ρ:ℂ).im < 0) F
  have eN : ((complexWindow H).filter (fun ρ : CriticalStripZeros => ¬ 0 < (ρ:ℂ).im)).filter
      (fun ρ : CriticalStripZeros => (ρ:ℂ).im < 0) = negPart H := by
    ext ρ
    simp only [negPart,Finset.mem_filter]
    constructor
    · rintro ⟨⟨h,_⟩,hn⟩; exact ⟨h,hn⟩
    · rintro ⟨h,hn⟩; exact ⟨⟨h,by linarith⟩,hn⟩
  have eC : ((complexWindow H).filter (fun ρ : CriticalStripZeros => ¬ 0 < (ρ:ℂ).im)).filter
      (fun ρ : CriticalStripZeros => ¬ (ρ:ℂ).im < 0) = centerPart H := by
    ext ρ
    simp only [centerPart,Finset.mem_filter]
    constructor
    · rintro ⟨⟨h,h1⟩,h2⟩; exact ⟨h,by linarith⟩
    · rintro ⟨h,h1⟩; exact ⟨⟨h,by rw [h1]; norm_num⟩,by rw [h1]; norm_num⟩
  rw [eN,eC] at hN
  change (∑ i ∈ posPart H, F i) + _ = _ at hP
  linarith only [hP,hN]

theorem finite_num_window (Z : ZetaZeroEnumeration) (H : ℝ) :
    {n | |(Z.zero n).im| ≤ H}.Finite := by
  apply (Z.finite_norm_le (H+1)).subset
  intro n hn
  have hr := (mem_criticalStripZeros.mp (Z.mem_strip n)).2
  have hh := Complex.norm_le_abs_re_add_abs_im (Z.zero n)
  rw [abs_of_pos hr.1] at hh
  change |(Z.zero n).im| ≤ H at hn
  exact hh.trans (by linarith [hr.2])


theorem center_empty (rh : RiemannHypothesis) (H : ℝ) : centerPart H = ∅ := by
  apply Finset.eq_empty_of_forall_notMem
  intro r hr
  have hi : (r:ℂ).im = 0 := (Finset.mem_filter.mp hr).2
  have he := point_eta (strip_re rh r.property)
  rw [hi,show point 0 = 1/2 by simp [point]] at he
  apply center_nonzero
  rw [he]
  exact r.property.1

theorem cut_summable (Z : ZetaZeroEnumeration) (x H : ℝ) :
    Summable (fun n => cut x H (Z.zero n)) := by
  classical
  let B := (finite_num_window Z H).toFinset
  exact (hasSum_sum_of_ne_finset_zero (s:=B) (f:=fun n => cut x H (Z.zero n))
    (fun n hn => ite_eq_right (fun hm =>
      hn ((finite_num_window Z H).mem_toFinset.mpr hm)))).summable

theorem cut_total (Z : ZetaZeroEnumeration) (x H : ℝ) :
    (∑' n, cut x H (Z.zero n)) =
      ∑ r ∈ complexWindow H, (mult r:ℂ) * (x:ℂ)^(r:ℂ) / (r:ℂ) := by
  have hs := (Z.hasSum_distinct (f:=cut x H) (cut_summable Z x H).hasSum).tsum_eq
  rw [tsum_eq_sum (s:=complexWindow H) (fun r hr => by
      have hc : ¬ |(r:ℂ).im| ≤ H := fun ht => hr ((finite_complex_window H).mem_toFinset.mpr ht)
      simp [cut,hc])] at hs
  rw [←hs]
  apply Finset.sum_congr rfl
  intro r hr
  have h : |(r:ℂ).im| ≤ H := (finite_complex_window H).mem_toFinset.mp hr
  rw [cut,ite_eq_left h,mul_div_assoc]
  rfl

end
end CutAvg

namespace CutAvg
open Filter Set
open scoped ComplexConjugate
open AnalyticNumberTheory.RiemannZeta
noncomputable section

theorem cut_real (rh : RiemannHypothesis) (Z : ZetaZeroEnumeration) {x : ℝ} (hx : 0 < x)
    (T : ℝ) :
    (∑' n, cut x T (Z.zero n)).re = 2*(spec x (positiveOrdinates rh T)).re := by
  let F (r : CriticalStripZeros) := ((mult r:ℂ) * (x:ℂ)^(r:ℂ) / (r:ℂ)).re
  have he (r : CriticalStripZeros) : F (conjugateRoot r) = F r := by
    unfold F
    rw [conjugateRoot_mult]
    change ((mult r:ℂ) * (x:ℂ)^(conj (r:ℂ)) / conj (r:ℂ)).re = _
    have hc : (x:ℂ)^conj (r:ℂ) = conj ((x:ℂ)^(r:ℂ)) := by
      simp only [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hx.ne'),
        ←Complex.exp_conj,map_mul,←Complex.ofReal_log hx.le,Complex.conj_ofReal]
    rw [hc,←show conj (mult r:ℂ) = (mult r:ℂ) by simp,←map_mul,←map_div₀,Complex.conj_re]
    simp
  have neg : (∑ r ∈ negPart T, F r) = ∑ r ∈ posPart T, F r := by
    symm
    refine Finset.sum_bij (fun r _ => conjugateRoot r)
      (fun r hr => conjugateRoot_mem_neg.mpr hr)
      (fun a _ b _ h => conjugateRoot_involutive.injective h) ?_ (fun r _ => (he r).symm)
    intro r hr
    refine ⟨conjugateRoot r,conjugateRoot_mem_neg.mp ?_,conjugateRoot_involutive r⟩
    rwa [conjugateRoot_involutive]
  have pos : (spec x (positiveOrdinates rh T)).re = ∑ r ∈ posPart T, F r := by
    rw [spec,positiveOrdinates,Finset.sum_map,Complex.re_sum]
    apply Finset.sum_congr rfl
    intro r _
    change ((ord (r:ℂ).im:ℂ)*(x:ℂ)^point (r:ℂ).im / point (r:ℂ).im).re = _
    rw [ord,point_eta (strip_re rh r.property)]
    rfl
  rw [cut_total,Complex.re_sum,pos]
  change (∑ r ∈ complexWindow T, F r) = _
  rw [complexWindow_split,neg,center_empty rh,Finset.sum_empty]
  ring

theorem zero_single {x c T : ℝ} (hx : 2 ≤ x) (hc : 1 < c) (hT : 0 ≤ T)
    {w : ℂ} (hw : w.re = 1/2) :
    ‖K x c T w - cut x T w‖ ≤ (162*x^c) * errWeight T w.im := by
  have hb := J_bound (c:=c) hx hT w (by linarith)
  have hw' : 1/2 ≤ ‖w‖ := by rw [←hw]; exact (le_abs_self w.re).trans (Complex.abs_re_le_norm _)
  have hw₀ : 0 < ‖w‖ := by linarith
  have hy : 1+abs w.im ≤ 3*‖w‖ := by linarith [Complex.abs_im_le_norm w]
  have he : cut x T w = (if |w.im| ≤ T then (x:ℂ)^w else 0) / w := by
    unfold cut
    split <;> simp
  rw [K,he,←sub_div,norm_div,errWeight]
  apply (div_le_div_of_nonneg_right hb hw₀.le).trans
  have hx' : 0 < x := by linarith
  field_simp
  linarith

theorem zero_sum {C T x c : ℝ} (rh : RiemannHypothesis) (Z : ZetaZeroEnumeration)
    (hx : 2 ≤ x) (hc : 1 < c) (hT : 0 ≤ T)
    (hK : Summable (fun n => K x c T (Z.zero n)))
    (hs : Summable (fun n => errWeight T (Z.zero n).im))
    (hb : (∑' n, errWeight T (Z.zero n).im) ≤ C) :
    |(∑' n, K x c T (Z.zero n)).re - 2*(spec x (positiveOrdinates rh T)).re| ≤
    (162*x^c)*C := by
  let g := fun n => K x c T (Z.zero n) - cut x T (Z.zero n)
  have hx' : 0 < x := by linarith
  have hg (n : ℕ) : ‖g n‖ ≤ (162*x^c)*errWeight T (Z.zero n).im :=
    zero_single hx hc hT (strip_re rh (Z.mem_strip n))
  have hn := (hs.mul_left (162*x^c)).of_nonneg_of_le (fun _ => norm_nonneg _) hg
  rw [←cut_real rh Z hx',←Complex.sub_re,←hK.tsum_sub (cut_summable Z x T)]
  apply (Complex.abs_re_le_norm _).trans
  apply (norm_tsum_le_tsum_norm hn).trans
  apply (hn.tsum_le_tsum hg (hs.mul_left _)).trans
  rw [tsum_mul_left]
  exact mul_le_mul_of_nonneg_left hb (by positivity)

end
end CutAvg

namespace CutAvg
open AnalyticNumberTheory.RiemannZeta AnalyticNumberTheory.DirichletSeries
noncomputable section

theorem budget_cap {N : ℕ} (hN : 4 ≤ N) : 3 ≤ 3*budget N := by
  have h := logN hN
  unfold budget
  nlinarith

theorem arch_term {N x : ℕ} (hN : 4 ≤ N) (hx : 2 ≤ x) (hxN : x ≤ N) :
    |(perronKernel x (abscissa N) ((N:ℝ))*(-(arch:ℂ))).re + arch| ≤
      3*abs arch*budget N := by
  let k := perronKernel x (abscissa N) ((N:ℝ))
  have h : ‖(k-1)*(-(arch:ℂ))‖ ≤ 3*abs arch*budget N := by
    rw [norm_mul,norm_neg,Complex.norm_real,Real.norm_eq_abs]
    apply (mul_le_mul_of_nonneg_right ((origin_pole hN hx hxN).trans (budget_cap hN))
      (abs_nonneg _)).trans
    exact le_of_eq (by ring)
  have hi := (Complex.abs_re_le_norm _).trans h
  rw [sub_mul,one_mul,sub_neg_eq_add,Complex.add_re,Complex.ofReal_re] at hi
  exact hi

theorem transfer_zeros (rh : RiemannHypothesis) (Z : ZetaZeroEnumeration)
    {N x : ℕ} (hN : 4 ≤ N) (hx : 2 ≤ x) (hxN : x ≤ N)
    {C : ℝ} (hc : 0 < C)
    (hK : Summable (fun n => K x (abscissa N) ((N:ℝ)) (Z.zero n)))
    (hs : Summable (fun n => errWeight ((N:ℝ)) (Z.zero n).im))
    (hb : (∑' n, errWeight ((N:ℝ)) (Z.zero n).im) ≤ C*(Real.log N)^2/(N:ℝ)) :
    |(∑' n, K x (abscissa N) ((N:ℝ)) (Z.zero n)).re -
      2*(spec x (positiveOrdinates rh ((N:ℝ)))).re| ≤ (486*C)*budget N := by
  have h := zero_sum rh Z (by exact_mod_cast hx : (2:ℝ) ≤ x) (abs_pos hN)
    (Nat.cast_nonneg (α:=ℝ) N) hK hs hb
  apply h.trans
  apply (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (power_le hN hx hxN) (by norm_num : (0:ℝ) ≤ 162))
    (show 0 ≤ C*(Real.log N)^2/(N:ℝ) by positivity)).trans
  unfold budget
  exact le_of_eq (by field_simp;ring)

theorem explicit_formula (rh : RiemannHypothesis) :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 4 ≤ N → ∃ Γ : Finset ℝ,
    (∀ y, y ∈ Γ ↔ y ∈ Set.Ioc 0 ((N:ℝ)) ∧ 0 < ord y) ∧
    ∀ x : ℕ, 2 ≤ x → x ≤ N →
      |midway x - x + 2*(spec x Γ).re + arch| ≤ C*budget N := by
  obtain ⟨Z,_⟩ := exists_centered_logDeriv_riemannZeta
  obtain ⟨D,hD,hd⟩ := density Z
  obtain ⟨B,hB,hb⟩ := perron
  refine ⟨B + 3*abs arch + 3 + 486*D + 31,by positivity,?_⟩
  intro N hN
  let T := (N:ℝ)
  refine ⟨positiveOrdinates rh T,positiveOrdinates_spec rh T,?_⟩
  intro x hx hxN
  obtain ⟨hs,he⟩ := hd N hN
  obtain ⟨hz,ht,hv⟩ := vertical_eq rh Z hN hx
  have hA := arch_term hN hx hxN
  have hZ := transfer_zeros rh Z hN hx hxN hD hz hs he
  have hP := (Complex.abs_re_le_norm _).trans (hb N x hN hx hxN)
  have hK := (Complex.abs_re_le_norm _).trans ((one_pole hN hx hxN).trans (budget_cap hN))
  have hT := (Complex.abs_re_le_norm _).trans (trivial_sum hN hx hxN ht)
  rw [hv,Complex.sub_re,Complex.ofReal_re,Complex.sub_re,Complex.sub_re,Complex.add_re] at hP
  rw [Complex.sub_re,Complex.natCast_re] at hK
  dsimp only [T]
  rw [abs_le] at hA hP hZ hK hT ⊢
  constructor <;> linarith only [hA.1,hA.2,hP.1,hP.2,hZ.1,hZ.2,hK.1,hK.2,hT.1,hT.2]

end
end CutAvg

namespace CutAvg
open Finset AnalyticNumberTheory.RiemannZeta
open scoped ArithmeticFunction.vonMangoldt
noncomputable section

def E (j : ℕ) := ∑ a ∈ Icc 1 j, z a
def R (N : ℕ) := ∑ j ∈ Ico 1 N, E j*E (N-j)

theorem E_one : E 1 = -1 := by simp [E,z]

theorem edge_bound (rh : RiemannHypothesis) :
    ∃ U : ℝ, 0 ≤ U ∧ ∀ N : ℕ, |2*(spec 1 (positiveOrdinates rh N)).re| ≤ U := by
  obtain ⟨Z,_⟩ := exists_centered_logDeriv_riemannZeta
  refine ⟨∑' n, (‖Z.zero n‖^2)⁻¹,tsum_nonneg (fun _ => by positivity),fun N => ?_⟩
  let K := (finite_num_window Z N).toFinset
  rw [←cut_real rh Z zero_lt_one,tsum_eq_sum (f:=fun n => cut 1 N (Z.zero n)) (s:=K)
    (fun n hn => ite_eq_right (fun hm => hn ((finite_num_window Z N).mem_toFinset.mpr hm))),
    Complex.re_sum]
  apply (abs_sum_le_sum_abs _ _).trans
  apply le_trans _ (Z.summable_inv_sq.sum_le_tsum K (fun _ _ => by positivity))
  apply sum_le_sum
  intro n hn
  have h : |(Z.zero n).im| ≤ N := (finite_num_window Z N).mem_toFinset.mp hn
  rw [cut,ite_eq_left h,Complex.ofReal_one,Complex.one_cpow,one_div,Complex.inv_re,
    strip_re rh (Z.mem_strip n),Complex.normSq_eq_norm_sq,abs_of_nonneg (by positivity)]
  rw [div_eq_mul_inv]
  exact mul_le_of_le_one_left (by positivity) (by norm_num)

theorem E_error (rh : RiemannHypothesis) :
    ∃ A : ℝ, 0 < A ∧ ∀ N : ℕ, 4 ≤ N → ∀ j : ℕ, 1 ≤ j → j ≤ N →
    |E j+2*(spec j (positiveOrdinates rh N)).re| ≤ A*budget N := by
  obtain ⟨C,hC,h⟩ := explicit_formula rh
  obtain ⟨U,hU,hu⟩ := edge_bound rh
  refine ⟨C+U+|arch|+2,by positivity,fun N hN j hj hjN => ?_⟩
  have h₁ : 1 ≤ budget N := one_le_pow₀ (logN hN)
  have h₂ : Real.log N ≤ budget N := by unfold budget;nlinarith [logN hN]
  have h₃ := mul_le_mul_of_nonneg_left h₁ hU
  have h₄ := mul_le_mul_of_nonneg_left h₁ (abs_nonneg arch)
  have h₅ := mul_nonneg hC.le (zero_le_one.trans h₁)
  by_cases he : j=1
  · subst j
    rw [E_one,Nat.cast_one]
    apply (abs_add_le _ _).trans
    rw [abs_neg,abs_one]
    linarith only [h₁,h₃,h₄,h₅,hu N,abs_nonneg arch]
  obtain ⟨Γ,hG,hj'⟩ := h N hN
  have heq : Γ = positiveOrdinates rh N := by
    ext y
    rw [hG,positiveOrdinates_spec]
  rw [heq] at hj'
  have hm := abs_le.mp (hj' j (by omega) hjN)
  have hp := ArithmeticFunction.vonMangoldt_nonneg (n:=j)
  have hb : Λ j ≤ Real.log N := ArithmeticFunction.vonMangoldt_le_log.trans
    (Real.log_le_log (by positivity) (by exact_mod_cast hjN))
  have ha := abs_le.mp (le_refl |arch|)
  rw [E,z_mass,abs_le]
  constructor <;> linarith only [h₁,h₂,h₃,h₄,hU,hm.1,hm.2,hp,hb,ha.1,ha.2]

theorem budget_squared {N : ℕ} (hN : 4 ≤ N) : budget N ^ 2 ≤ 256*N := by
  have h := Real.log_le_rpow_div (Nat.cast_nonneg (α:=ℝ) N) (by norm_num : (0:ℝ)<1/4)
  rw [budget,←pow_mul]
  apply (pow_le_pow_left₀ (zero_le_one.trans (logN hN)) h 4).trans
  rw [div_pow,←Real.rpow_mul_natCast (Nat.cast_nonneg _)]
  norm_num
  exact le_of_eq (by ring)

end
end CutAvg
