import Conjectures.Tfc.Tf080.PotBase

namespace TF080
open Real TF082Q

private lemma log_low {x : ℝ} (h : -(1/2) ≤ x) : x-2*x^2 ≤ log (1+x) := by
  have hp : 0 < 1+x := by linarith
  have hl := log_le_sub_one_of_pos (inv_pos.mpr hp)
  rw [log_inv] at hl
  have hb : (1+x)⁻¹ ≤ 1-(x-2*x^2) := by
    rw [inv_le_iff_one_le_mul₀ hp]
    linarith only [mul_nonneg (show 0 ≤ 1+2*x by linarith) (sq_nonneg x)]
  linarith

private lemma exp_mix {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hs : a+b=1) (x y : ℝ) :
    exp (a*x+b*y) ≤ a*exp x+b*exp y := by
  let z := a*x+b*y
  have h (u : ℝ) : (u-z+1)*exp z ≤ exp u := by
    have hv := mul_le_mul_of_nonneg_right (add_one_le_exp (u-z)) (exp_pos z).le
    rwa [←exp_add,sub_add_cancel] at hv
  change exp z ≤ _
  calc
    _ = a*((x-z+1)*exp z)+b*((y-z+1)*exp z) := by
      rw [show a*((x-z+1)*exp z)+b*((y-z+1)*exp z) =
        ((a*x+b*y)+(a+b)*(1-z))*exp z by ring,hs]
      change exp z = (z+1*(1-z))*exp z
      ring
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left (h x) ha) (mul_le_mul_of_nonneg_left (h y) hb)

set_option maxHeartbeats 800000 in
theorem charge_bound {e t x : ℝ} (he : 0<e) (he' : e≤1/3) (ht : 0<t)
    (ht' : t≤1) (hx : 0<x) :
    exp (e^2*(-6-2/3*log x)) ≤ charge e t x := by
  let a := (t+2*e/3)/(1+t)
  let b := (1-2*e/3)/(1+t)
  have ha : 0≤a := by unfold a; positivity
  have hb : 0≤b := div_nonneg (by linarith) (by positivity)
  have hs : a+b=1 := by unfold a b; field_simp; ring
  have hz : -a+b*t= -2*e/3 := by unfold a b; field_simp; ring
  have hu : a ≤ ea e t := by
    have h : a=t/(1+t)+2*e/(3*(1+t)) := by unfold a;field_simp
    rw [h,ea]
    exact le_add_of_nonneg_right (by positivity)
  have hv : b ≤ eb e t := by
    have h : b=1/(1+t)-2*e/(3*(1+t)) := by unfold b;field_simp
    rw [h,eb]
    exact le_add_of_nonneg_right (by positivity)
  let p := -(3*e/2)
  let q := 3*t*e/2
  have hp : -(1/2)≤p := by unfold p;linarith
  have hq : 0≤q := by unfold q; positivity
  have hq' : q≤ -p := by unfold q p;nlinarith
  have ha' : a*(1+p) ≤ c1 e t*(1-e) := by
    rw [c1,show ea e t*(2-e)/2*(1-e)=ea e t*(1+p+e^2/2) by unfold p;ring]
    exact mul_le_mul hu (by linarith [sq_nonneg e]) (by linarith) (ha.trans hu)
  have hb' : b*(1+q) ≤ c2 e t*(1+t*e) := by
    rw [c2,show eb e t*(2+t*e)/2*(1+t*e)=eb e t*(1+q+(t*e)^2/2) by unfold q;ring]
    exact mul_le_mul hv (by linarith [sq_nonneg (t*e)]) (by linarith) (hb.trans hv)
  have h1 : p-9/2*e^2 ≤ log (1+p) := by
    rw [show 9/2*e^2=2*p^2 by unfold p; ring]
    exact log_low hp
  have h2 : q-9/2*e^2 ≤ log (1+q) := by
    refine le_trans ?_ (log_low (by linarith : -(1/2)≤q))
    have hsq : q^2 ≤ p^2 := by nlinarith
    rw [show 9/2*e^2=2*p^2 by unfold p;ring]
    linarith
  calc
    _ ≤ exp (a*(log (1+p)+log x*(-e))+b*(log (1+q)+log x*(t*e))) := by
      rw [exp_le_exp]
      have h3 : a*(p-9/2*e^2+log x*(-e))+b*(q-9/2*e^2+log x*(t*e)) =
          e^2*(-11/2-2/3*log x) := by
        unfold p q
        linear_combination (3*e/2+e*log x)*hz - (9/2*e^2)*hs
      linarith only [h3,mul_le_mul_of_nonneg_left h1 ha,mul_le_mul_of_nonneg_left h2 hb,sq_nonneg e]
    _ ≤ _ := exp_mix ha hb hs _ _
    _ ≤ _ := by
      rw [exp_add,exp_log (by linarith : 0<1+p),exp_add,exp_log (by linarith : 0<1+q),
        charge,rpow_def_of_pos hx,rpow_def_of_pos hx,←mul_assoc,←mul_assoc]
      exact add_le_add (mul_le_mul_of_nonneg_right ha' (exp_pos _).le)
        (mul_le_mul_of_nonneg_right hb' (exp_pos _).le)

theorem sec_bound {e t x y : ℝ} (he : 0<e) (he' : e≤1/3) (ht : 0<t)
    (ht' : t≤1) (hx : 0<x) (hy : 0<y) :
    exp (e^2*(-6-2/3*log (max x y))) ≤ sec e t x y := by
  obtain ⟨z,hz,h⟩ := sec_mid e t hx hy
  have hz' := (lt_min hx hy).trans_le hz.1
  rw [h]
  apply le_trans _ (charge_bound he he' ht ht' hz')
  rw [exp_le_exp]
  exact mul_le_mul_of_nonneg_left (by linarith [log_le_log hz' hz.2]) (sq_nonneg _)

end TF080
