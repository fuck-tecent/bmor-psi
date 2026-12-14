import Conjectures.TwinPrimes.ThreePrimeSwitchLoss.SieveProfile
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic

section PartSieveFourthLinear

open Real Set BuchstabSwitching

namespace Tri

private theorem fourth_log_quotient_upper {z : ℝ} (hz : 0 ≤ z) (hz₁ : z < 1) :
    Real.log ((1+z)/(1-z)) ≤ 2*(z+z^3/(3*(1-z^2))) := by
  let g : ℝ → ℝ := fun t =>
    Real.log (1+t)-Real.log (1-t)-2*t-2*t^3/(3*(1-z^2))
  have hz₂ : 0 < 1-z^2 := by nlinarith
  have hd (t : ℝ) (ht : t ∈ Icc 0 z) :
      HasDerivAt g (2/(1-t^2)-2-2*t^2/(1-z^2)) t := by
    have hpos : 0 < 1+t := by linarith [ht.1]
    have hneg : 0 < 1-t := by linarith [ht.2]
    have h1 := ((hasDerivAt_const t (1:ℝ)).add (hasDerivAt_id t)).log hpos.ne'
    have h2 := ((hasDerivAt_const t (1:ℝ)).sub (hasDerivAt_id t)).log hneg.ne'
    have h3 := (hasDerivAt_id t).const_mul (2:ℝ)
    have h4 := (((hasDerivAt_id t).pow 3).const_mul (2:ℝ)).div_const (3*(1-z^2))
    convert ((h1.sub h2).sub h3).sub h4 using 1
    · simp only [g,id_eq]
      rfl
    · simp only [id_eq,Pi.add_apply,Pi.sub_apply,zero_add,zero_sub,mul_one,Nat.cast_ofNat]
      have he : 1-t^2 ≠ 0 := by nlinarith only [mul_pos hpos hneg]
      field_simp [hpos.ne',hneg.ne',he,hz₂.ne']
      ring
  have hc : ContinuousOn g (Icc 0 z) := fun t ht => (hd t ht).continuousAt.continuousWithinAt
  have hg : AntitoneOn g (Icc 0 z) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 z) hc
      (fun t ht => (hd t (interior_subset ht)).hasDerivWithinAt)
    intro t ht
    have ht' := (interior_subset ht : t ∈ Icc 0 z)
    have hp : 0 < 1-t^2 := by
      nlinarith [mul_pos (show 0 < 1+t by linarith [ht'.1]) (show 0 < 1-t by linarith [ht'.2])]
    have htz : t^2 ≤ z^2 := sq_le_sq' (by linarith [ht'.1]) ht'.2
    have hb : 2*t^2/(1-t^2) ≤ 2*t^2/(1-z^2) :=
      div_le_div_of_nonneg_left (by positivity) hz₂ (by linarith)
    have hdef : 2/(1-t^2)-2 = 2*t^2/(1-t^2) := by
      field_simp
      ring
    rw [hdef]
    exact sub_nonpos.mpr hb
  have h := hg (show 0 ∈ Icc 0 z from ⟨le_rfl,hz⟩)
    (show z ∈ Icc 0 z from ⟨hz,le_rfl⟩) hz
  have hg0 : g 0 = 0 := by norm_num [g]
  rw [hg0] at h
  dsimp only [g] at h
  rw [Real.log_div (by linarith : 1+z ≠ 0) (by linarith : 1-z ≠ 0)]
  rw [mul_add]
  rw [mul_div_assoc (2:ℝ) (z^3) (3*(1-z^2))] at h
  linarith only [h]

private theorem fourth_linear_poly {v : ℝ} (hv : 1/5 ≤ v) (hv' : v ≤ 1/4) :
    let w := 1-2*v
    let a := 1-4*v
    let d := w^2-a^2
    0 ≤ 2*(3*w^2*d-2*(1-v)*(3*a*d+a^3)) -
      (270*(v-1/5))*(v*(1-v)^2)*(3*w^2*d) := by
  let t := 20*v-4
  have ht : 0 ≤ t := by dsimp [t]; linarith
  have ht' : 0 ≤ 1-t := by dsimp [t]; linarith
  have hp : 0 ≤ (114688000*(1-t)^8 +
      680071168*t*(1-t)^7 + 1634949120*t^2*(1-t)^6 +
      2081228800*t^3*(1-t)^5 + 1605520000*t^4*(1-t)^4 +
      927360000*t^5*(1-t)^3 + 508725000*t^6*(1-t)^2 +
      217875000*t^7*(1-t) + 42656250*t^8) / 2240000000 := by positivity
  dsimp only
  have eq : v = (t+4)/20 := by dsimp [t]; ring
  rw [eq]
  convert hp using 1
  ring

set_option maxHeartbeats 1200000 in
theorem fourthSlope_ge_linear {v : ℝ} (hv : 1/5 ≤ v) (hv' : v ≤ 1/4) :
    270*(v-1/5) ≤ fourthSlope v := by
  let w := 1-2*v
  let a := 1-4*v
  let d := w^2-a^2
  let z := a/w
  let s := 1/v-1
  let m := 2*(z+z^3/(3*(1-z^2)))
  have hv₀ : 0 < v := by linarith
  have hw : 0 < w := by dsimp [w]; linarith
  have ha : 0 ≤ a := by dsimp [a]; linarith
  have haz : a < w := by dsimp [a,w]; linarith
  have hd : 0 < d := by dsimp [d]; nlinarith [mul_pos (sub_pos.mpr haz) (add_pos_of_pos_of_nonneg hw ha)]
  have hz : 0 ≤ z := div_nonneg ha hw.le
  have hz' : z < 1 := (div_lt_one hw).mpr haz
  have h3 : 3 ≤ s := by
    dsimp [s]
    have h := (le_div_iff₀ hv₀).mpr (show 4*v ≤ 1 by linarith)
    linarith
  have h4 : s ≤ 4 := by
    dsimp [s]
    have h := (div_le_iff₀ hv₀).mpr (show 1 ≤ 5*v by linarith)
    linarith
  have hs0 : 0 < s := by linarith
  have hs1 : 0 < s-1 := by linarith
  have hv1 : 0 < 1-v := by linarith
  have hzden : 0 < 1-z := by linarith
  have hs_form : s = (1-v)/v := by dsimp [s]; field_simp
  have hs_sub : s-1 = w/v := by rw [hs_form]; dsimp [w]; field_simp; ring
  have hz_sub : 1-z^2 = d/w^2 := by
    dsimp only [z,d]
    field_simp
  have hlogEq : (1+z)/(1-z) = s-2 := by
    have hw_a : w-a ≠ 0 := (sub_pos.mpr haz).ne'
    calc
      _ = (w+a)/(w-a) := by
        apply (div_eq_div_iff hzden.ne' hw_a).mpr
        dsimp only [z]
        field_simp
      _ = _ := by
        apply (div_eq_iff hw_a).mpr
        dsimp only [s,w,a]
        field_simp
        ring
  have hm : Real.log (s-2) ≤ m := by
    rw [← hlogEq]
    exact fourth_log_quotient_upper hz hz'
  have hg := sieve_profile_gap_fraction_rational (show 1 ≤ s by linarith) le_rfl
    (show s ≤ 5 by linarith) h3 hm
  have hh := div_le_div_of_nonneg_right hg (show 0 ≤ s*v^3 by positivity)
  change _ ≤ (buchstabF 2 s-buchstabf 2 (s-1))/(s*v^3)
  refine le_trans ?_ hh
  have hreplace : (2/s)*(1-s*m/(s-1))/(s*v^3) ≤
      (2/s)*max 0 (1-s*m/(s-1))/(s*v^3) := by
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity)) (by positivity)
  refine le_trans ?_ hreplace
  have hden : 0 < (v*(1-v)^2)*(3*w^2*d) := by positivity
  have hEq : (2/s)*(1-s*m/(s-1))/(s*v^3) =
      2*(3*w^2*d-2*(1-v)*(3*a*d+a^3))/((v*(1-v)^2)*(3*w^2*d)) := by
    dsimp only [m]
    rw [hz_sub,show z=a/w by rfl,hs_sub,hs_form]
    field_simp [hv₀.ne',hw.ne',hd.ne',hv1.ne']
  rw [hEq]
  exact (le_div_iff₀ hden).mpr (by linarith only [fourth_linear_poly hv hv'])

theorem fourthSlope_ge_constant {v : ℝ} (hv : 1/4 ≤ v) (hv' : v ≤ 1/2) :
    27/2 ≤ fourthSlope v := by
  have h : 1/v-1 ≤ 3 := by
    have hh := (div_le_iff₀ (show (0:ℝ)<v by linarith)).mpr (show 1 ≤ 4*v by linarith)
    linarith
  simpa using fourthSlope_rational_lower (show 0<v by linarith) hv' h
    (show (3:ℝ) ≤ 3 by norm_num) (show (3:ℝ) ≤ 5 by norm_num)
    (m:=0) (by norm_num)

end Tri

end PartSieveFourthLinear

section PartSieveFourthResidual

open MeasureTheory intervalIntegral Set

namespace Tri

theorem fourthResidual_indicator (failedThird failedSafe failedFourth : Bool)
    (hsub : failedSafe = true → failedThird = true) :
    let m : ℝ := if failedThird then 1 else 0
    let m₀ : ℝ := if failedSafe then 1 else 0
    let m₄ : ℝ := if failedThird && failedFourth then 1 else 0
    let m₀₄ : ℝ := if failedSafe && failedFourth then 1 else 0
    m-m₀-m₄+m₀₄ = if failedThird && !failedSafe && !failedFourth then 1 else 0 := by
  cases failedThird <;> cases failedSafe <;> cases failedFourth <;> simp_all

theorem fourthResidual_le {a b g m m₀ : ℝ} (hab : a ≤ b)
    (H L B D : ℝ → ℝ)
    (hL : IntervalIntegrable L volume a b)
    (hLB : IntervalIntegrable (fun v => L v * B v) volume a b)
    (hH : IntervalIntegrable (fun v => H v * (m-m₀-B v+D v)) volume a b)
    (horder : ∀ v ∈ Icc a b, 0 ≤ L v ∧ L v ≤ H v)
    (hgain : ∀ v ∈ Icc a b, 0 ≤ m-m₀-B v+D v)
    (hinter : ∀ v ∈ Icc a b, 0 ≤ D v) :
    let j := ∫ v in a..b, L v
    g*m - (∫ v in a..b, H v * (m-m₀-B v+D v)) ≤
      (g-j)*m+j*m₀+(∫ v in a..b, L v * B v) := by
  let j := ∫ v in a..b, L v
  have hInt : IntervalIntegrable (fun v => L v * (m-m₀-B v)) volume a b := by
    have h := (hL.mul_const (m-m₀)).sub hLB
    simpa only [mul_sub] using h
  have hcomp (v : ℝ) (hv : v ∈ Icc a b) :
      L v * (m-m₀-B v) ≤ H v * (m-m₀-B v+D v) :=
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (hinter v hv)) (horder v hv).1).trans
      (mul_le_mul_of_nonneg_right (horder v hv).2 (hgain v hv))
  have hbound := intervalIntegral.integral_mono_on hab hInt hH hcomp
  simp_rw [mul_sub (L _) (m-m₀) (B _)] at hbound
  rw [intervalIntegral.integral_sub (hL.mul_const _) hLB,
    intervalIntegral.integral_mul_const] at hbound
  dsimp only
  change j * (m-m₀) - _ ≤ _ at hbound
  linarith only [hbound]

theorem fourthResidual_base_nonneg {u a b : ℝ} (hu : 0 < u) (hu' : u ≤ 1/3)
    (ha : 0 < a) (hab : a ≤ b) (hb : b ≤ u/(1-u))
    (L : ℝ → ℝ) (hL : IntervalIntegrable L volume a b)
    (hminor : ∀ v ∈ Icc a b, L v ≤ fourthSlope v) :
    0 ≤ marginalSlope (1/u-1)/u^3 -
      (∫ v in a..b, L v)/(u*(1-u)^2) := by
  let h := 1/u-1
  have hh : 2 ≤ h := by
    dsimp [h]
    have he : 3 ≤ 1/u := (le_div_iff₀ hu).mpr (by linarith)
    linarith
  have hup : u/(1-u) = 1/h := by
    dsimp [h]
    have hu1 : 1-u ≠ 0 := by linarith
    field_simp
  rw [hup] at hb
  have hb' : b ≤ 1/2 := hb.trans (one_div_le_one_div_of_le (by norm_num) hh)
  have hf : IntervalIntegrable fourthSlope volume a b :=
    (fourthSlope_continuousOn ha hb').intervalIntegrable_of_Icc hab
  have hbnd := (intervalIntegral.integral_mono_on hab hL hf hminor).trans
    (fourthSlope_integral_le_marginal ha hab hb hh)
  have hp : 0 < u*(1-u)^2 := mul_pos hu (sq_pos_of_pos (by linarith))
  apply sub_nonneg.mpr
  refine (div_le_iff₀ hp).mpr ?_
  convert hbnd using 1
  dsimp [h]
  have hu1 : (1-u) ≠ 0 := by linarith
  field_simp

end Tri

end PartSieveFourthResidual

section PartSieveFourthMoments

open MeasureTheory Real Set intervalIntegral

namespace Tri

noncomputable def fourthMomentPrimitive (a b c : ℝ) (i : Fin 3) (y : ℝ) : ℝ :=
  if i = 0 then c*Real.log y+(b+c)*y+(a+b)*y^2/2+a*y^3/3
  else if i = 1 then c*y+b*y^2/2+a*y^3/3
  else a*y^3/3+(b-a)*y^2/2+(c-b+a)*(y-Real.log (1+y))

private theorem fourthMoment_at_zero (a b c : ℝ) {y : ℝ} (hy : 0 < y) :
    HasDerivAt (fourthMomentPrimitive a b c 0)
      ((a*y^2+b*y+c)*(1+y)/y) y := by
  have hl := (Real.hasDerivAt_log hy.ne').const_mul c
  have h1 := (hasDerivAt_id y).const_mul (b+c)
  have h2 := (((hasDerivAt_id y).pow 2).const_mul (a+b)).div_const (2:ℝ)
  have h3 := (((hasDerivAt_id y).pow 3).const_mul a).div_const (3:ℝ)
  convert ((hl.add h1).add h2).add h3 using 1
  · funext t
    simp [fourthMomentPrimitive]
  · simp only [id_eq,Nat.cast_ofNat,mul_one]
    field_simp
    ring

private theorem fourthMoment_at_one (a b c y : ℝ) :
    HasDerivAt (fourthMomentPrimitive a b c 1) (a*y^2+b*y+c) y := by
  have h1 := (hasDerivAt_id y).const_mul c
  have h2 := (((hasDerivAt_id y).pow 2).const_mul b).div_const (2:ℝ)
  have h3 := (((hasDerivAt_id y).pow 3).const_mul a).div_const (3:ℝ)
  convert (h1.add h2).add h3 using 1
  · funext t
    simp [fourthMomentPrimitive]
  · simp only [id_eq,Nat.cast_ofNat,mul_one]
    ring

private theorem fourthMoment_at_two (a b c : ℝ) {y : ℝ} (hy : 0 < y) :
    HasDerivAt (fourthMomentPrimitive a b c 2) ((a*y^2+b*y+c)*y/(1+y)) y := by
  have h1 := (((hasDerivAt_id y).pow 3).const_mul a).div_const (3:ℝ)
  have h2 := (((hasDerivAt_id y).pow 2).const_mul (b-a)).div_const (2:ℝ)
  have hl := ((hasDerivAt_const y (1:ℝ)).add (hasDerivAt_id y)).log
    (show 1+y ≠ 0 by linarith)
  have h3 := ((hasDerivAt_id y).sub hl).const_mul (c-b+a)
  convert (h1.add h2).add h3 using 1
  · funext t
    simp [fourthMomentPrimitive]
  · simp only [id_eq,Nat.cast_ofNat,mul_one,Pi.add_apply,zero_add]
    field_simp
    ring

set_option maxHeartbeats 1000000 in
theorem fourthMoment_deriv (a b c : ℝ) (i : Fin 3) {u : ℝ} (hu : 0 < u) (hu₁ : u < 1) :
    HasDerivAt (fun x => fourthMomentPrimitive a b c i (x/(1-x)))
      ((a*(u/(1-u))^2+b*(u/(1-u))+c)*u^i.val/(u*(1-u)^2)) u := by
  let y := u/(1-u)
  have hy : 0 < y := div_pos hu (by linarith)
  have hu' : 1-u ≠ 0 := by linarith
  have hd : HasDerivAt (fun x : ℝ => x/(1-x)) (1/(1-u)^2) u := by
    have h := (hasDerivAt_id u).div
      ((hasDerivAt_const u (1:ℝ)).sub (hasDerivAt_id u)) hu'
    convert h using 1
    · funext x
      rfl
    · change 1/(1-u)^2 = (1*(1-u)-u*(0-1))/(1-u)^2
      ring
  fin_cases i
  · have hd₀ := (fourthMoment_at_zero a b c hy).comp u hd
    convert hd₀ using 1
    · rfl
    · change (a*y^2+b*y+c)*u^0/(u*(1-u)^2) =
        ((a*y^2+b*y+c)*(1+y)/y)*(1/(1-u)^2)
      dsimp [y]
      field_simp
      ring
  · have hd₁ := (fourthMoment_at_one a b c y).comp u hd
    convert hd₁ using 1
    · rfl
    · change (a*y^2+b*y+c)*u^1/(u*(1-u)^2) =
        (a*y^2+b*y+c)*(1/(1-u)^2)
      rw [pow_one]
      field_simp
  · have hd₂ := (fourthMoment_at_two a b c hy).comp u hd
    convert hd₂ using 1
    · rfl
    · change (a*y^2+b*y+c)*u^2/(u*(1-u)^2) =
        ((a*y^2+b*y+c)*y/(1+y))*(1/(1-u)^2)
      have hY : 1+y ≠ 0 := by linarith
      have he : y/(1+y)=u := by
        apply (div_eq_iff hY).mpr
        dsimp [y]
        field_simp
        ring
      rw [mul_div_assoc (a*y^2+b*y+c) y (1+y),he]
      field_simp

theorem fourthMoment_integral (a b c : ℝ) (i : Fin 3) {l h : ℝ}
    (hl : 0 < l) (hlh : l ≤ h) (hh : h < 1) :
    (∫ u in l..h, (a*(u/(1-u))^2+b*(u/(1-u))+c)*u^i.val/(u*(1-u)^2)) =
      fourthMomentPrimitive a b c i (h/(1-h)) -
      fourthMomentPrimitive a b c i (l/(1-l)) := by
  have h0 (u : ℝ) (hu : u ∈ Icc l h) : 0 < u := hl.trans_le hu.1
  have h1 (u : ℝ) (hu : u ∈ Icc l h) : u < 1 := hu.2.trans_lt hh
  have hp : ContinuousOn (fun x => fourthMomentPrimitive a b c i (x/(1-x))) (Icc l h) :=
    fun u hu => (fourthMoment_deriv a b c i (h0 u hu) (h1 u hu)).continuousAt.continuousWithinAt
  have hyr : ContinuousOn (fun u : ℝ => u/(1-u)) (Icc l h) :=
    continuousOn_id.div (continuous_const.sub continuous_id).continuousOn
      (fun u hu => sub_ne_zero.mpr (ne_of_gt (h1 u hu)))
  have hpol : ContinuousOn (fun u : ℝ => a*(u/(1-u))^2+b*(u/(1-u))+c) (Icc l h) :=
    ((continuousOn_const.mul (hyr.pow 2)).add (continuousOn_const.mul hyr)).add continuousOn_const
  have hf : ContinuousOn (fun u : ℝ =>
      (a*(u/(1-u))^2+b*(u/(1-u))+c)*u^i.val/(u*(1-u)^2)) (Icc l h) := by
    refine (hpol.mul (continuousOn_id.pow _)).div
      (continuousOn_id.mul ((continuous_const.sub continuous_id).continuousOn.pow 2)) ?_
    intro u hu
    change u*(1-u)^2 ≠ 0
    exact mul_ne_zero (h0 u hu).ne' (pow_ne_zero _ (sub_ne_zero.mpr (h1 u hu).ne'))
  exact integral_eq_sub_of_hasDerivAt_of_le hlh hp (fun u hu =>
    fourthMoment_deriv a b c i (hl.trans hu.1) (hu.2.trans hh))
    (hf.intervalIntegrable_of_Icc hlh)

end Tri

namespace Tri

open MeasureTheory intervalIntegral

/-- The mass, first moment, and secant moment of a linear density on the unit interval. -/
theorem fourth_linear_density_moments (a b : ℝ) :
    (∫ t in (0:ℝ)..1, a+b*t) = a+b/2 ∧
    (∫ t in (0:ℝ)..1, t*(a+b*t)) = a/2+b/3 ∧
    (∫ t in (0:ℝ)..1, t*(1-t)*(a+b*t)) = (a+b/2)/6 := by
  have h0 : IntervalIntegrable (fun _ : ℝ => a) volume 0 1 := intervalIntegrable_const
  have h1 : IntervalIntegrable (fun t : ℝ => t) volume 0 1 :=
    continuous_id.intervalIntegrable _ _
  have h2 : IntervalIntegrable (fun t : ℝ => t^2) volume 0 1 :=
    (continuous_id.pow _).intervalIntegrable _ _
  have h3 : IntervalIntegrable (fun t : ℝ => t^3) volume 0 1 :=
    (continuous_id.pow _).intervalIntegrable _ _
  have i1 : (∫ t in (0:ℝ)..1, t) = 1/2 := by
    convert (integral_pow (a:=(0:ℝ)) (b:=(1:ℝ)) (n:=1)) using 1 <;> norm_num
  have i2 : (∫ t in (0:ℝ)..1, t^2) = 1/3 := by
    rw [integral_pow]
    norm_num
  have i3 : (∫ t in (0:ℝ)..1, t^3) = 1/4 := by
    rw [integral_pow]
    norm_num
  refine ⟨?_, ?_, ?_⟩
  · rw [intervalIntegral.integral_add h0 (h1.const_mul _),intervalIntegral.integral_const,
      smul_eq_mul,intervalIntegral.integral_const_mul,i1]
    ring
  · have eq (t : ℝ) : t*(a+b*t) = a*t+b*t^2 := by ring
    simp_rw [eq]
    rw [intervalIntegral.integral_add (h1.const_mul _) (h2.const_mul _),
      intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,i1,i2]
    ring
  · have eq (t : ℝ) : t*(1-t)*(a+b*t) = (a*t+(b-a)*t^2)-b*t^3 := by ring
    simp_rw [eq]
    rw [intervalIntegral.integral_sub ((h1.const_mul _).add (h2.const_mul _)) (h3.const_mul _),
      intervalIntegral.integral_add (h1.const_mul _) (h2.const_mul _),
      intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul,i1,i2,i3]
    ring

end Tri

end PartSieveFourthMoments

section PartSieveFourthWeight

open MeasureTheory Set intervalIntegral

namespace Tri

noncomputable def fourthMinor (v : ℝ) : ℝ :=
  270*max 0 (min v (1/4)-1/5)

theorem fourthMinor_nonneg (v : ℝ) : 0 ≤ fourthMinor v := by
  exact mul_nonneg (by norm_num) (le_max_left _ _)

theorem fourthMinor_continuous : Continuous fourthMinor := by
  have hmin : Continuous (fun v : ℝ => min v (1/4)) :=
    continuous_min.comp (continuous_id.prodMk continuous_const)
  have hmax : Continuous (fun v : ℝ => max 0 (min v (1/4)-1/5)) :=
    continuous_max.comp (continuous_const.prodMk (hmin.sub continuous_const))
  have hc : Continuous (fun _ : ℝ => (270:ℝ)) := continuous_const
  exact hc.mul hmax

theorem fourthMinor_le_slope {v : ℝ} (hv : 0 < v) (hv' : v ≤ 1/2) :
    fourthMinor v ≤ fourthSlope v := by
  by_cases h : v ≤ 1/5
  · unfold fourthMinor
    rw [max_eq_left (by linarith [min_le_left v (1/4 : ℝ)])]
    simpa using fourthSlope_nonneg hv hv'
  · by_cases h' : v ≤ 1/4
    · unfold fourthMinor
      rw [min_eq_left h',max_eq_right (by linarith)]
      exact fourthSlope_ge_linear (le_of_not_ge h) h'
    · unfold fourthMinor
      rw [min_eq_right (le_of_not_ge h')]
      norm_num
      exact fourthSlope_ge_constant (le_of_not_ge h') hv'

theorem fourthMinor_integral {b : ℝ} (hb : 1/5 ≤ b) :
    (∫ v in (1 / 5 : ℝ)..b, fourthMinor v) =
      135*(min (1/4) b-1/5)^2+(27/2)*max 0 (b-1/4) := by
  have hlo {c : ℝ} (hc₁ : 1/5 ≤ c) (hc₂ : c ≤ 1/4) :
      (∫ v in (1/5:ℝ)..c, fourthMinor v) = 135*(c-1/5)^2 := by
    have hi : (∫ v in (1/5:ℝ)..c, fourthMinor v) =
        ∫ v in (1/5:ℝ)..c, 270*(v-1/5) := by
      apply intervalIntegral.integral_congr
      intro v hv
      rw [uIcc_of_le hc₁] at hv
      unfold fourthMinor
      rw [min_eq_left (hv.2.trans hc₂),max_eq_right (sub_nonneg.mpr hv.1)]
    rw [hi]
    have hD (v : ℝ) : HasDerivAt (fun x : ℝ => 135*(x-1/5)^2) (270*(v-1/5)) v := by
      convert (((hasDerivAt_id v).sub_const (1/5:ℝ)).pow 2).const_mul 135 using 1
      · funext x
        simp only [Pi.pow_apply,id_eq]
      · simp only [id_eq,Nat.cast_ofNat,mul_one]
        ring
    have hc : Continuous (fun v : ℝ => 270*(v-1/5)) := by fun_prop
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun v _ => hD v) (hc.intervalIntegrable (1/5) c)]
    ring
  have hhi {c : ℝ} (hc : 1/4 ≤ c) :
      (∫ v in (1/4:ℝ)..c, fourthMinor v) = (27/2)*(c-1/4) := by
    have hh : (∫ v in (1/4:ℝ)..c, fourthMinor v) = ∫ _ in (1/4:ℝ)..c, (27/2:ℝ) := by
      apply intervalIntegral.integral_congr
      intro v hv
      rw [uIcc_of_le hc] at hv
      unfold fourthMinor
      rw [min_eq_right hv.1]
      norm_num
    rw [hh,intervalIntegral.integral_const,smul_eq_mul]
    ring
  by_cases hh : b ≤ 1/4
  · rw [hlo hb hh,min_eq_right hh,max_eq_left (sub_nonpos.mpr hh),mul_zero,add_zero]
  · have hh' : 1/4 ≤ b := le_of_not_ge hh
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (fourthMinor_continuous.intervalIntegrable (a:=1/5) (b:=1/4))
      (fourthMinor_continuous.intervalIntegrable (a:=1/4) (b:=b)),
      hlo (by norm_num : (1/5:ℝ) ≤ 1/4) le_rfl,hhi hh',
      min_eq_left hh',max_eq_right (sub_nonneg.mpr hh')]

noncomputable def fourthJHigh (u : ℝ) : ℝ :=
  ((27/2)*max 0 (u/(1-u)-1/4))/(u*(1-u)^2)

noncomputable def fourthJLow (u : ℝ) : ℝ :=
  (135*(max 0 (min (1/4) (u/(1-u))-1/5))^2)/(u*(1-u)^2)

theorem fourthWeight_base_nonneg {u : ℝ} (hu : 0 < u) (hu' : u ≤ 1/3) :
    0 ≤ marginalSlope (1/u-1)/u^3-fourthJHigh u-fourthJLow u := by
  let b := u/(1-u)
  have hu₁ : 0 < 1-u := by linarith
  by_cases hb : 1/5 ≤ b
  · have hr := fourthResidual_base_nonneg hu hu' (by norm_num : (0:ℝ)<1/5) hb le_rfl
      fourthMinor (fourthMinor_continuous.intervalIntegrable (1/5) b)
      (fun v hv => fourthMinor_le_slope
        ((by norm_num : (0:ℝ)<1/5).trans_le hv.1) (hv.2.trans
          ((div_le_iff₀ hu₁).mpr (by linarith))))
    rw [fourthMinor_integral hb] at hr
    have hmax : max 0 (min (1/4) b-1/5) = min (1/4) b-1/5 :=
      max_eq_right (sub_nonneg.mpr (le_min (by norm_num) hb))
    unfold fourthJHigh fourthJLow
    change 0 ≤ marginalSlope (1/u-1)/u^3 -
      (27/2)*max 0 (b-1/4)/(u*(1-u)^2) -
      135*(max 0 (min (1/4) b-1/5))^2/(u*(1-u)^2)
    rw [hmax]
    rw [add_div] at hr
    linarith only [hr]
  · have hb₁ : b ≤ 1/4 := by linarith
    have hh : 2 ≤ 1/u-1 := by
      have hf := (le_div_iff₀ hu).mpr (show 3*u ≤ 1 by linarith)
      linarith
    unfold fourthJHigh fourthJLow
    change 0 ≤ marginalSlope (1/u-1)/u^3 -
      (27/2)*max 0 (b-1/4)/(u*(1-u)^2) -
      135*(max 0 (min (1/4) b-1/5))^2/(u*(1-u)^2)
    rw [min_eq_right hb₁,max_eq_left (sub_nonpos.mpr hb₁),
      max_eq_left (by linarith),mul_zero,zero_div,sub_zero]
    norm_num
    exact div_nonneg (marginalSlope_nonneg (by simpa only [one_div] using hh)) (by positivity)

end Tri

end PartSieveFourthWeight

section PartSieveMarginalGrid

open MeasureTheory Set Real intervalIntegral BuchstabSwitching

namespace Tri

theorem marginalSlope_antitone : AntitoneOn marginalSlope (Ici 2) := by
  intro x hx y hy hxy
  have hx' : 2 ≤ x := hx
  have hy' : 2 ≤ y := hy
  have hx0 : 0 < x := by linarith
  have hy0 : 0 < y := by linarith
  have hm := buchstabf_monotoneOn (c:=2) (by norm_num)
    (show x ∈ Ioi 0 from hx0) (show y ∈ Ioi 0 from hy0) hxy
  have ha := buchstabF_antitoneOn (c:=2) (by norm_num)
    (show x-1 ∈ Ioi 0 by show 0<x-1; linarith)
    (show y-1 ∈ Ioi 0 by show 0<y-1; linarith) (by linarith : x-1≤y-1)
  have hpos : 0 ≤ buchstabF 2 (y-1)-buchstabf 2 y := by
    have h := marginalSlope_nonneg hy'
    unfold marginalSlope at h
    simpa only [zero_mul] using (le_div_iff₀ hy0).mp h
  unfold marginalSlope
  exact (div_le_div_of_nonneg_left hpos hx0 hxy).trans
    (div_le_div_of_nonneg_right (by linarith) hx0.le)

theorem marginalZ_continuousOn {A : ℝ} :
    ContinuousOn (marginalZ A) (Ioc 0 (A/3)) := by
  have hp (x : ℝ) (hx : x∈Ioc 0 (A/3)) : x ≠ 0 := hx.1.ne'
  have hc : ContinuousOn (fun x : ℝ => A/x-1) (Ioc 0 (A/3)) :=
    (continuousOn_const.div continuousOn_id hp).sub continuousOn_const
  apply ContinuousOn.div ((marginalSlope_continuous.comp hc) ?_)
    (continuousOn_id.pow _) (fun x hx => pow_ne_zero _ (hp x hx))
  intro x hx
  have he := (le_div_iff₀ hx.1).mpr (show 3*x ≤ A by linarith [hx.2])
  show 1 < A/x-1
  linarith

theorem marginalZ_nonneg {A z : ℝ} (hz : 0 < z) (hA : 3*z ≤ A) :
    0 ≤ marginalZ A z := by
  unfold marginalZ
  have he := (le_div_iff₀ hz).mpr hA
  exact div_nonneg (marginalSlope_nonneg (by linarith)) (by positivity)

/-- A central sample on an interval of size d is bounded by integrating
the profile over its right half and bounding the slow monomial separately. -/
theorem marginal_midpoint_cell {A a b x : ℝ}
    (ha : 0 < a) (hx : a ≤ x) (hxb : x ≤ b) (hA : 3*b ≤ A) :
    (b-x)*(x/b)^3*marginalZ A x ≤
      (marginalG (A/x-1)-marginalG (A/b-1))/A^2 := by
  have h0 : 0 < x := ha.trans_le hx
  have hb : 0 < b := h0.trans_le hxb
  have hp : 0 < A := by linarith
  have hxs (y : ℝ) (hy : y∈Icc x b) : 0<y := h0.trans_le hy.1
  have hhi (y : ℝ) (hy : y∈Icc x b) : y≤A/3 := by linarith [hy.2]
  have hi : IntervalIntegrable (marginalZ A) volume x b := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hxb]
    exact marginalZ_continuousOn.mono fun y hy => ⟨hxs y hy,hhi y hy⟩
  have hright (y : ℝ) (hy : y∈Icc x b) :
      (x/b)^3*marginalZ A x ≤ marginalZ A y := by
    have hy0 := hxs y hy
    have hxs' : A/y-1≤A/x-1 := sub_le_sub_right (div_le_div_of_nonneg_left hp.le h0 hy.1) _
    have hAx := (le_div_iff₀ h0).mpr (show 3*x≤A by linarith)
    have hAy := (le_div_iff₀ hy0).mpr (show 3*y≤A by linarith [hy.2])
    have hsx : 2 ≤ A/x-1 := by linarith
    have hsy : 2 ≤ A/y-1 := by linarith
    have ht := marginalSlope_antitone hsy hsx hxs'
    have hxe : (x/b)^3*marginalZ A x = marginalSlope (A/x-1)/b^3 := by
      unfold marginalZ
      field_simp
    rw [hxe]
    unfold marginalZ
    refine (div_le_div_of_nonneg_right ht (by positivity : 0≤b^3)).trans ?_
    exact div_le_div_of_nonneg_left (marginalSlope_nonneg hsy) (by positivity)
      (pow_le_pow_left₀ hy0.le hy.2 3)
  have h := integral_mono_on hxb intervalIntegrable_const hi hright
  rw [intervalIntegral.integral_const,smul_eq_mul,marginal_z_integral h0 hxb hA] at h
  simpa [mul_assoc] using h

/-- A coarse h-band has certified total mass from two endpoint values.
Use the asserted majorant only on the subinterval where the aperture is active. -/
theorem marginal_weighted_cell {A a b K : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hA : 3*b ≤ A) {w : ℝ → ℝ}
    (hw : ∀ z ∈ Icc a b, w z ≤ K)
    (hw' : IntervalIntegrable (fun z => w z * marginalZ A z) volume a b) :
    (∫ z in a..b, w z * marginalZ A z) ≤
      K * (marginalG (A/a-1)-marginalG (A/b-1))/A^2 := by
  have hi : IntervalIntegrable (marginalZ A) volume a b := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hab]
    exact marginalZ_continuousOn.mono fun z h => ⟨ha.trans_le h.1,by
      linarith [h.2]⟩
  have hr := intervalIntegral.integral_mono_on hab hw' (hi.const_mul K) (fun z hz =>
    mul_le_mul_of_nonneg_right (hw z hz) (marginalZ_nonneg (ha.trans_le hz.1)
      (by linarith [hz.2])))
  rw [intervalIntegral.integral_const_mul, marginal_z_integral ha hab hA] at hr
  simpa only [mul_div_assoc] using hr

/-- Enlarge the numerator parameter downwards before evaluating the
endpoint difference, so long as the smaller parameter still allows h≥2. -/
theorem marginalZ_le_of_lower_parameter {A A' z : ℝ} (hz : 0 < z)
    (h₀ : 3*z ≤ A') (h₁ : A' ≤ A) : marginalZ A z ≤ marginalZ A' z := by
  unfold marginalZ
  apply div_le_div_of_nonneg_right _ (by positivity : 0≤z^3)
  have hx := (le_div_iff₀ hz).mpr h₀
  have hxx := div_le_div_of_nonneg_right h₁ hz.le
  exact marginalSlope_antitone (show 2 ≤ A'/z-1 by linarith)
    (show 2 ≤ A/z-1 by linarith) (by linarith)

theorem marginal_G_two : marginalG 2 = -2 := by
  unfold marginalG
  rw [buchstabf_le_two 2 le_rfl]
  norm_num [buchstabF_on_zero_three 2 (show 0<(3:ℝ) by norm_num) (le_refl 3)]

theorem marginalG_mono : MonotoneOn marginalG (Ici 2) := by
  intro a ha b hb hab
  have h := marginal_integral ha hab
  have hi : 0 ≤ ∫ h in a..b, (h+1)*marginalSlope h :=
    intervalIntegral.integral_nonneg hab (fun h hh =>
    mul_nonneg (by linarith [show 2≤a from ha,hh.1])
      (marginalSlope_nonneg ((show 2≤a from ha).trans hh.1)))
  linarith

end Tri

end PartSieveMarginalGrid

section PartSieveMarginalBins

open MeasureTheory Set Real intervalIntegral

namespace Tri

/-- At a fixed residual parameter A, use an outward closed h-band.
The original z interval can be arbitrarily fine. -/
theorem marginal_h_band {A a b l r : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hl2 : 2 ≤ l) (hl : l ≤ A/b-1) (hr : A/a-1 ≤ r) :
    (∫ z in a..b, marginalZ A z) ≤ (marginalG r-marginalG l)/A^2 := by
  have hb := ha.trans_le hab
  have hA : 3*b ≤ A := (le_div_iff₀ hb).mp (show 3≤A/b by linarith)
  have hA' : 0 ≤ A := by linarith
  have hy : A/b-1 ≤ A/a-1 :=
    sub_le_sub_right (div_le_div_of_nonneg_left hA' ha hab) _
  have h1 := marginalG_mono (show l ∈ Ici 2 from hl2)
    (show A/b-1 ∈ Ici 2 from hl2.trans hl) hl
  have h2 := marginalG_mono (show A/a-1 ∈ Ici 2 from hl2.trans (hl.trans hy))
    (show r ∈ Ici 2 from hl2.trans (hl.trans (hy.trans hr))) hr
  rw [marginal_z_integral ha hab hA]
  exact div_le_div_of_nonneg_right (sub_le_sub h2 h1) (sq_nonneg _)

/-- In h coordinates an upper bound for the angle and pair mass applies
to the full interval between two evaluated G endpoints. -/
theorem weighted_h_band {a b K : ℝ} (ha : 2 ≤ a) (hab : a ≤ b) {w : ℝ → ℝ}
    (hw : ∀ h ∈ Icc a b, w h ≤ K)
    (hwi : IntervalIntegrable (fun h => w h * ((h+1)*marginalSlope h)) volume a b) :
    (∫ h in a..b, w h * ((h+1)*marginalSlope h)) ≤ K*(marginalG b-marginalG a) := by
  have hi : IntervalIntegrable (fun h => (h+1)*marginalSlope h) volume a b := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hab]
    exact (continuousOn_id.add continuousOn_const).mul
      (marginalSlope_continuous.mono (fun h hh => by
        show 1<h
        linarith [hh.1]))
  have hm := intervalIntegral.integral_mono_on hab hwi (hi.const_mul K) (fun h hh =>
    mul_le_mul_of_nonneg_right (hw h hh) (mul_nonneg (by linarith [hh.1])
      (marginalSlope_nonneg (ha.trans hh.1))))
  rwa [intervalIntegral.integral_const_mul, marginal_integral ha hab] at hm

/-- Majorize a weighted z integral inside a residual-parameter interval
by one endpoint parameter and an entire h-band. -/
theorem marginal_box_majorant {A A' a b K l r : ℝ}
    (ha : 0 < a) (hab : a ≤ b) (hl2 : 2 ≤ l)
    (hl : l ≤ A'/b-1) (hr : A'/a-1 ≤ r)
    (hA : A' ≤ A) (hK : 0 ≤ K) {w : ℝ → ℝ}
    (hw : ∀ z ∈ Icc a b, w z ≤ K)
    (hwi : IntervalIntegrable (fun z => w z*marginalZ A z) volume a b) :
    (∫ z in a..b, w z * marginalZ A z) ≤
      K*(marginalG r-marginalG l)/(A')^2 := by
  have hb := ha.trans_le hab
  have hA' : 3*b ≤ A' := (le_div_iff₀ hb).mp (show 3≤A'/b by linarith)
  have hi : IntervalIntegrable (marginalZ A') volume a b := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hab]
    exact marginalZ_continuousOn.mono (fun z hz => ⟨ha.trans_le hz.1, by
      linarith [hz.2]⟩)
  have hm := intervalIntegral.integral_mono_on hab hwi (hi.const_mul K) (fun z hz => by
    have hz0 := ha.trans_le hz.1
    have hz1 : 3*z ≤ A' := by linarith [hz.2]
    exact (mul_le_mul_of_nonneg_right (hw z hz) (marginalZ_nonneg hz0 (hz1.trans hA))).trans
      (mul_le_mul_of_nonneg_left (marginalZ_le_of_lower_parameter hz0 hz1 hA) hK))
  rw [intervalIntegral.integral_const_mul] at hm
  exact hm.trans (by
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (marginal_h_band ha hab hl2 hl hr) hK)

end Tri

end PartSieveMarginalBins

section PartSieveMarginalWeighted

open MeasureTheory Set Real intervalIntegral

namespace Tri

/-- Weighted form of the same change of variable. It allows the geometric
and angular factors to be bounded on a coarse grid in the h coordinate. -/
theorem marginal_z_weighted {A a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hA : 0 < A) (w : ℝ → ℝ) :
    (∫ z in a..b, w z*marginalZ A z) =
      (∫ h in (A/b-1)..(A/a-1), w (A/(h+1))*((h+1)*marginalSlope h))/A^2 := by
  let H : ℝ → ℝ := fun z => A/z-1
  let G : ℝ → ℝ := fun h => w (A/(h+1))*((h+1)*marginalSlope h)
  have hc : ContinuousOn H (uIcc a b) := by
    rw [uIcc_of_le hab]
    exact (continuousOn_const.div continuousOn_id
      (fun z (hz : z ∈ Icc a b) => (ha.trans_le hz.1).ne')).sub continuousOn_const
  have hd (z : ℝ) (hz : z ∈ Ioo (min a b) (max a b)) :
      HasDerivAt H (-A/z^2) z := by
    rw [min_eq_left hab,max_eq_right hab] at hz
    have h0 : z ≠ 0 := (ha.trans hz.1).ne'
    convert (((hasDerivAt_const z A).div (hasDerivAt_id z) h0).sub_const 1) using 1
    · rfl
    · simp
  have hsgn (z : ℝ) (hz : z ∈ Ioo (min a b) (max a b)) : -A/z^2 ≤ 0 := by
    exact div_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg z)
  have h := integral_deriv_smul_comp_of_deriv_nonpos (g := G) hc hd hsgn
  simp only [smul_eq_mul,Function.comp_apply] at h
  have hi : (∫ z in a..b, (-A/z^2)*G (H z)) =
      -A^2 * (∫ z in a..b, w z*marginalZ A z) := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro z hz
    rw [uIcc_of_le hab] at hz
    have hz' := (ha.trans_le hz.1).ne'
    have hh : H z+1 = A/z := by dsimp [H]; ring
    have hz'' : A/(H z+1)=z := by rw [hh]; field_simp
    unfold G marginalZ
    dsimp only
    rw [hz'',hh]
    dsimp [H]
    field_simp
  rw [hi,integral_symm (a := H b) (b := H a)] at h
  have heq : (∫ z in a..b, w z*marginalZ A z)*A^2 =
      ∫ h in (A/b-1)..(A/a-1), w (A/(h+1))*((h+1)*marginalSlope h) := by
    change -A^2 * (∫ z in a..b, w z*marginalZ A z) =
      -(∫ h in (A/b-1)..(A/a-1), w (A/(h+1))*((h+1)*marginalSlope h)) at h
    linarith
  exact (eq_div_iff (pow_ne_zero _ hA.ne')).mpr heq

end Tri

end PartSieveMarginalWeighted

section PartSieveMarginalLevel

open MeasureTheory Set Real intervalIntegral BuchstabSwitching

namespace Tri

theorem f_profile_level_integral {P z C D : ℝ}
    (hz : 0 < z) (hC : P+3*z ≤ C) (hCD : C ≤ D) :
    (buchstabf 2 ((D-P)/z-1)-buchstabf 2 ((C-P)/z-1))/z =
      ∫ L in C..D, marginalZ (L-P) z * z := by
  let H : ℝ → ℝ := fun L => (L-P)/z-1
  have hH (x : ℝ) (hx : x∈Icc C D) : H x ∈ Ioi (1:ℝ) := by
    have h := (le_div_iff₀ hz).mpr (show 3*z≤x-P by linarith [hx.1])
    show 1 < (x-P)/z-1
    linarith
  have hc : ContinuousOn H (Icc C D) :=
    ((continuous_sub_right _).continuousOn.div_const _).sub continuousOn_const
  have hc' : ContinuousOn (fun x => buchstabf 2 (H x)/z) (Icc C D) :=
    ((buchstabf_continuousOn 2).comp hc (fun x hx =>
      mem_Ioi.mpr (zero_lt_one.trans (mem_Ioi.mp (hH x hx))))).div_const _
  have hi : IntervalIntegrable (fun L => marginalZ (L-P) z * z) volume C D := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hCD]
    change ContinuousOn (fun L => marginalSlope (H L)/z^3*z) (Icc C D)
    exact ((marginalSlope_continuous.comp hc hH).div_const _).mul continuousOn_const
  have hderiv (x : ℝ) (hx : x ∈ Ioo C D) :
      HasDerivAt (fun x => buchstabf 2 (H x)/z) (marginalZ (x-P) z*z) x := by
    have hH2 : 2 < H x := by
      have h := (lt_div_iff₀ hz).mpr (show 3*z<x-P by linarith [hx.1])
      dsimp [H]
      linarith
    have hg : HasDerivAt H (1/z) x := by
      simpa only [id_eq] using (((hasDerivAt_id x).sub_const P).div_const z).sub_const 1
    have h := ((marginalSlope_deriv hH2).comp x hg).div_const z
    convert h using 1
    · rfl
    · unfold marginalZ
      dsimp [H]
      field_simp
  have h' := integral_eq_sub_of_hasDerivAt_of_le hCD hc' hderiv hi
  rw [h']
  exact sub_div _ _ _

end Tri

end PartSieveMarginalLevel

section PartSieveMarginalMoments

open MeasureTheory intervalIntegral Set BuchstabSwitching

namespace Tri

noncomputable def marginalU (u : ℝ) : ℝ := marginalZ 1 u

theorem marginal_u_mass {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb : b ≤ 1/3) :
    (∫ u in a..b, marginalU u) = marginalG (1/a-1)-marginalG (1/b-1) := by
  unfold marginalU
  simpa using marginal_z_integral (A:=1) ha hab (by linarith : 3*b≤1)

theorem marginal_u_first {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb : b ≤ 1/3) :
    (∫ u in a..b, u*marginalU u) =
      buchstabf 2 (1/a-1)-buchstabf 2 (1/b-1) := by
  unfold marginalU
  rw [marginal_z_weighted ha hab (by norm_num : (0:ℝ)<1) (fun t => t)]
  have hb₀ : 0 < b := ha.trans_le hab
  have h₂ : 2 ≤ 1/b-1 := by
    have h := (le_div_iff₀ hb₀).mpr (show 3*b≤1 by linarith)
    linarith
  have hxy : 1/b-1 ≤ 1/a-1 := by
    exact sub_le_sub_right (div_le_div_of_nonneg_left zero_le_one ha hab) _
  rw [one_pow,div_one]
  have hf (t : ℝ) (ht : t∈Icc (1/b-1) (1/a-1)) : 1<t := by
    linarith [ht.1]
  have hi : IntervalIntegrable marginalSlope volume (1/b-1) (1/a-1) := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hxy]
    apply marginalSlope_continuous.mono
    exact fun t ht => hf t ht
  calc
    _ = ∫ h in (1/b-1)..(1/a-1), marginalSlope h := by
      apply intervalIntegral.integral_congr
      intro t ht
      rw [uIcc_of_le hxy] at ht
      have he : t+1 ≠ 0 := by linarith [hf t ht]
      field_simp
    _ = _ := by
      apply integral_eq_sub_of_hasDerivAt_of_le hxy
        ((buchstabf_continuousOn 2).mono (fun t ht => by show 0<t; linarith [hf t ht])) _ hi
      exact fun t ht => marginalSlope_deriv (h₂.trans_lt ht.1)

private theorem marginal_u_integrable {a b : ℝ} (ha : 0<a) (hab : a≤b) (hb : b≤1/3) :
    IntervalIntegrable marginalU volume a b := by
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le hab]
  unfold marginalU
  exact marginalZ_continuousOn.mono fun t ht => ⟨ha.trans_le ht.1,ht.2.trans hb⟩

set_option maxHeartbeats 500000 in
/-- Bound a center moment by a secant line on a subinterval. -/
theorem marginal_u_second_cell {a b c : ℝ} (ha : 0<a) (hab : a≤b) (hb : b≤1/3) :
    (∫ u in a..b, (u-c)^2*marginalU u) ≤
      (a+b-2*c)*(buchstabf 2 (1/a-1)-buchstabf 2 (1/b-1)) +
      (c^2-a*b)*(marginalG (1/a-1)-marginalG (1/b-1)) := by
  have hm : ContinuousOn marginalU (Icc a b) := by
    unfold marginalU
    exact marginalZ_continuousOn.mono fun t ht => ⟨ha.trans_le ht.1,ht.2.trans hb⟩
  have hi₀ := marginal_u_integrable ha hab hb
  have hi₁ : IntervalIntegrable (fun t => t*marginalU t) volume a b := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hab]
    exact continuousOn_id.mul hm
  have hi₂ : IntervalIntegrable (fun t => (t-c)^2*marginalU t) volume a b := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hab]
    exact ((continuous_sub_right _).continuousOn.pow _).mul hm
  have hr : ∀ t∈Icc a b, (t-c)^2*marginalU t ≤
      (a+b-2*c)*(t*marginalU t)+(c^2-a*b)*marginalU t := by
    intro t ht
    have h₀ := mul_nonneg (sub_nonneg.mpr ht.1) (sub_nonneg.mpr ht.2)
    have h₁ : 0 ≤ marginalU t :=
      marginalZ_nonneg (A:=1) (ha.trans_le ht.1) (by linarith [ht.2])
    have he : (t-c)^2 ≤ (a+b-2*c)*t+(c^2-a*b) := by nlinarith
    have ht' := mul_le_mul_of_nonneg_right he h₁
    convert ht' using 1
    ring
  have h := intervalIntegral.integral_mono_on hab hi₂
    ((hi₁.const_mul _).add (hi₀.const_mul _)) hr
  rw [integral_add (hi₁.const_mul _) (hi₀.const_mul _),intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul,marginal_u_first ha hab hb,marginal_u_mass ha hab hb] at h
  exact h

end Tri

end PartSieveMarginalMoments

section PartSieveEndpoint

open MeasureTheory Set
open scoped ENNReal

namespace Tri

noncomputable def endpointLeft (M : Measure ℝ) (W m : ℝ) : ℝ :=
  W*(1-m)-((∫ _, (1:ℝ) ∂M)-(∫ x, x ∂M))

noncomputable def endpointRight (M : Measure ℝ) (W m : ℝ) : ℝ :=
  W*m-(∫ x, x ∂M)

noncomputable def endpointExtend (M : Measure ℝ) (W m : ℝ) : Measure ℝ :=
  M + ENNReal.ofReal (endpointLeft M W m) • Measure.dirac 0 +
    ENNReal.ofReal (endpointRight M W m) • Measure.dirac 1

theorem endpointExtend_compl_unit (M : Measure ℝ) (W m : ℝ)
    (hM : M (Icc (0:ℝ) 1)ᶜ = 0) :
    endpointExtend M W m (Icc (0:ℝ) 1)ᶜ = 0 := by
  have hs : MeasurableSet (Icc (0:ℝ) 1)ᶜ := measurableSet_Icc.compl
  simp [endpointExtend,add_apply,hM,hs]

theorem endpointExtend_integrable {M : Measure ℝ} {W m : ℝ} {f : ℝ → ℝ}
    (hf : Integrable f M) : Integrable f (endpointExtend M W m) := by
  have h0 : Integrable f (Measure.dirac (0:ℝ)) := integrable_dirac (by simp)
  have h1 : Integrable f (Measure.dirac (1:ℝ)) := integrable_dirac (by simp)
  exact (hf.add_measure (h0.smul_measure ENNReal.ofReal_ne_top)).add_measure
    (h1.smul_measure ENNReal.ofReal_ne_top)

theorem endpointExtend_integral {M : Measure ℝ} {W m : ℝ} {f : ℝ → ℝ}
    (hf : Integrable f M) (hl : 0 ≤ endpointLeft M W m) (hr : 0 ≤ endpointRight M W m) :
    (∫ x, f x ∂endpointExtend M W m) =
      (∫ x, f x ∂M)+endpointLeft M W m*f 0+endpointRight M W m*f 1 := by
  have h0 : Integrable f (ENNReal.ofReal (endpointLeft M W m) • Measure.dirac (0:ℝ)) :=
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
  have h1 : Integrable f (ENNReal.ofReal (endpointRight M W m) • Measure.dirac (1:ℝ)) :=
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
  rw [endpointExtend,integral_add_measure (hf.add_measure h0) h1,
    integral_add_measure hf h0]
  simp [ENNReal.toReal_ofReal hl, ENNReal.toReal_ofReal hr, smul_eq_mul]

theorem endpointExtend_integral_le {M : Measure ℝ} {W m : ℝ} {f : ℝ → ℝ}
    (hf : Integrable f M) (hl : 0 ≤ endpointLeft M W m) (hr : 0 ≤ endpointRight M W m)
    (h0 : 0 ≤ f 0) (h1 : 0 ≤ f 1) :
    (∫ x, f x ∂M) ≤ ∫ x, f x ∂endpointExtend M W m := by
  rw [endpointExtend_integral hf hl hr]
  linarith only [mul_nonneg hl h0,mul_nonneg hr h1]

theorem endpointExtend_mass {M : Measure ℝ} {W m : ℝ}
    (hM : Integrable (fun _ : ℝ => (1:ℝ)) M)
    (hl : 0 ≤ endpointLeft M W m) (hr : 0 ≤ endpointRight M W m) :
    (∫ _, (1:ℝ) ∂endpointExtend M W m) = W := by
  rw [endpointExtend_integral hM hl hr]
  unfold endpointLeft endpointRight
  ring

theorem endpointExtend_moment {M : Measure ℝ} {W m : ℝ}
    (hM : Integrable (fun x : ℝ => x) M)
    (hl : 0 ≤ endpointLeft M W m) (hr : 0 ≤ endpointRight M W m) :
    (∫ x, x ∂endpointExtend M W m) = W*m := by
  rw [endpointExtend_integral hM hl hr]
  unfold endpointRight
  ring

theorem endpointExtend_secant {M : Measure ℝ} {W m : ℝ}
    (hM : Integrable (fun x : ℝ => x*(1-x)) M)
    (hl : 0 ≤ endpointLeft M W m) (hr : 0 ≤ endpointRight M W m) :
    (∫ x, x*(1-x) ∂endpointExtend M W m) = ∫ x, x*(1-x) ∂M := by
  rw [endpointExtend_integral hM hl hr]
  ring

set_option maxHeartbeats 1200000 in
theorem endpointExtend_variance {M : Measure ℝ} {W m : ℝ}
    (hM : Integrable (fun _ : ℝ => (1:ℝ)) M) (hX : Integrable (fun x : ℝ => x) M)
    (hQ : Integrable (fun x : ℝ => x*(1-x)) M)
    (hl : 0 ≤ endpointLeft M W m) (hr : 0 ≤ endpointRight M W m) :
    (∫ x, (x-m)^2 ∂endpointExtend M W m) = W*m*(1-m) - (∫ x, x*(1-x) ∂M) := by
  let M' := endpointExtend M W m
  have h₁ : Integrable (fun _ : ℝ => (1:ℝ)) M' := endpointExtend_integrable hM
  have h₂ : Integrable (fun x : ℝ => x) M' := endpointExtend_integrable hX
  have h₃ : Integrable (fun x : ℝ => x*(1-x)) M' := endpointExtend_integrable hQ
  have hp : (fun x : ℝ => (x-m)^2) =
      fun x => ((1-2*m)*x+m^2*1)-x*(1-x) := by
    funext x
    ring
  rw [hp]
  change (∫ x, ((1-2*m)*x + m^2*1) - x*(1-x) ∂M') = _
  have hsum : Integrable (fun x : ℝ => (1-2*m)*x+m^2*1) M' :=
    (h₂.const_mul (1-2*m)).add (h₁.const_mul (m^2))
  rw [integral_sub hsum h₃,integral_add (h₂.const_mul (1-2*m)) (h₁.const_mul (m^2)),
    integral_const_mul,integral_const_mul]
  dsimp only [M']
  rw [endpointExtend_moment hX hl hr, endpointExtend_mass hM hl hr,endpointExtend_secant hQ hl hr]
  ring

theorem endpointExtend_variance_le {M : Measure ℝ} {W m r : ℝ}
    (hM : Integrable (fun _ : ℝ => (1:ℝ)) M) (hX : Integrable (fun x : ℝ => x) M)
    (hQ : Integrable (fun x : ℝ => x*(1-x)) M)
    (hl : 0 ≤ endpointLeft M W m) (hr : 0 ≤ endpointRight M W m)
    (hq : (1-r)*(W*m*(1-m)) ≤ ∫ x, x*(1-x) ∂M) :
    (∫ x, (x-m)^2 ∂endpointExtend M W m) ≤ r*(W*m*(1-m)) := by
  rw [endpointExtend_variance hM hX hQ hl hr]
  nlinarith only [hq]

end Tri

end PartSieveEndpoint

section PartSieveMarginalTail

open MeasureTheory intervalIntegral BuchstabSwitching

namespace Tri

theorem marginalG_nonpos {s : ℝ} (hs : 2 ≤ s) : marginalG s ≤ 0 := by
  have h0 : 0 < s := by linarith
  have h1 : 0 < s+1 := by linarith
  have hf := buchstabf_monotoneOn (c:=2) (by norm_num)
    (show s∈Set.Ioi 0 from h0) (show s+1∈Set.Ioi 0 from h1)
    (by linarith : s ≤ s+1)
  have hl := buchstabf_lt_buchstabF (c:=2) (s:=s+1) (by norm_num) h1
  exact mul_nonpos_of_nonneg_of_nonpos h1.le (sub_nonpos.mpr (hf.trans hl.le))

/-- The remaining profile measure above the last table endpoint is at
most an explicit factorial bound. -/
theorem marginal_tail_mass {n : ℕ} (hn : 2 ≤ n) {b : ℝ} (hb : (n:ℝ) ≤ b) :
    (∫ h in (n:ℝ)..b, (h+1)*marginalSlope h) ≤
      2*((n:ℝ)+1)/(n.factorial:ℝ) := by
  have hn' : 2 ≤ (n:ℝ) := by exact_mod_cast hn
  have hn₀ : 0 < (n:ℝ) := by linarith
  have hF := buchstabF_antitoneOn (c:=2) (by norm_num)
    (show (n:ℝ)∈Set.Ioi 0 from hn₀)
    (show (n:ℝ)+1∈Set.Ioi 0 by show 0<(n:ℝ)+1; positivity)
    (by linarith : (n:ℝ)≤(n:ℝ)+1)
  have sep := sieve_profile_gap hn (s := (n:ℝ)) le_rfl
  have hnpos : 0 ≤ (n:ℝ)+1 := by positivity
  rw [marginal_integral hn' hb]
  have hgn := marginalG_nonpos (hn'.trans hb)
  have h' := mul_le_mul_of_nonneg_left
    (show buchstabF 2 ((n:ℝ)+1)-buchstabf 2 (n:ℝ) ≤ 2/(n.factorial:ℝ) by linarith)
    hnpos
  unfold marginalG at hgn ⊢
  rw [← mul_div_assoc, mul_comm ((n:ℝ)+1) 2] at h'
  linarith

end Tri

end PartSieveMarginalTail
