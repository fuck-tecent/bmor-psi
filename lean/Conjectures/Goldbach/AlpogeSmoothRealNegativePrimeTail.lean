import Mathlib
import Conjectures.Goldbach.AlpogeLiLiuFixedSmoothPrimeZeroTransfer
import Conjectures.Goldbach.AlpogeRouteRatiosSqrtAnchoredHadamardZeroIdentity.Archimedean
import Conjectures.Goldbach.AlpogeRouteRatiosSqrtAnchoredHadamardZeroIdentity.GBLinnikMajorAnalyticHadamardBridge

namespace SmoothTail

/- For the fixed window, a second derivative variation bound gives a Mellin
majorant with denominator 144 + t^2. The Poisson identity is needed only
for this primitive character. The resulting norm bound has constant 13/4,
and uses neither real values nor a zero at the centre. -/

section
open Real MeasureTheory Filter Set
open scoped Topology ContDiff
noncomputable section
namespace RealOddResponse

/- For 0 < x < 1 put a = 1/x and b = 1/(1-x). The sign of the second
derivative is the sign of bend a b. The identity a*b = a+b allows us
to use just the linear lower bound on exp (a-b) on the left half. -/
def bend (a b : ℝ) : ℝ :=
  (exp (a-b)-1) * (a^2+b^2)^2 - (1+exp (a-b)) * 2 * (a-b) * (a^2+a*b+b^2)

lemma slope_lower {a b : ℝ} (h : a*b = a+b) (hpos : 0 < a+b) :
    6+3*(a-b) ≤ a^2+b^2 := by
  have hs : 4 ≤ a+b := by
    apply le_of_mul_le_mul_right _ hpos
    nlinarith [sq_nonneg (a-b)]
  by_cases hhi : 8 ≤ a+b
  · nlinarith [sq_nonneg (a-b-3/2)]
  · nlinarith [mul_nonneg (sub_nonneg.mpr (le_of_not_ge hhi)) (sub_nonneg.mpr hs),
      sq_nonneg (5*(a-b)-6)]

lemma bend_nonneg {a b : ℝ} (h : a*b = a+b) (hpos : 0 < a+b) (hba : b ≤ a) :
    0 ≤ bend a b := by
  let z := a-b
  let m := a^2+b^2
  let R := a^2+a*b+b^2
  let E := exp z
  have hz : 0 ≤ z := sub_nonneg.mpr hba
  have hm : 0 ≤ m := by unfold m; positivity
  have hR : 0 ≤ R := by unfold R; nlinarith
  have hu : 2*R ≤ 3*m := by unfold R m; nlinarith [sq_nonneg (a-b)]
  have hv : 6+3*z ≤ m := slope_lower h hpos
  have he : z+1 ≤ E := Real.add_one_le_exp _
  have hp : (4+2*z)*R ≤ m^2 := by
    nlinarith [mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ 2+z),
      mul_le_mul_of_nonneg_right hv hm]
  change 0 ≤ (E-1)*m^2 - (1+E)*2*z*R
  apply sub_nonneg.mpr
  calc
    _ ≤ ((E-1)*(4+2*z))*R := mul_le_mul_of_nonneg_right (by linarith) hR
    _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hp (by linarith)

lemma bend_nonpos {a b : ℝ} (h : a*b = a+b) (hpos : 0 < a+b) (hab : a ≤ b) :
    bend a b ≤ 0 := by
  have ht := bend_nonneg (a:=b) (b:=a) (by linarith) (by linarith) hab
  have he : bend a b = -(exp (a-b)) * bend b a := by
    unfold bend
    rw [show b-a = -(a-b) by ring,Real.exp_neg]
    field_simp
    ring
  rw [he]
  exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (exp_pos _).le) ht

/- On the open transition interval the function equals (1 + oddsExp x)⁻¹. -/
def oddsExp (x : ℝ) := exp (x⁻¹ - (1-x)⁻¹)
def rate (x : ℝ) := (x⁻¹)^2 + ((1-x)⁻¹)^2
def transSlope (x : ℝ) := oddsExp x * rate x / (1+oddsExp x)^2

lemma trans_eq {x : ℝ} (hx : 0 < x) (hy : x < 1) :
    smoothTransition x = (1+oddsExp x)⁻¹ := by
  have hz : 0 < 1-x := sub_pos.mpr hy
  have he : oddsExp x = exp (-(1-x)⁻¹) / exp (-x⁻¹) := by
    rw [oddsExp,←Real.exp_sub]
    congr 1
    ring
  rw [smoothTransition,expNegInvGlue,expNegInvGlue,
    ite_eq_right hx.not_ge,ite_eq_right hz.not_ge,he]
  field_simp

lemma inv_derivs {x : ℝ} (hx : 0 < x) (hy : x < 1) :
    HasDerivAt (fun t : ℝ => t⁻¹) (-(x⁻¹)^2) x ∧
    HasDerivAt (fun t : ℝ => (1-t)⁻¹) (((1-x)⁻¹)^2) x := by
  constructor
  · rw [inv_pow]
    exact hasDerivAt_inv hx.ne'
  · have h := (hasDerivAt_inv (sub_pos.mpr hy).ne').comp x ((hasDerivAt_id' x).const_sub 1)
    simpa only [Function.comp_def,inv_pow,neg_mul_neg,mul_one] using h

lemma odds_deriv {x : ℝ} (hx : 0 < x) (hy : x < 1) :
    HasDerivAt oddsExp (oddsExp x * (-rate x)) x := by
  obtain ⟨ha,hb⟩ := inv_derivs hx hy
  unfold rate
  rw [neg_add,←sub_eq_add_neg]
  exact (ha.sub hb).exp

lemma rate_deriv {x : ℝ} (hx : 0 < x) (hy : x < 1) :
    HasDerivAt rate (-2*(x⁻¹ - (1-x)⁻¹) * ((x⁻¹)^2+x⁻¹*(1-x)⁻¹+((1-x)⁻¹)^2)) x := by
  obtain ⟨ha,hb⟩ := inv_derivs hx hy
  have h := (ha.pow 2).add (hb.pow 2)
  convert h using 1
  · rfl
  push_cast
  ring

lemma trans_d1_on {x : ℝ} (hx : 0 < x) (hy : x < 1) :
    deriv smoothTransition x = transSlope x := by
  have hp : 0 < 1 + oddsExp x := add_pos one_pos (exp_pos _)
  have he : smoothTransition =ᶠ[𝓝 x] (fun t => (1 + oddsExp t)⁻¹) := by
    filter_upwards [lt_mem_nhds hx,gt_mem_nhds hy] with y h₁ h₂
    exact trans_eq h₁ h₂
  have hm := ((odds_deriv hx hy).const_add 1).inv hp.ne'
  rw [(hm.congr_of_eventuallyEq he).deriv,transSlope]
  simp only [mul_neg,neg_neg]

lemma slope_algebra (a b w : ℝ) (hw : 0 < w) (he : exp (a-b) = w) :
    let m := a^2 + b^2
    let d := -2*(a-b)*(a^2+a*b+b^2)
    ((w*(-m)*m+w*d)*(1+w)^2 - w*m*(2*(1+w)*(w*(-m)))) / ((1+w)^2)^2 =
      w*bend a b / (1+w)^3 := by
  dsimp only
  unfold bend
  rw [he]
  field_simp
  ring

lemma trans_d2_on {x : ℝ} (hx : 0 < x) (hy : x < 1) :
    deriv (deriv smoothTransition) x =
      oddsExp x * bend x⁻¹ (1-x)⁻¹ / (1+oddsExp x)^3 := by
  have hw : 0 < oddsExp x := exp_pos _
  have hp : 0 < (1+oddsExp x)^2 := by positivity
  have he : deriv smoothTransition =ᶠ[𝓝 x] transSlope := by
    filter_upwards [lt_mem_nhds hx,gt_mem_nhds hy] with y h₁ h₂
    exact trans_d1_on h₁ h₂
  have ho := odds_deriv hx hy
  have h := ((ho.mul (rate_deriv hx hy)).div ((ho.const_add 1).pow 2) hp.ne')
  rw [he.deriv_eq]
  change deriv ((oddsExp * rate) / ((fun t => 1 + oddsExp t)^2)) x = _
  rw [h.deriv]
  simp only [Pi.pow_apply,Pi.mul_apply,Nat.cast_ofNat,show (2:ℕ)-1=1 by decide,pow_one]
  exact slope_algebra _ _ _ hw rfl

/- The first derivative is nonnegative and vanishes at both endpoints.
At each endpoint it has a local minimum, so the second derivative vanishes too. -/
lemma trans_d1_nonneg (x : ℝ) : 0 ≤ deriv smoothTransition x :=
  smoothTransition.monotone.deriv_nonneg

lemma trans_d1_lo {x : ℝ} (h : x ≤ 0) : deriv smoothTransition x = 0 := by
  apply IsLocalMin.deriv_eq_zero
  exact Eventually.of_forall (fun y => (smoothTransition.zero_of_nonpos h).le.trans
    (smoothTransition.nonneg y))

lemma trans_d1_hi {x : ℝ} (h : 1 ≤ x) : deriv smoothTransition x = 0 := by
  apply IsLocalMax.deriv_eq_zero
  exact Eventually.of_forall (fun y => (smoothTransition.le_one y).trans
    (smoothTransition.one_of_one_le h).symm.le)

lemma trans_d1_zero : deriv smoothTransition 0 = 0 := trans_d1_lo le_rfl
lemma trans_d1_one : deriv smoothTransition 1 = 0 := trans_d1_hi le_rfl

lemma trans_d1_half : deriv smoothTransition (1/2) = 2 := by
  rw [trans_d1_on (by norm_num) (by norm_num)]
  norm_num [transSlope,oddsExp,rate]

lemma trans_d2_flat {x : ℝ} (hz : deriv smoothTransition x = 0) :
    deriv (deriv smoothTransition) x = 0 := by
  apply IsLocalMin.deriv_eq_zero
  exact Eventually.of_forall (fun y => hz.le.trans (trans_d1_nonneg y))

lemma inv_relation {x : ℝ} (hx : 0 < x) (hy : x < 1) :
    x⁻¹ * (1-x)⁻¹ = x⁻¹ + (1-x)⁻¹ := by
  have hz : 0 < 1-x := sub_pos.mpr hy
  field_simp
  ring

lemma trans_d2_left {x : ℝ} (hx : x ≤ 1/2) :
    0 ≤ deriv (deriv smoothTransition) x := by
  by_cases hl : x ≤ 0
  · exact (trans_d2_flat (trans_d1_lo hl)).symm.le
  have hp := lt_of_not_ge hl
  have hy : x < 1 := by linarith
  have hz := sub_pos.mpr hy
  have he : 0 < oddsExp x := exp_pos _
  rw [trans_d2_on hp hy]
  have hb := bend_nonneg (inv_relation hp hy) (by positivity)
    ((inv_le_inv₀ hz hp).mpr (by linarith))
  exact div_nonneg (mul_nonneg he.le hb) (by positivity)

lemma trans_d2_right {x : ℝ} (hx : 1/2 ≤ x) :
    deriv (deriv smoothTransition) x ≤ 0 := by
  by_cases hu : 1 ≤ x
  · exact (trans_d2_flat (trans_d1_hi hu)).le
  have hp : 0 < x := by linarith
  have hy := lt_of_not_ge hu
  have hz := sub_pos.mpr hy
  have he : 0 < oddsExp x := exp_pos _
  rw [trans_d2_on hp hy]
  have hb := bend_nonpos (inv_relation hp hy) (by positivity)
    ((inv_le_inv₀ hp hz).mpr (by linarith))
  exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos he.le hb)
    (by positivity)

/- Near each half of the window, the opposite transition factor is constantly one. -/
lemma affine_chain {f g : ℝ → ℝ} {c x : ℝ} (hg : ∀ u : ℝ, HasDerivAt g c u)
    (he : f =ᶠ[𝓝 x] smoothTransition ∘ g) :
    deriv f x = deriv smoothTransition (g x) * c ∧
    deriv (deriv f) x = deriv (deriv smoothTransition) (g x) * c^2 := by
  obtain ⟨h₁,hs⟩ := contDiff_infty_iff_deriv.mp smoothTransition.contDiff
  have h₂ := (contDiff_infty_iff_deriv.mp hs).1
  have hfun : deriv (smoothTransition ∘ g) =
      fun y => deriv smoothTransition (g y) * c := by
    funext y
    exact ((h₁ (g y)).hasDerivAt.comp y (hg y)).deriv
  have hd := (((h₂ (g x)).hasDerivAt.comp x (hg x)).mul_const c).deriv
  rw [he.deriv_eq,he.deriv.deriv_eq,hfun]
  exact ⟨rfl,hd.trans (by ring)⟩

lemma window_left {u : ℝ} (hu : u ≤ 1/2) :
    deriv FixedTransfer.window u = deriv smoothTransition (16*(u-3/8)) * 16 ∧
    deriv (deriv FixedTransfer.window) u =
      deriv (deriv smoothTransition) (16*(u-3/8)) * 16^2 := by
  apply affine_chain (g := fun y => 16*(y-3/8))
  · intro y
    simpa only [mul_one] using (((hasDerivAt_id' y).sub_const (3/8)).const_mul 16)
  · filter_upwards [gt_mem_nhds (show u < 9/16 by linarith)] with y hy
    rw [FixedTransfer.window,smoothTransition.one_of_one_le (by linarith : 1 ≤ 16*(5/8-y)),
      mul_one]
    rfl

lemma window_right {u : ℝ} (hu : 1/2 ≤ u) :
    deriv FixedTransfer.window u = deriv smoothTransition (16*(5/8-u)) * (-16) ∧
    deriv (deriv FixedTransfer.window) u =
      deriv (deriv smoothTransition) (16*(5/8-u)) * (-16)^2 := by
  apply affine_chain (g := fun y => 16*(5/8-y))
  · intro y
    simpa only [mul_neg,mul_one] using (((hasDerivAt_id' y).const_sub (5/8)).const_mul 16)
  · filter_upwards [lt_mem_nhds (show 7/16 < u by linarith)] with y hy
    rw [FixedTransfer.window,smoothTransition.one_of_one_le (by linarith : 1 ≤ 16*(y-3/8)),
      one_mul]
    rfl

lemma window_d2_start {u : ℝ} (hu : u ≤ 13/32) :
    0 ≤ deriv (deriv FixedTransfer.window) u := by
  rw [(window_left (by linarith : u ≤ 1/2)).2]
  exact mul_nonneg (trans_d2_left (by linarith)) (sq_nonneg _)

lemma window_d2_center {u : ℝ} (ha : 13/32 ≤ u) (hb : u ≤ 19/32) :
    deriv (deriv FixedTransfer.window) u ≤ 0 := by
  rcases le_total u (1/2) with h|h
  · rw [(window_left h).2]
    exact mul_nonpos_of_nonpos_of_nonneg (trans_d2_right (by linarith)) (sq_nonneg _)
  · rw [(window_right h).2]
    exact mul_nonpos_of_nonpos_of_nonneg (trans_d2_right (by linarith)) (sq_nonneg _)

lemma window_d2_end {u : ℝ} (hu : 19/32 ≤ u) :
    0 ≤ deriv (deriv FixedTransfer.window) u := by
  rw [(window_right (by linarith : 1/2 ≤ u)).2]
  exact mul_nonneg (trans_d2_left (by linarith)) (sq_nonneg _)

/- The first derivative rises from 0 to 32, falls to -32 through a flat
segment, then returns to 0. Its total variation is 32 + 64 + 32. -/
lemma abs_deriv_up {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) {a b : ℝ}
    (hab : a ≤ b) (h : ∀ x ∈ Icc a b, 0 ≤ deriv f x) :
    (∫ x in a..b, |deriv f x|) = f b - f a := by
  obtain ⟨hd,hc⟩ := contDiff_infty_iff_deriv.mp hf
  have he : EqOn (fun u => |deriv f u|) (deriv f) (uIcc a b) := by
    rw [uIcc_of_le hab]
    exact fun x hx => abs_of_nonneg (h x hx)
  rw [intervalIntegral.integral_congr he]
  exact intervalIntegral.integral_deriv_eq_sub (fun u _ => hd u)
    (hc.continuous.intervalIntegrable a b)

lemma abs_deriv_down {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) {a b : ℝ}
    (hab : a ≤ b) (h : ∀ x ∈ Icc a b, deriv f x ≤ 0) :
    (∫ x in a..b, |deriv f x|) = -(f b - f a) := by
  obtain ⟨hd,hc⟩ := contDiff_infty_iff_deriv.mp hf
  have he : EqOn (fun u => |deriv f u|) (fun u => -deriv f u) (uIcc a b) := by
    rw [uIcc_of_le hab]
    exact fun x hx => abs_of_nonpos (h x hx)
  rw [intervalIntegral.integral_congr he,intervalIntegral.integral_neg]
  exact congrArg Neg.neg (intervalIntegral.integral_deriv_eq_sub (fun u _ => hd u)
    (hc.continuous.intervalIntegrable a b))

lemma d1_exact : (∫ u in (3/8:ℝ)..(5/8:ℝ), |deriv FixedTransfer.window u|) = 2 := by
  have hf := FixedTransfer.window_smooth
  have hi := (contDiff_infty_iff_deriv.mp hf).2.continuous.abs
  have hl (u : ℝ) (hu : u ∈ Icc (3/8:ℝ) (1/2)) : 0 ≤ deriv FixedTransfer.window u := by
    rw [(window_left hu.2).1]
    exact mul_nonneg (trans_d1_nonneg _) (by norm_num)
  have hr (u : ℝ) (hu : u ∈ Icc (1/2:ℝ) (5/8)) : deriv FixedTransfer.window u ≤ 0 := by
    rw [(window_right hu.1).1]
    exact mul_nonpos_of_nonneg_of_nonpos (trans_d1_nonneg _) (by norm_num)
  rw [←intervalIntegral.integral_add_adjacent_intervals (hi.intervalIntegrable _ (1/2))
        (hi.intervalIntegrable _ _),abs_deriv_up hf (by norm_num) hl,
        abs_deriv_down hf (by norm_num) hr]
  norm_num [FixedTransfer.window,smoothTransition.one_of_one_le (by norm_num : (1:ℝ) ≤ 2)]

lemma d2_exact :
    (∫ u in (3/8:ℝ)..(5/8:ℝ), |deriv (deriv FixedTransfer.window) u|) = 128 := by
  have hf := (contDiff_infty_iff_deriv.mp FixedTransfer.window_smooth).2
  have hi := (contDiff_infty_iff_deriv.mp hf).2.continuous.abs
  rw [←intervalIntegral.integral_add_adjacent_intervals (hi.intervalIntegrable _ (13/32))
        (hi.intervalIntegrable _ _),
      ←intervalIntegral.integral_add_adjacent_intervals (hi.intervalIntegrable (13/32) (19/32))
        (hi.intervalIntegrable _ _)]
  rw [abs_deriv_up hf (by norm_num) (fun _ h => window_d2_start h.2),
      abs_deriv_down hf (by norm_num) (fun _ h => window_d2_center h.1 h.2),
      abs_deriv_up hf (by norm_num) (fun _ h => window_d2_end h.1)]
  rw [(window_left (by norm_num : (13/32:ℝ) ≤ 1/2)).1,
    (window_left (by norm_num : (3/8:ℝ) ≤ 1/2)).1,
    (window_right (by norm_num : (1/2:ℝ) ≤ 19/32)).1,
    (window_right (by norm_num : (1/2:ℝ) ≤ 5/8)).1]
  norm_num [trans_d1_half,trans_d1_zero]

theorem d1_bound : (∫ u in (3/8:ℝ)..(5/8:ℝ), |deriv FixedTransfer.window u|) ≤ 2 :=
  d1_exact.le

theorem d2_bound :
    (∫ u in (3/8:ℝ)..(5/8:ℝ), |deriv (deriv FixedTransfer.window) u|) ≤ 128 :=
  d2_exact.le

end RealOddResponse
end
end

section
open MeasureTheory Set
open scoped ContDiff
noncomputable section

namespace RealOddResponse

private def moment (f : ℝ → ℝ) (s : ℂ) : ℂ :=
  ∫ u in (3/8:ℝ)..(5/8:ℝ), (f u : ℂ) * (u : ℂ) ^ s

private lemma window_moment (z : ℂ) :
    FixedTransfer.mellinWindow z = moment FixedTransfer.window (z - 1) := by
  rw [FixedTransfer.mellinWindow, moment, integral_Icc_eq_integral_Ioc,
    intervalIntegral.integral_of_le (by norm_num : (3/8:ℝ) ≤ 5/8)]

private lemma moment_parts {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    (ha : f (3/8) = 0) (hb : f (5/8) = 0) (z : ℂ) :
    z * moment f (z - 1) = -moment (deriv f) z := by
  have hab : (3/8:ℝ) ≤ 5/8 := by norm_num
  have hslit (x : ℝ) (hx : x ∈ Icc (3/8:ℝ) (5/8)) : (x:ℂ) ∈ Complex.slitPlane :=
    Complex.ofReal_mem_slitPlane.mpr (lt_of_lt_of_le (by norm_num) hx.1)
  obtain ⟨hd,hc⟩ := contDiff_infty_iff_deriv.mp hf
  have hi := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (a := (3/8:ℝ)) (b := (5/8:ℝ))
    (u := fun x : ℝ => (f x : ℂ)) (u' := fun x : ℝ => ((deriv f x : ℝ) : ℂ))
    (v := fun x : ℝ => (x:ℂ) ^ z) (v' := fun x : ℝ => z * (x:ℂ) ^ (z-1))
    (fun x _ => (hd x).hasDerivAt.ofReal_comp)
    (fun x hx => by
      rw [uIcc_of_le hab] at hx
      simpa only [mul_one] using
        ((hasDerivAt_id' (x:ℂ)).cpow_const (c := z) (hslit x hx)).comp_ofReal)
    ((Complex.continuous_ofReal.comp hc.continuous).intervalIntegrable _ _)
    (ContinuousOn.intervalIntegrable_of_Icc hab
      (continuousOn_const.mul (Complex.continuous_ofReal.continuousOn.cpow_const hslit)))
  simp only [ha,hb,Complex.ofReal_zero,zero_mul,sub_zero,zero_sub] at hi
  unfold moment
  rw [← hi, ← intervalIntegral.integral_const_mul]
  exact intervalIntegral.integral_congr fun x _ => mul_left_comm _ _ _

private lemma moment_bound {f : ℝ → ℝ} (hf : Continuous f) {s : ℂ} {B : ℝ}
    (hb : ∀ u ∈ Icc (3/8:ℝ) (5/8), u ^ s.re ≤ B) :
    ‖moment f s‖ ≤ B * ∫ u in (3/8:ℝ)..(5/8:ℝ), |f u| := by
  rw [moment, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.norm_integral_le_of_norm_le (by norm_num) ?_
    ((hf.abs.intervalIntegrable _ _).const_mul B)
  refine Filter.Eventually.of_forall fun u hu => ?_
  have hu0 : 0 < u := lt_trans (by norm_num) hu.1
  rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hu0, Complex.norm_real,
    Real.norm_eq_abs, mul_comm]
  exact mul_le_mul_of_nonneg_right (hb u ⟨hu.1.le,hu.2⟩) (abs_nonneg _)

private lemma window_deriv_zero {x : ℝ} (h : FixedTransfer.window x = 0) :
    deriv FixedTransfer.window x = 0 := by
  have hm : IsLocalMin FixedTransfer.window x :=
    Filter.Eventually.of_forall fun y => h.trans_le (FixedTransfer.window_bounds y).1
  exact hm.deriv_eq_zero

private lemma sqrt_small {u : ℝ} (hu : u ≤ 5/8) : Real.sqrt u ≤ 4/5 :=
  Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith⟩

theorem mellin_limits
    (h1 : (∫ u in (3/8:ℝ)..(5/8:ℝ), |deriv FixedTransfer.window u|) ≤ 2)
    (h2 : (∫ u in (3/8:ℝ)..(5/8:ℝ), |deriv (deriv FixedTransfer.window) u|) ≤ 128)
    (z : ℂ) (hz : z.re = 1/2) :
    ‖FixedTransfer.mellinWindow z‖ ≤ (42/100:ℝ) ∧
    |z.im| * ‖FixedTransfer.mellinWindow z‖ ≤ 8/5 ∧
    z.im ^ 2 * ‖FixedTransfer.mellinWindow z‖ ≤ 64 := by
  have ha : FixedTransfer.window (3/8) = 0 := by
    by_contra h
    exact (lt_irrefl _) (FixedTransfer.window_support h).1
  have hb : FixedTransfer.window (5/8) = 0 := by
    by_contra h
    exact (lt_irrefl _) (FixedTransfer.window_support h).2
  have hd := (contDiff_infty_iff_deriv.mp FixedTransfer.window_smooth).2
  have hdd := (contDiff_infty_iff_deriv.mp hd).2
  have hparts1 := moment_parts FixedTransfer.window_smooth ha hb z
  have hparts2 := moment_parts hd (window_deriv_zero ha) (window_deriv_zero hb) (z+1)
  rw [add_sub_cancel_right] at hparts2
  rw [window_moment]
  refine ⟨?_,?_,?_⟩
  · have h0 : (∫ u in (3/8:ℝ)..(5/8:ℝ), |FixedTransfer.window u|) ≤ 1/4 := by
      calc
        _ ≤ ∫ _ in (3/8:ℝ)..(5/8:ℝ), (1:ℝ) := by
          refine intervalIntegral.integral_mono_on (by norm_num)
            (FixedTransfer.window_smooth.continuous.abs.intervalIntegrable _ _)
            intervalIntegrable_const ?_
          intro u _
          rw [abs_of_nonneg (FixedTransfer.window_bounds u).1]
          exact (FixedTransfer.window_bounds u).2
        _ = 1/4 := by rw [intervalIntegral.integral_const, smul_eq_mul]; norm_num
    refine (moment_bound FixedTransfer.window_smooth.continuous (B := 5/3) ?_).trans
      (by linarith only [h0])
    intro u hu
    have hu0 : 0 < u := lt_of_lt_of_le (by norm_num) hu.1
    have hlower : 3/5 ≤ Real.sqrt u :=
      (Real.le_sqrt (by norm_num) hu0.le).mpr (by linarith [hu.1])
    rw [Complex.sub_re, Complex.one_re, hz, show (1/2:ℝ) - 1 = -(1/2) by norm_num,
      Real.rpow_neg hu0.le, ← Real.sqrt_eq_rpow, inv_le_iff_one_le_mul₀ (Real.sqrt_pos.mpr hu0)]
    linarith only [hlower]
  · calc
      _ ≤ ‖z * moment FixedTransfer.window (z-1)‖ := by
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_right (Complex.abs_im_le_norm z) (norm_nonneg _)
      _ = ‖moment (deriv FixedTransfer.window) z‖ := by rw [hparts1, norm_neg]
      _ ≤ (4/5) * ∫ u in (3/8:ℝ)..(5/8:ℝ), |deriv FixedTransfer.window u| := by
        refine moment_bound hd.continuous ?_
        intro u hu
        rw [hz, ← Real.sqrt_eq_rpow]
        exact sqrt_small hu.2
      _ ≤ 8/5 := by linarith only [h1]
  · have hi : |z.im| ≤ ‖z+1‖ := by simpa using Complex.abs_im_le_norm (z+1)
    calc
      _ ≤ ‖(z+1) * (z * moment FixedTransfer.window (z-1))‖ := by
        rw [norm_mul, norm_mul, ← mul_assoc, ← sq_abs, pow_two]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul hi (Complex.abs_im_le_norm z) (abs_nonneg _) (norm_nonneg _))
          (norm_nonneg _)
      _ = ‖moment (deriv (deriv FixedTransfer.window)) (z+1)‖ := by
        rw [hparts1, mul_neg, hparts2, neg_neg]
      _ ≤ (1/2) * ∫ u in (3/8:ℝ)..(5/8:ℝ), |deriv (deriv FixedTransfer.window) u| := by
        refine moment_bound hdd.continuous ?_
        intro u hu
        have hu0 : 0 < u := lt_of_lt_of_le (by norm_num) hu.1
        rw [Complex.add_re, Complex.one_re, hz, Real.rpow_add hu0, Real.rpow_one,
          ← Real.sqrt_eq_rpow]
        exact (mul_le_mul (sqrt_small hu.2) hu.2 hu0.le (by norm_num)).trans (by norm_num)
      _ ≤ 64 := by linarith only [h2]

end RealOddResponse
end
end

section
open GBLinnikMajorAnalyticCompletedZeros.Primitive
open Complex Filter Finset
open scoped Topology
namespace RealOddResponse

/- The normalization and the Archimedean logarithmic derivative are taken from
`AlpogeRouteRatiosSqrtAnchoredHadamardZeroIdentity.Archimedean`.
The estimates below use Mathlib's Bohr--Mollerup convexity and the Dirichlet
series identity for the logarithmic derivative. -/

private theorem digamma_real_upper {x : ℝ} (hx : 0 < x) :
    (Complex.digamma (x : ℂ)).re ≤ Real.log x := by
  have hΓ : 0 < Real.Gamma x := Real.Gamma_pos_of_pos hx
  have hD := (Complex.hasDerivAt_Gamma_of_re_pos
    (show 0 < (x:ℂ).re from hx)).differentiableAt.hasDerivAt.real_of_complex
  simp only [Complex.Gamma_ofReal,Complex.ofReal_re] at hD
  have hs := Real.convexOn_log_Gamma.le_slope_of_hasDerivAt
    (show x ∈ Set.Ioi (0:ℝ) from hx)
    (show x+1 ∈ Set.Ioi (0:ℝ) from by simp; linarith)
    (show x < x+1 by linarith) (hD.log hΓ.ne')
  rw [slope_def_field,Function.comp_apply,Function.comp_apply,Real.Gamma_add_one hx.ne',
    Real.log_mul hx.ne' hΓ.ne',add_sub_cancel_right,add_sub_cancel_left,div_one] at hs
  rw [Complex.digamma_def,logDeriv_apply,Complex.Gamma_ofReal,Complex.div_ofReal_re]
  exact hs

private theorem anchor_archimedean {q : ℕ} (χ : DirichletCharacter ℂ q) (ho : χ.Odd) :
    (logDeriv χ.gammaFactor (25/2 : ℂ)).re ≤ 5/8 := by
  have hΓ := GBLinnikWeilRightDecomp.gamma_nonzero χ
    (show 0 < (25/2:ℂ).re by norm_num)
  have hx : 0 < (27/4:ℝ) := by norm_num
  have hp := Real.pi_gt_three
  have hπ := Real.pi_pos
  have hd := digamma_real_upper hx
  have hlog : Real.log (27/4) - Real.log Real.pi ≤ 5/4 := by
    rw [← Real.log_div hx.ne' hπ.ne']
    apply (Real.log_le_sub_one_of_pos (by positivity)).trans
    rw [sub_le_iff_le_add,div_le_iff₀ hπ]
    linarith
  rw [GBLinnikWeilRightDecomp.logDeriv_gammaFactor_eq_digamma hΓ,ite_eq_right ho.not_even,
    show ((25/2:ℂ)+1)/2 = ((27/4:ℝ):ℂ) by push_cast;ring]
  have hπ' : (Complex.log (Real.pi:ℂ)).re = Real.log Real.pi := by
    rw [Complex.log_re,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hπ]
  rw [Complex.div_ofNat_re,Complex.add_re,Complex.neg_re,hπ']
  linarith

private noncomputable def anchorCoeffs {q : ℕ} (χ : DirichletCharacter ℂ q) : ℕ → ℂ :=
  (fun n : ℕ => χ (n:ZMod q)) * fun n : ℕ => (ArithmeticFunction.vonMangoldt n:ℂ)

private theorem anchor_term {q : ℕ} (χ : DirichletCharacter ℂ q) {n : ℕ} (hn : 2 ≤ n) :
    ‖LSeries.term (anchorCoeffs χ) (25/2:ℂ) n‖ ≤
      (1/4:ℝ) * (1/((n:ℝ)-1) - 1/(n:ℝ)) := by
  have hn0 : 0 < n := by omega
  have hx : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hx0 : (0:ℝ) < n := by positivity
  have hx1 : 0 < (n:ℝ)-1 := by linarith
  have hn' : ‖anchorCoeffs χ n‖ ≤ (n:ℝ) := by
    rw [anchorCoeffs,Pi.mul_apply,norm_mul,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
    apply (mul_le_of_le_one_left ArithmeticFunction.vonMangoldt_nonneg
      (DirichletCharacter.norm_le_one χ _)).trans
    exact ArithmeticFunction.vonMangoldt_le_log.trans
      ((Real.log_le_sub_one_of_pos hx0).trans (by linarith))
  have hd : 4*(n:ℝ)^3 ≤ (n:ℝ)^(25/2:ℂ).re := by
    calc
      _ ≤ (n:ℝ)^2 * (n:ℝ)^3 := mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
      _ = (n:ℝ)^((5:ℕ):ℝ) := by rw [Real.rpow_natCast];ring
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  rw [LSeries.norm_term_eq,ite_eq_right hn0.ne']
  apply (div_le_div₀ (by positivity) hn' (by positivity) hd).trans
  field_simp
  linarith

private theorem anchor_partial {q : ℕ} (χ : DirichletCharacter ℂ q) (m : ℕ) :
    ‖∑ n ∈ range (m+2), LSeries.term (anchorCoeffs χ) (25/2:ℂ) n‖ ≤
      (1/4:ℝ) * (1 - 1/((m:ℝ)+1)) := by
  induction m with
  | zero =>
    simp [Finset.sum_range_succ,LSeries.term_def,anchorCoeffs,
      ArithmeticFunction.vonMangoldt_apply_one]
  | succ m ih =>
    rw [show m.succ + 2 = m+2+1 by omega,sum_range_succ]
    apply (norm_add_le _ _).trans
    apply (add_le_add ih (anchor_term χ (by omega : 2 ≤ m+2))).trans_eq
    push_cast
    rw [show (m:ℝ)+2-1 = (m:ℝ)+1 by ring,show (m:ℝ)+1+1 = (m:ℝ)+2 by ring]
    ring

private theorem anchor_LSeries {q : ℕ} (χ : DirichletCharacter ℂ q) :
    ‖LSeries (anchorCoeffs χ) (25/2:ℂ)‖ ≤ (1/4:ℝ) := by
  have hs : Summable (LSeries.term (anchorCoeffs χ) (25/2:ℂ)) :=
    DirichletCharacter.LSeriesSummable_twist_vonMangoldt χ (by norm_num)
  apply le_of_tendsto hs.hasSum.tendsto_sum_nat.norm
  filter_upwards [eventually_ge_atTop 2] with n hn
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le' hn
  apply (anchor_partial χ m).trans
  exact mul_le_of_le_one_right (by norm_num) (sub_le_self _ (by positivity))

private theorem anchor_L_bound {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) :
    (logDeriv χ.LFunction (25/2:ℂ)).re ≤ (1/4:ℝ) := by
  have hs : 1 < (25/2:ℂ).re := by norm_num
  have he : -logDeriv χ.LFunction (25/2:ℂ) = LSeries (anchorCoeffs χ) (25/2:ℂ) := by
    rw [logDeriv_apply,DirichletCharacter.deriv_LFunction_eq_deriv_LSeries χ hs,
      DirichletCharacter.LFunction_eq_LSeries χ hs,← neg_div,anchorCoeffs,
      DirichletCharacter.LSeries_twist_vonMangoldt_eq χ hs]
  apply (Complex.re_le_norm _).trans
  rw [← norm_neg,he]
  exact anchor_LSeries χ

theorem anchor_bound_sharp {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hχ : χ ≠ 1) (ho : χ.Odd) :
    (logDeriv (completion χ) (25/2 : ℂ)).re ≤ Real.log q / 2 + 7/8 := by
  have hs : 1 ≤ (25/2:ℂ).re := by norm_num
  have hC := DirichletCharacter.completedLFunction_ne_zero_of_one_le_re χ (Or.inl hχ) hs
  have hlog : (Complex.log (q:ℂ)).re = Real.log q := by
    rw [Complex.log_re,Complex.norm_natCast]
  rw [GBLinnikWeilRightDecomp.log_deriv_normalized_nonzero χ hχ
    (zero_lt_one.trans_le hs) hC,Complex.add_re,Complex.add_re,Complex.div_ofNat_re,hlog]
  linarith [anchor_archimedean χ ho,anchor_L_bound χ]

end RealOddResponse
end

section
/- Adapted from the linnik-69-slab reference proof by JiangZhexin.
Hadamard library copyright Nicholas Bulka. Apache-2.0.
This version adapts GBLinnikMajorAnalyticHadamardInputs.lean,
GBLinnikMajorAnalyticHadamardBridge.lean and GBLinnikMajorAnalyticActualRow.lean
for one primitive character. Nonvanishing at the origin is unconditional,
and only the critical strip for this character requires a zero hypothesis. -/

namespace RealOddResponse

open Complex Filter Set
open scoped Topology ComplexConjugate
open GBLinnikMajorAnalyticCompletedZeros.Primitive
  GBLinnikMajorAnalyticCompletionOrder GBLinnikMajorAnalyticHadamardInputs
  GBLinnikMajorAnalyticGlobalRow GBLinnikMajorAnalyticActualRow
  GBLinnikMajorAnalyticCanonicalProduct GBLinnikMajorAnalyticHadamardOrder
  Hadamard Hadamard.OrderOne

private theorem completionRight {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hχ : χ ≠ 1) {s : ℂ} (hs : 1 ≤ s.re) : completion χ s ≠ 0 :=
  mul_ne_zero (factor_nonzero _) (χ.completedLFunction_ne_zero_of_one_le_re (.inl hχ) hs)

private theorem completionLeft {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hχ : χ ≠ 1) (hp : χ.IsPrimitive) {s : ℂ} (hs : s.re ≤ 0) : completion χ s ≠ 0 := by
  have h := completion_fe χ hp (1-s)
  rw [sub_sub_cancel] at h
  rw [h]
  exact mul_ne_zero (DirichletCharacter.rootNumber_ne_zero hp)
    (completionRight χ⁻¹ (by simpa using hχ) (by simp [sub_re, hs]))

private theorem localZerosCountable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1)
    (h0 : completion χ 0 ≠ 0) : Countable (zeros χ) := by
  let Z : Set ℂ := {s | completion χ s = 0}
  have hA : AnalyticOnNhd ℂ (completion χ) univ :=
    (completion_differentiable χ hχ).differentiableOn.analyticOnNhd isOpen_univ
  have hCo : Zᶜ ∈ codiscrete ℂ :=
    hA.preimage_zero_mem_codiscrete h0
  have hDis := (compl_mem_codiscrete_iff.mp hCo).2
  have hCt := (HereditarilyLindelofSpace.isLindelof Z).countable_of_isDiscrete hDis
  exact hCt.to_subtype

private theorem localMultPos {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1)
    (h0 : completion χ 0 ≠ 0) (z : zeros χ) : 0 < mult χ z := by
  have hA (s : ℂ) : AnalyticAt ℂ (completion χ) s :=
    (completion_differentiable χ hχ).analyticAt s
  have hOrd : analyticOrderAt (completion χ) z.val ≠ 0 :=
    (hA _).analyticOrderAt_ne_zero.mpr z.property
  have hFin : analyticOrderAt (completion χ) z.val ≠ ⊤ := by
    intro he
    have hh := (AnalyticOnNhd.analyticOrderAt_eq_top_iff_eq_zero z.val hA).mp he
    exact h0 (congrFun hh 0)
  unfold mult analyticOrderNatAt
  exact Nat.pos_of_ne_zero (fun he => (ENat.toNat_eq_zero.mp he).elim hOrd hFin)

private noncomputable def localZeroFamily {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hχ : χ ≠ 1) (h0 : completion χ 0 ≠ 0) :
    ZeroSetMultiplicity (completion χ) where
  Zero := zeros χ
  z := Subtype.val
  isZero z := z.property
  mult := mult χ
  mult_pos := localMultPos χ hχ h0

private theorem localCanonical {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hχ : χ ≠ 1) (hp : χ.IsPrimitive) (h0 : completion χ 0 ≠ 0) :
    canonicalLogDeriv (completion χ) (fun s : zeros χ => s.val) (mult χ) := by
  let Z := localZeroFamily χ hχ h0
  let _ : Countable Z.Zero := localZerosCountable χ hχ h0
  have hf := completion_differentiable χ hχ
  have hfin := completion_hasFiniteOrder χ hχ hp
  have ho := completion_order_le_one χ hχ hp
  have hZ (s : ℂ) : completion χ s = 0 ↔ ∃ z : Z.Zero, s = Z.z z := by
    constructor
    · intro h
      exact ⟨⟨s,h⟩,rfl⟩
    · rintro ⟨z,rfl⟩
      exact Z.isZero z
  have hinj : Function.Injective Z.z := fun x y h => Subtype.ext h
  have hNZ (z : Z.Zero) : Z.z z ≠ 0 := by
    intro he
    have hz := Z.isZero z
    rw [he] at hz
    exact h0 hz
  have hmult (z : Z.Zero) : analyticOrderNatAt (completion χ) (Z.z z) = Z.mult z := rfl
  have hS := Hadamard.General.summable_mult_div_norm_pow_of_order_le
    hf hfin (by norm_num : (0:ℝ) ≤ 1) ho Z hZ hinj hNZ hmult
  have hS' : Summable (fun z : zeros χ => (mult χ z:ℝ)/‖z.val‖^2) := by
    norm_num at hS
    exact hS
  obtain ⟨g,hg,hEq⟩ := Hadamard.General.hadamard_factorization_general
    _ hf hfin (by norm_num : (0:ℝ) ≤ 1) ho Z hZ hinj hNZ hmult
  have hg₁ : g.natDegree ≤ 1 := by norm_num at hg; exact hg
  obtain ⟨A,B,hgAB⟩ := Polynomial.exists_eq_X_add_C_of_natDegree_le_one hg₁
  refine canonical_from_product _ (fun s : zeros χ => s.val) (mult χ)
    (fun s hs z he => hs (he.symm ▸ z.property)) hNZ hS' A B ?_
  intro s
  have he := hEq s
  norm_num only [Nat.floor_one] at he
  change completion χ s = Complex.exp (g.eval s) *
    (∏' j : (Σ i : zeros χ, Fin (mult χ i)), weierstrass_E 1 (s/j.1.val)) at he
  rw [hgAB] at he
  simpa using he

theorem local_zero_bound {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1)
    (hp : χ.IsPrimitive)
    (hr : ∀ z : ℂ, 0 < z.re → z.re < 1 → χ.LFunction z = 0 → z.re = 1/2)
    (Z : Finset ℂ) (hZ : ∀ z ∈ Z, z.re = 1/2 ∧ χ.LFunction z = 0) :
    (∑ z ∈ Z, (analyticOrderNatAt χ.LFunction z : ℝ) * (12 / (144 + z.im ^ 2))) ≤
      (logDeriv (completion χ) (25/2 : ℂ)).re := by
  classical
  have hρ (z : zeros χ) : z.val.re = 1/2 := by
    have hlo : 0 < z.val.re := lt_of_not_ge fun h => completionLeft χ hχ hp h z.property
    have hhi : z.val.re < 1 := lt_of_not_ge fun h => completionRight χ hχ h z.property
    apply hr _ hlo hhi
    rw [uncomplete_apply χ hlo, z.property, zero_mul]
  have hFE (s : ℂ) :
      completion χ (1-s) = χ.rootNumber * conj (completion χ (conj s)) := by
    rw [completion_fe χ hp, completion_conj_inv χ hχ]
  have hR (t : ℝ) : completion χ (point (25/2) t) ≠ 0 :=
    completionRight χ hχ (by norm_num [point, Complex.mul_re])
  have hCan := localCanonical χ hχ hp (completionLeft χ hχ hp (by simp))
  have hs := global_row (completion χ) (completion_differentiable χ hχ)
    (fun s : zeros χ => s.val) (mult χ) hρ (DirichletCharacter.rootNumber_ne_zero hp)
    hFE hCan (25/2) hR 0
  norm_num [point, lorentz] at hs
  have hzero (z : ℂ) (hz : z ∈ Z) : completion χ z = 0 := by
    obtain ⟨hzr, hzl⟩ := hZ z hz
    have hzpos : 0 < z.re := by linarith
    rw [uncomplete_apply χ hzpos] at hzl
    exact (mul_eq_zero.mp hzl).resolve_right (uncompletionFactor_nonzero χ hzpos)
  let e : {z // z ∈ Z} ↪ zeros χ :=
    ⟨fun z => ⟨z.val, hzero z.val z.property⟩,
      fun _ _ h => Subtype.ext (congrArg (fun z : zeros χ => z.val) h)⟩
  have h := hs.summable.sum_le_tsum (Z.attach.map e) (fun z _ => by positivity)
  rw [hs.tsum_eq, Finset.sum_map] at h
  apply le_of_mul_le_mul_left _ (show (0 : ℝ) < 2 by norm_num)
  rw [Finset.mul_sum, ← Finset.sum_attach]
  refine le_trans (Finset.sum_le_sum ?_) h
  intro z _
  have hpos : 0 < z.val.re := by rw [(hZ z.val z.property).1]; norm_num
  have hord : mult χ (e z) = analyticOrderNatAt χ.LFunction z.val :=
    completion_orderNatAt χ hχ hpos
  rw [hord, show (e z).val = z.val from rfl]
  exact le_of_eq (by ring)

end RealOddResponse
end

section
/- The critical strip support argument adapts the one in FixedTransfer.critical_sum_changeLevel.
We use the primitive character at its original conductor throughout the zero sum. -/
open Complex GoldbachR581 DirichletCharacter FixedTransfer
open GBLinnikMajorAnalyticCompletedZeros GBLinnikMajorAnalyticCompletedZeros.Primitive

namespace RealOddResponse
noncomputable section
open scoped Classical

/- A single positive kernel dominates the three Mellin estimates. -/
theorem envelope {t y : ℝ} (hy : 0 ≤ y)
    (hb : y ≤ 42/100 ∧ |t| * y ≤ 8/5 ∧ t ^ 2 * y ≤ 64) :
    y ≤ (73 / 12) * (12 / (144 + t ^ 2)) := by
  rw [← mul_div_assoc, le_div_iff₀ (by positivity)]
  obtain ⟨h₀, h₁, h₂⟩ := hb
  by_cases hs : |t| ≤ 5
  · have h : t^2 ≤ 25 := by
      simpa only [sq_abs, show (5:ℝ)^2 = 25 by norm_num] using
        pow_le_pow_left₀ (abs_nonneg t) hs 2
    nlinarith [mul_le_mul_of_nonneg_left h hy]
  by_cases hm : |t| ≤ 32
  · have h : 144 + t^2 ≤ 37 * |t| := by
      nlinarith [sq_abs t, mul_nonneg (sub_nonneg.mpr (le_of_not_ge hs))
        (sub_nonneg.mpr hm)]
    nlinarith [mul_le_mul_of_nonneg_left h hy]
  · have h : 1024 ≤ t^2 := by
      simpa only [sq_abs, show (32:ℝ)^2 = 1024 by norm_num] using
        pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 32) (le_of_not_ge hm) 2
    nlinarith [mul_le_mul_of_nonneg_right h hy]

def MellinLimit : Prop := ∀ z : ℂ, z.re = 1/2 →
  ‖mellinWindow z‖ ≤ (73 / 12) * (12 / (144 + z.im ^ 2))

def RowLimit {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) : Prop :=
  ∀ Z : Finset ℂ, (∀ z ∈ Z, z.re = 1/2 ∧ χ.LFunction z = 0) →
    (∑ z ∈ Z, (analyticOrderNatAt χ.LFunction z : ℝ) * (12 / (144 + z.im ^ 2))) ≤
      Real.log q / 2 + 7/8

theorem critical_support {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hg : ∀ z : ℂ, 0 < z.re → z.re < 1 → χ.LFunction z = 0 → z.re = 1/2)
    (W : ℂ → ℂ) (z : ℂ) (hz : dirichletCriticalZeroTerm χ W z ≠ 0) :
    z.re = 1/2 ∧ χ.LFunction z = 0 := by
  by_cases hs : z.re ∈ Set.Ioo (0 : ℝ) 1
  · have hL : χ.LFunction z = 0 := by
      by_contra h
      have hne : z ≠ 1 := by
        intro he
        simpa [he] using hs.2
      have ha : AnalyticAt ℂ χ.LFunction z :=
        analyticAt_dirichletL_of_regular_parameter (.inl hne)
      have ho := ha.analyticOrderAt_eq_zero.mpr h
      apply hz
      simp [dirichletCriticalZeroTerm, hs, order_eq_natOrder χ hs.2, analyticOrderNatAt, ho]
    exact ⟨hg z hs.1 hs.2 hL, hL⟩
  · exact False.elim (hz (by simp [dirichletCriticalZeroTerm, hs]))

theorem critical_term {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {X : ℝ} (hX : 0 < X) (hm : MellinLimit) (z : ℂ) (hz : z.re = 1/2) :
    ‖dirichletCriticalZeroTerm χ (laplaceTransform (FixedTransfer.logWindow X)) z‖ ≤
      (Real.sqrt X * (73 / 12)) *
        ((analyticOrderNatAt χ.LFunction z : ℝ) * (12 / (144 + z.im ^ 2))) := by
  have hs : z.re ∈ Set.Ioo (0 : ℝ) 1 := by rw [hz]; constructor <;> norm_num
  rw [dirichletCriticalZeroTerm, ite_eq_left hs, order_eq_natOrder χ hs.2,
      Int.cast_natCast, laplace_mellin hX, norm_mul, norm_mul, Complex.norm_natCast,
      Complex.norm_cpow_eq_rpow_re_of_pos hX, hz, ← Real.sqrt_eq_rpow]
  refine le_trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (hm z hz) (Real.sqrt_nonneg X)) (Nat.cast_nonneg _)) ?_
  exact le_of_eq (by ring)

theorem critical_bound {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hg : ∀ z : ℂ, 0 < z.re → z.re < 1 → χ.LFunction z = 0 → z.re = 1/2)
    {X : ℝ} (hX : 0 < X) (hm : MellinLimit) (hr : RowLimit χ) :
    ‖∑' z, dirichletCriticalZeroTerm χ (laplaceTransform (FixedTransfer.logWindow X)) z‖ ≤
      (Real.sqrt X * (73 / 12)) * (Real.log q / 2 + 7/8) := by
  let V := laplaceTransform (FixedTransfer.logWindow X)
  let f := dirichletCriticalZeroTerm χ V
  have hs := window_summable χ hX
  refine le_trans (norm_tsum_le_tsum_norm hs) (hs.tsum_le_of_sum_le ?_)
  intro Z
  let P := fun z : ℂ => z.re = 1/2 ∧ χ.LFunction z = 0
  let S := Z.filter P
  have hS : ∀ z ∈ S, z.re = 1/2 ∧ χ.LFunction z = 0 :=
    fun z hz => (Finset.mem_filter.mp hz).2
  have hfilter : ∑ z ∈ S, ‖f z‖ = ∑ z ∈ Z, ‖f z‖ := by
    refine Finset.sum_filter_of_ne ?_
    intro z _ h
    exact critical_support χ hg V z (norm_ne_zero_iff.mp h)
  change ∑ z ∈ Z, ‖f z‖ ≤ _
  rw [← hfilter]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (hr S hS)
    (by positivity : 0 ≤ Real.sqrt X * (73 / 12)))
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun z hz => critical_term χ hX hm z (hS z hz).1

theorem numeric_bound {N q : ℕ} [NeZero q] (hN : 625001627654 ≤ N) (hd : q ∣ N) :
    Real.log N + (Real.sqrt N * (73 / 12)) * (Real.log q / 2 + 7/8) ≤
    Real.sqrt N * (13 / 4 * Real.log N) := by
  have ha : (2:ℝ)^39 ≤ N := by
    exact_mod_cast (show 2 ^ 39 ≤ N by omega)
  have hq : Real.log q ≤ Real.log N := by
    refine Real.log_le_log (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)) ?_
    exact_mod_cast Nat.le_of_dvd (by omega) hd
  have hl : 27 ≤ Real.log N := by
    have hs := Real.log_le_log (by norm_num) ha
    rw [Real.log_pow] at hs
    norm_num at hs
    linarith [Real.log_two_gt_d9]
  have hs : 1024 ≤ Real.sqrt N := by
    rw [Real.le_sqrt (by norm_num) (by positivity)]
    exact le_trans (by norm_num) ha
  have hb : Real.log N ≤ Real.sqrt N * (Real.log N / 1024) := by
    nlinarith [mul_le_mul_of_nonneg_right hs (show 0 ≤ Real.log N by linarith)]
  calc
    _ ≤ Real.sqrt N * (Real.log N / 1024) +
          (Real.sqrt N * (73 / 12)) * (Real.log q / 2 + 7/8) := by gcongr
    _ = Real.sqrt N * (Real.log N / 1024 + (73 / 12) * (Real.log q / 2 + 7/8)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (by positivity)

def smoothPrime {q : ℕ} (N : ℕ) (χ : DirichletCharacter ℂ q) : ℂ :=
  (1 / Real.sqrt (N : ℝ)) * ∑ n ∈ Finset.Icc 1 N,
    (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod q) *
      (FixedTransfer.window ((n : ℝ)/N) : ℂ)

theorem prime_bound {N q : ℕ} [NeZero N] [NeZero q] (hN : 625001627654 ≤ N)
    (hd : q ∣ N) (hne : q ≠ 1) (χ : DirichletCharacter ℂ q) (hp : χ.IsPrimitive)
    (hg : ∀ z : ℂ, 0 < z.re → z.re < 1 → χ.LFunction z = 0 → z.re = 1/2)
    (hm : MellinLimit) (hr : RowLimit χ) :
    ‖smoothPrime N χ‖ ≤ 13 / 4 * Real.log N := by
  have hX : 0 < (N : ℝ) := by positivity
  have hpos := Real.sqrt_pos.mpr hX
  have eq := primitive_formula hp (X := (N : ℝ)) (by exact_mod_cast (show 3 ≤ N by omega))
  rw [ite_eq_right hne, zero_sub] at eq
  have hb :
      ‖mangoldtSum χ (FixedTransfer.logWindow N)‖ ≤
        Real.sqrt N * (13 / 4 * Real.log N) := by
    rw [eq]
    refine le_trans (norm_sub_le _ _) ?_
    rw [norm_neg]
    exact le_trans (add_le_add (trivial_sum_le_log χ hN) (critical_bound χ hg hX hm hr))
      (numeric_bound hN hd)
  rw [smoothPrime, ← mangoldt_eq_finite χ, norm_mul, norm_div, norm_one,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos hpos, one_div]
  exact (inv_mul_le_iff₀ hpos).mpr hb

theorem primitive_odd {N : ℕ} (χ : DirichletCharacter ℂ N)
    (ho : χ (-1 : ZMod N) = -1) : χ.primitiveCharacter.Odd := by
  have hc : IsCoprime (-1 : ℤ) (N : ℤ) := ⟨-1, 0, by ring⟩
  have he := χ.primitiveCharacter_apply_of_isCoprime hc
  simpa only [DirichletCharacter.Odd, Int.cast_neg, Int.cast_one, ho] using he

theorem nonprincipal {q : ℕ} (χ : DirichletCharacter ℂ q) (ho : χ.Odd) : χ ≠ 1 := by
  rintro rfl
  exact DirichletCharacter.not_even_and_odd (1 : DirichletCharacter ℂ q)
    ⟨DirichletCharacter.even_one, ho⟩

end
end RealOddResponse
end

section
namespace RealOddResponse

theorem fixed_mellin : MellinLimit := by
  intro z hz
  exact envelope (norm_nonneg _) (mellin_limits d1_bound d2_bound z hz)

theorem odd_prime_norm {N q : ℕ} [NeZero N] [NeZero q] (hN : 625001627654 ≤ N)
    (hd : q ∣ N) (hne : q ≠ 1) (χ : DirichletCharacter ℂ q)
    (hp : χ.IsPrimitive) (ho : χ.Odd)
    (hg : ∀ z : ℂ, 0 < z.re → z.re < 1 → χ.LFunction z = 0 → z.re = 1/2) :
    ‖smoothPrime N χ‖ ≤ 13 / 4 * Real.log N := by
  have hχ := nonprincipal χ ho
  apply prime_bound hN hd hne χ hp hg fixed_mellin
  intro Z hZ
  exact (local_zero_bound χ hχ hp hg Z hZ).trans (anchor_bound_sharp χ hχ ho)

theorem character_bound {N : ℕ} [NeZero N] (hN : 625001627654 ≤ N)
    (hg : FixedTransfer.LocalGRH N) (χ : DirichletCharacter ℂ N)
    (ho : χ (-1 : ZMod N) = -1) (hd : 64 < χ.conductor) :
    ‖smoothPrime N χ.primitiveCharacter‖ ≤ 13 / 4 * Real.log N := by
  let : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
  exact odd_prime_norm hN χ.conductor_dvd_level (by omega) χ.primitiveCharacter
    χ.primitiveCharacter_isPrimitive (primitive_odd χ ho)
    (hg χ.conductor inferInstance χ.conductor_dvd_level χ.primitiveCharacter
      χ.primitiveCharacter_isPrimitive)

end RealOddResponse
end

section
/- Real characters inject into the square roots of unity modulo N.
The normalized fourth power of the root count is multiplicative.
Only eight primes need factors greater than one in its upper bound. -/

namespace OddBudget

def nroot (N : ℕ) [NeZero N] :=
  (Finset.univ.filter (fun x : ZMod N => x ^ 2 = 1)).card

theorem nroot_mul {a b : ℕ} [NeZero a] [NeZero b] [NeZero (a*b)]
    (h : a.Coprime b) : nroot (a*b) = nroot a * nroot b := by
  let e := ZMod.chineseRemainder h
  have he (x : ZMod (a*b)) :
      x ^ 2 = 1 ↔ (e x).1 ^ 2 = 1 ∧ (e x).2 ^ 2 = 1 := by
    rw [← e.injective.eq_iff, map_pow, map_one, Prod.ext_iff]
    rfl
  unfold nroot
  rw [← Fintype.card_subtype, ← Fintype.card_subtype, ← Fintype.card_subtype,
      ← Fintype.card_prod]
  exact Fintype.card_congr ((Equiv.subtypeEquiv e.toEquiv he).trans
    Equiv.subtypeProdEquivProd)

theorem nroot_le_phi (n : ℕ) [NeZero n] : nroot n ≤ n.totient := by
  unfold nroot
  rw [← Fintype.card_subtype, ← ZMod.card_units_eq_totient]
  let f : {x : ZMod n // x ^ 2 = 1} → (ZMod n)ˣ := fun x =>
    ⟨x.1, x.1, pow_two x.1 ▸ x.2, pow_two x.1 ▸ x.2⟩
  exact Fintype.card_le_of_injective f fun _ _ h =>
    Subtype.ext (congrArg (fun u : (ZMod n)ˣ => u.val) h)


private theorem square_divisibility {p k a : ℕ} (hp : p.Prime) (h : p^k ∣ a*(a+2)) :
    p^k ∣ 2*a ∨ p^k ∣ 2*(a+2) := by
  let g := Nat.gcd a (a+2)
  have hg : 0 < g := Nat.gcd_pos_of_pos_right a (by omega)
  have ha : g ∣ a := Nat.gcd_dvd_left _ _
  have hb : g ∣ a+2 := Nat.gcd_dvd_right _ _
  have hg2 : g ∣ 2 := (Nat.dvd_add_iff_right ha).mpr hb
  have hc : Nat.Coprime (a/g) ((a+2)/g) := Nat.coprime_div_gcd_div_gcd hg
  by_cases hpa : p ∣ a/g
  · have hpb : p.Coprime ((a+2)/g) := hc.of_dvd_left hpa
    have hd : p^k ∣ (g*a)*((a+2)/g) := by
      rw [mul_comm g a,mul_assoc,Nat.mul_div_cancel' hb]
      exact h
    exact Or.inl (((hpb.pow_left k).dvd_of_dvd_mul_right hd).trans (mul_dvd_mul_right hg2 a))
  · have hpc := hp.coprime_iff_not_dvd.mpr hpa
    have hd : p^k ∣ (a/g)*(g*(a+2)) := by
      rw [← mul_assoc,Nat.div_mul_cancel ha]
      exact h
    exact Or.inr (((hpc.pow_left k).dvd_of_dvd_mul_left hd).trans (mul_dvd_mul_right hg2 (a+2)))

private theorem square_doubled {p k : ℕ} (hp : p.Prime) [NeZero (p^k)]
    {x : ZMod (p^k)} (hx : x^2 = 1) :
    2*(x-1) = 0 ∨ 2*(x+1) = 0 := by
  let a := (x-1).val
  have ha : (a : ZMod (p^k)) = x-1 := ZMod.natCast_zmod_val _
  have hb : ((a+2:ℕ) : ZMod (p^k)) = x+1 := by
    rw [Nat.cast_add,Nat.cast_ofNat,ha]
    ring
  have h : p^k ∣ a*(a+2) := by
    rw [← ZMod.natCast_eq_zero_iff,Nat.cast_mul,ha,hb]
    calc
      _ = x^2-1 := by ring
      _ = 0 := by rw [hx,sub_self]
  rcases square_divisibility hp h with h' | h'
  · rw [← ZMod.natCast_eq_zero_iff,Nat.cast_mul,Nat.cast_ofNat,ha] at h'
    exact Or.inl h'
  · rw [← ZMod.natCast_eq_zero_iff,Nat.cast_mul,Nat.cast_ofNat,hb] at h'
    exact Or.inr h'

private theorem zero_of_double_odd {p k : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) [NeZero (p^k)]
    {y : ZMod (p^k)} (hy : 2*y = 0) : y = 0 := by
  have hc : p.Coprime 2 := hp.coprime_iff_not_dvd.mpr
    (fun h => hp2 ((Nat.dvd_prime_two_le Nat.prime_two hp.two_le).mp h))
  have hd : p^k ∣ 2*y.val := by
    rw [← ZMod.natCast_eq_zero_iff,Nat.cast_mul,Nat.cast_ofNat,ZMod.natCast_zmod_val]
    exact hy
  have he := (hc.pow_left k).dvd_of_dvd_mul_left hd
  rwa [← ZMod.natCast_eq_zero_iff,ZMod.natCast_zmod_val] at he

private theorem zero_of_double {N : ℕ} [NeZero N] {y : ZMod N} (hy : 2*y = 0) :
    y = 0 ∨ y = ((N/2:ℕ) : ZMod N) := by
  have hd : N ∣ 2*y.val := by
    rw [← ZMod.natCast_eq_zero_iff,Nat.cast_mul,Nat.cast_ofNat,ZMod.natCast_zmod_val]
    exact hy
  obtain ⟨j,hj⟩ := hd
  have ht : j < 2 := Nat.lt_of_mul_lt_mul_left (by rw [← hj];have := y.val_lt;omega : N*j < N*2)
  rcases show j = 0 ∨ j = 1 by omega with h | h
  · have hz : y.val = 0 := by rw [h,mul_zero] at hj;omega
    exact Or.inl (by rw [← ZMod.natCast_zmod_val y,hz,Nat.cast_zero])
  · have he : y.val = N/2 := by rw [h,mul_one] at hj;omega
    exact Or.inr (by rw [← he,ZMod.natCast_zmod_val])

theorem nroot_odd {p k : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) [NeZero (p^k)] :
    nroot (p^k) ≤ 2 := by
  let S : Finset (ZMod (p^k)) := {1,-1}
  have hs : S.card ≤ 2 := by
    simpa using Finset.card_insert_le (1 : ZMod (p^k)) { -1 }
  apply le_trans _ hs
  apply Finset.card_le_card
  intro x hx
  have h := square_doubled hp (Finset.mem_filter.mp hx).2
  simp only [S,Finset.mem_insert,Finset.mem_singleton]
  rcases h with h | h
  · exact Or.inl (sub_eq_zero.mp (zero_of_double_odd hp hp2 h))
  · exact Or.inr (eq_neg_of_add_eq_zero_left (zero_of_double_odd hp hp2 h))

theorem nroot_two (k : ℕ) : nroot (2^k) ≤ 4 := by
  let t : ZMod (2^k) := ((2^k/2:ℕ) : ZMod (2^k))
  let S : Finset (ZMod (2^k)) := {1,t+1,-1,t-1}
  have hs : S.card ≤ 4 := by
    apply (Finset.card_insert_le _ _).trans
    apply Nat.succ_le_succ
    apply (Finset.card_insert_le _ _).trans
    apply Nat.succ_le_succ
    simpa using Finset.card_insert_le (-1 : ZMod (2^k)) {t-1}
  apply le_trans _ hs
  apply Finset.card_le_card
  intro x hx
  have h := square_doubled Nat.prime_two (Finset.mem_filter.mp hx).2
  simp only [S,Finset.mem_insert,Finset.mem_singleton]
  rcases h with h | h
  · rcases zero_of_double h with h | h
    · exact Or.inl (sub_eq_zero.mp h)
    · exact Or.inr (Or.inl (sub_eq_iff_eq_add.mp h))
  · rcases zero_of_double h with h | h
    · exact Or.inr (Or.inr (Or.inl (eq_neg_of_add_eq_zero_left h)))
    · exact Or.inr (Or.inr (Or.inr (eq_sub_iff_add_eq.mpr h)))

end OddBudget

open Finset
noncomputable section
namespace OddBudget

def cap (p : ℕ) : ℝ :=
  if p = 2 then 512 else if p = 3 then 27 else if p = 5 then 8 else
  if p = 7 then 5 else if p = 11 then 3 else if p = 13 then 2 else
  if p = 17 then 5/4 else if p = 19 then 5/4 else 1

lemma cap_ge_one (p : ℕ) : 1 ≤ cap p := by
  unfold cap
  split_ifs <;> norm_num

lemma cap_nonneg (p : ℕ) : 0 ≤ cap p := zero_le_one.trans (cap_ge_one p)

lemma cap_total (s : Finset ℕ) : (∏ p ∈ s, cap p) ≤ (48:ℝ)^4 := by
  let T : Finset ℕ := {2,3,5,7,11,13,17,19}
  have h : ∏ p ∈ s ∩ T, cap p = ∏ p ∈ s, cap p := by
    apply prod_subset (inter_subset_left)
    intro p hp hnot
    have ht : p ∉ T := fun h => hnot (mem_inter.mpr ⟨hp,h⟩)
    simp only [T,mem_insert,mem_singleton,not_or] at ht
    unfold cap
    split_ifs <;> first | rfl | tauto
  rw [← h]
  refine (prod_le_prod_of_subset_of_one_le₀ (inter_subset_right (s₁:=s) (s₂:=T))
    (fun i _ => cap_nonneg i) (fun i _ _ => cap_ge_one i)).trans ?_
  norm_num [T,prod_insert,cap]

lemma odd_prime_cost (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) :
    (2:ℝ)^4 * (p:ℝ)^3 ≤ cap p * ((p:ℝ) - 1)^4 := by
  by_cases hb : p ≤ 22
  · interval_cases p <;> norm_num [cap] at *
  have hg : (23:ℝ) ≤ p := by exact_mod_cast (show 23 ≤ p by omega)
  have hx : (0:ℝ) ≤ p := Nat.cast_nonneg _
  have ha : (p:ℝ) ≤ 23/22*((p:ℝ)-1) := by linarith
  calc
    _ ≤ (2:ℝ)^4 * (23/22 * ((p:ℝ) - 1))^3 := by gcongr
    _ = ((2:ℝ)^4 * (23/22)^3) * ((p:ℝ)-1)^3 := by ring
    _ ≤ ((p:ℝ)-1)*((p:ℝ)-1)^3 := mul_le_mul_of_nonneg_right (by linarith)
      (pow_nonneg (by linarith) _)
    _ = 1 * ((p:ℝ)-1)^4 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (cap_ge_one p) (by positivity)

end OddBudget
end

open Finset
namespace OddBudget

lemma odd_power_bound (p k : ℕ) (hp : p.Prime) (h2 : p ≠ 2) [NeZero (p^(k+1))]
    (h : nroot (p^(k+1)) ≤ 2) :
    (nroot (p^(k+1)):ℝ)^4 * ((p^(k+1):ℕ):ℝ)^3 ≤
      cap p * ((p^(k+1)).totient:ℝ)^4 := by
  have hp1 := hp.one_lt.le
  have hk : (1:ℝ) ≤ (p:ℝ)^k := one_le_pow₀ (by exact_mod_cast hp1)
  have hr : (nroot (p^(k+1)):ℝ) ≤ 2 := by exact_mod_cast h
  rw [Nat.totient_prime_pow_succ hp,Nat.cast_mul,Nat.cast_sub hp1,Nat.cast_one,
    Nat.cast_pow,Nat.cast_pow,pow_succ (p:ℝ) k]
  calc
    _ ≤ (2:ℝ)^4 * ((p:ℝ)^k*p)^3 := by gcongr
    _ = (2^4 * (p:ℝ)^3) * ((p:ℝ)^k)^3 := by ring
    _ ≤ (cap p * ((p:ℝ)-1)^4) * ((p:ℝ)^k)^4 := by
      exact mul_le_mul (odd_prime_cost p hp h2) (pow_le_pow_right₀ hk (by decide))
        (by positivity) (mul_nonneg (cap_nonneg _) (by positivity))
    _ = _ := by ring

lemma two_power_bound (k : ℕ) (h : nroot (2^(k+1)) ≤ 4) :
    (nroot (2^(k+1)):ℝ)^4 * ((2^(k+1):ℕ):ℝ)^3 ≤
      cap 2 * ((2^(k+1)).totient:ℝ)^4 := by
  have hcap : cap 2 = 512 := by norm_num [cap]
  rw [hcap]
  by_cases hk : k < 2
  · have h1 : (nroot (2^(k+1)):ℝ) ≤ ((2^(k+1)).totient:ℝ) := by
      exact_mod_cast nroot_le_phi (2^(k+1))
    have h2 : ((2^(k+1):ℕ):ℝ)^3 ≤ 512 := by interval_cases k <;> norm_num
    rw [mul_comm (512:ℝ)]
    exact mul_le_mul (pow_le_pow_left₀ (by positivity) h1 _) h2 (by positivity) (by positivity)
  have h4 : (4:ℝ) ≤ 2^k := by
    exact (by norm_num : (4:ℝ) ≤ 2^2).trans <| pow_le_pow_right₀ (show (1:ℝ) ≤ 2 by norm_num) (show 2 ≤ k by omega)
  have hr : (nroot (2^(k+1)):ℝ) ≤ 4 := by exact_mod_cast h
  rw [Nat.totient_prime_pow_succ Nat.prime_two, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow]
  norm_num only [Nat.cast_ofNat,show (2:ℕ)-1 = 1 by decide,Nat.cast_one,mul_one]
  rw [pow_succ (2:ℝ) k]
  calc
    _ ≤ (4:ℝ)^4 * (2^k*2)^3 := by gcongr
    _ = 512 * (4 * ((2:ℝ)^k)^3) := by ring
    _ ≤ 512 * (2^k * ((2:ℝ)^k)^3) := by gcongr
    _ = _ := by ring

lemma root_bound
    (N : ℕ) [hN : NeZero N] :
    (nroot N:ℝ)^4 * (N:ℝ)^3 ≤ (48:ℝ)^4 * (N.totient:ℝ)^4 := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (cap_total N.primeFactors)
    (by positivity : (0:ℝ) ≤ (N.totient:ℝ)^4))
  revert hN
  induction N using Nat.recOnPosPrimePosCoprime with
  | zero => intro h0; exact (h0.out rfl).elim
  | one =>
    intro _
    have h := nroot_le_phi 1
    rw [Nat.totient_one] at h
    simpa only [Nat.cast_one,Nat.primeFactors_one,prod_empty,Nat.totient_one,
      one_pow,mul_one] using pow_le_one₀ (by positivity : (0:ℝ) ≤ nroot 1) (by exact_mod_cast h) (n:=4)
  | prime_pow p n hp hpos =>
    intro hpn
    rw [Nat.primeFactors_prime_pow hpos.ne' hp,prod_singleton]
    cases n with
    | zero => omega
    | succ k =>
      by_cases h : p = 2
      · subst p; exact two_power_bound k (nroot_two (k+1))
      · exact odd_power_bound p k hp h (nroot_odd hp h)
  | coprime a b ha hb hcop ia ib =>
    intro _
    let : NeZero a := ⟨by omega⟩
    let : NeZero b := ⟨by omega⟩
    rw [nroot_mul hcop,Nat.primeFactors_mul (by omega) (by omega),
      prod_union hcop.disjoint_primeFactors,Nat.totient_mul hcop]
    push_cast
    rw [mul_pow,mul_pow,mul_pow,mul_mul_mul_comm,
      mul_mul_mul_comm (∏ p ∈ a.primeFactors, cap p)]
    exact mul_le_mul ia ib (by positivity) (mul_nonneg (prod_nonneg (fun p _ => cap_nonneg p))
      (by positivity))

end OddBudget
end

open scoped Classical
namespace OddBudget

theorem real_count_double (N : ℕ) [NeZero N] :
    2 * (Finset.univ.filter (fun χ : DirichletCharacter ℂ N =>
      (∀ u : ZMod N, (χ u).im = 0) ∧ χ (-1 : ZMod N) = -1)).card ≤
    (Finset.univ.filter (fun x : ZMod N => x ^ 2 = 1)).card := by
  let S := Finset.univ.filter (fun χ : DirichletCharacter ℂ N =>
      (∀ u : ZMod N, (χ u).im = 0) ∧ χ (-1 : ZMod N) = -1)
  have hs (χ : DirichletCharacter ℂ N) (hχ : χ ∈ S) : χ ^ 2 = 1 := by
    have hr := (Finset.mem_filter.mp hχ).2.1
    have hinv : χ⁻¹ = χ := by
      ext u
      rw [← MulChar.star_apply']
      apply Complex.ext
      · simp
      · simp [hr]
    rw [sq]
    exact (congrArg (fun ψ => χ * ψ) hinv.symm).trans (mul_inv_cancel χ)
  change 2 * S.card ≤ _
  by_cases hn : S.Nonempty
  · obtain ⟨ρ,hρ⟩ := hn
    let T := S.image (fun χ => ρ * χ)
    have hc : T.card = S.card := Finset.card_image_of_injective _ (fun _ _ h => mul_left_cancel h)
    have hdis : Disjoint S T := by
      rw [Finset.disjoint_left]
      intro χ hχ hT
      obtain ⟨ψ,hψ,rfl⟩ := Finset.mem_image.mp hT
      have h := (Finset.mem_filter.mp hχ).2.2
      rw [MulChar.mul_apply,(Finset.mem_filter.mp hρ).2.2,(Finset.mem_filter.mp hψ).2.2] at h
      norm_num at h
    have hcard : (S ∪ T).card = 2 * S.card := by
      rw [Finset.card_union_of_disjoint hdis,hc,two_mul]
    rw [← hcard]
    obtain ⟨e⟩ := DirichletCharacter.mulEquiv_units ℂ N
    refine Finset.card_le_card_of_injOn (fun χ => (e χ : ZMod N)) ?_ ?_
    · intro χ hχ
      have hsq : χ ^ 2 = 1 := by
        rcases Finset.mem_union.mp hχ with h | h
        · exact hs χ h
        obtain ⟨ψ,hψ,rfl⟩ := Finset.mem_image.mp h
        rw [mul_pow,hs _ hρ,hs _ hψ,one_mul]
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _,?_⟩
      rw [←Units.val_pow_eq_pow_val,←map_pow,hsq,map_one,Units.val_one]
    · intro χ _ ψ _ h
      exact e.injective (Units.ext h)
  · rw [Finset.not_nonempty_iff_eq_empty.mp hn,Finset.card_empty,mul_zero]
    exact Nat.zero_le _

end OddBudget

open scoped Classical
namespace OddBudget

private lemma log_bound_refined {y x : ℝ} (hy : 625000000000 ≤ y)
    (hx : 1 ≤ x) (he : x ^ 8 = y / 625000000000) :
    Real.log y ≤ 28 * x := by
  have hb : Real.log 625000000000 ≤ 28 := by
    refine (Real.log_le_log (by norm_num : (0 : ℝ) < 625000000000)
      (show (625000000000 : ℝ) ≤ 2 ^ 40 by norm_num)).trans ?_
    rw [Real.log_pow]
    norm_num
    linarith [Real.log_two_lt_d9]
  have hs := congrArg Real.log he
  rw [Real.log_pow, Real.log_div (by linarith : y ≠ 0) (by norm_num)] at hs
  norm_num at hs
  linarith [Real.log_le_sub_one_of_pos (by linarith : 0 < x)]

theorem finish_six {N : ℕ} (hN : 625001627654 ≤ N) {m f : ℝ} (hm : 0 ≤ m) (hf : 0 < f)
    (hb : m ^ 4 * (N:ℝ)^3 ≤ 48^4 * f^4) :
    (1/f) * (m * (6 * Real.log N)^2) ≤ (1/512:ℝ) := by
  have hn : (625000000000 : ℝ) ≤ N := by
    exact_mod_cast (show 625000000000 ≤ N by omega)
  let x := ((N:ℝ) / 625000000000) ^ ((8:ℕ) : ℝ)⁻¹
  have hratio : (1:ℝ) ≤ N / 625000000000 :=
    (one_le_div (by norm_num)).mpr hn
  have hx : 1 ≤ x := Real.one_le_rpow hratio (by positivity)
  have he : x ^ 8 = (N:ℝ) / 625000000000 :=
    Real.rpow_inv_natCast_pow (by positivity) (by norm_num)
  have hl := log_bound_refined hn hx he
  have hl0 : 0 ≤ Real.log N := Real.log_nonneg (by linarith)
  have hb' : m ^ 4 * (N:ℝ) * 625000000000 ^ 2 ≤ 48 ^ 4 * f ^ 4 := by
    refine le_trans ?_ hb
    rw [show m^4 * (N:ℝ)^3 = m^4 * (N:ℝ) * (N:ℝ)^2 by ring]
    gcongr
  let c : ℝ := (512 * 168 ^ 2) ^ 4 / 625000000000 ^ 3
  have hc : 0 ≤ c := by unfold c; positivity
  have hc' : c * 48 ^ 4 ≤ 1 := by unfold c; norm_num
  rw [div_mul_eq_mul_div, div_le_div_iff₀ hf (by norm_num), one_mul f]
  apply (pow_le_pow_iff_left₀ (by positivity) hf.le (by decide : (4:ℕ) ≠ 0)).mp
  calc
    _ ≤ (1 * (m * (6 * (28 * x)) ^ 2) * 512) ^ 4 := by gcongr
    _ = c * (m ^ 4 * (N:ℝ) * 625000000000 ^ 2) := by
      unfold c
      rw [show (N:ℝ) = x ^ 8 * 625000000000 by rw [he]; ring]
      ring
    _ ≤ c * (48 ^ 4 * f ^ 4) := mul_le_mul_of_nonneg_left hb' hc
    _ ≤ f ^ 4 := by rw [← mul_assoc]; exact mul_le_of_le_one_left (by positivity) hc'

noncomputable def family (N : ℕ) [NeZero N] :=
    Finset.univ.filter (fun χ : DirichletCharacter ℂ N =>
      (∀ u : ZMod N, (χ u).im = 0) ∧ χ (-1 : ZMod N) = -1)

theorem sharp_six {N : ℕ} [NeZero N] (hN : 625001627654 ≤ N) :
    (2/(N.totient : ℝ)) * ((family N).card * (6*Real.log N)^2) ≤ (1/512 : ℝ) := by
  have hR : 2 * ((family N).card : ℝ) ≤ nroot N := by
    exact_mod_cast (show 2 * (family N).card ≤ nroot N from real_count_double N)
  have hf : (0:ℝ) < N.totient := by
    exact_mod_cast Nat.totient_pos.mpr (show 0 < N by omega)
  have h := finish_six hN (show 0 ≤ 2 *((family N).card : ℝ) by positivity) hf
    (le_trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hR 4)
    (by positivity)) (root_bound N))
  convert h using 1
  ring

end OddBudget

open scoped Classical

/- This bound holds for every subfamily of the indicated real odd characters,
without a sign restriction or an assumption on vanishing at the centre. -/
theorem energy {N : ℕ} [NeZero N] (hN : 625001627654 ≤ N)
    (hg : FixedTransfer.LocalGRH N)
    (P : DirichletCharacter ℂ N → Prop) [DecidablePred P]
    (hP : ∀ χ, P χ → χ ∈ OddBudget.family N ∧ 64 < χ.conductor) :
    (2 / (N.totient : ℝ)) * ∑ χ : DirichletCharacter ℂ N,
      (if P χ then (RealOddResponse.smoothPrime N χ.primitiveCharacter).re ^ 2 else 0) ≤
        (1 / 1728 : ℝ) := by
  let A := Finset.univ.filter P
  have hs : A ⊆ OddBudget.family N :=
    fun χ hχ => (hP χ (Finset.mem_filter.mp hχ).2).1
  have hm (χ : DirichletCharacter ℂ N) (hχ : χ ∈ A) :
      (RealOddResponse.smoothPrime N χ.primitiveCharacter).re ^ 2 ≤
        (13 / 4 * Real.log N) ^ 2 := by
    obtain ⟨ha,hd⟩ := hP χ (Finset.mem_filter.mp hχ).2
    have ho := (Finset.mem_filter.mp ha).2.2
    have h := RealOddResponse.character_bound hN hg χ ho hd
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) ((Complex.abs_re_le_norm _).trans h) 2
  rw [← Finset.sum_filter]
  calc
    _ ≤ (2 / (N.totient : ℝ)) *
        ∑ _χ ∈ OddBudget.family N, (13 / 4 * Real.log N) ^ 2 := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      refine le_trans (Finset.sum_le_sum hm) ?_
      exact Finset.sum_le_sum_of_subset_of_nonneg hs fun _ _ _ => sq_nonneg _
    _ = (169 / 576) * ((2/(N.totient : ℝ)) *
          ((OddBudget.family N).card * (6*Real.log N)^2)) := by
      rw [Finset.sum_const, nsmul_eq_mul]
      ring
    _ ≤ (169 / 576) * (1 / 512) :=
      mul_le_mul_of_nonneg_left (OddBudget.sharp_six hN) (by norm_num)
    _ ≤ _ := by norm_num

end SmoothTail

theorem Conjectures.Goldbach.AlpogeSmoothRealNegativePrimeTail : (by
  classical
  exact
    let localGRH : ℕ → Prop := fun N =>
      ∀ (d : ℕ) (_ : NeZero d), d ∣ N → ∀ χ : DirichletCharacter ℂ d, χ.IsPrimitive →
        ∀ z : ℂ, 0 < z.re → z.re < 1 → χ.LFunction z = 0 → z.re = 1/2
    let window : ℝ → ℝ := fun u =>
      Real.smoothTransition (16*(u-3/8)) * Real.smoothTransition (16*(5/8-u))
    ∀ N : ℕ, 625001627654 ≤ N → Even N → localGRH N →
      ∀ inst : NeZero N,
        letI : NeZero N := inst
        let primitivePrime : DirichletCharacter ℂ N → ℂ := fun χ =>
          (1/Real.sqrt (N : ℝ)) * ∑ n ∈ Finset.Icc 1 N,
            (ArithmeticFunction.vonMangoldt n : ℂ) *
              χ.primitiveCharacter (n : ZMod χ.conductor) * (window ((n : ℝ)/N) : ℂ)
        let realValued : DirichletCharacter ℂ N → Prop := fun χ =>
          ∀ u : ZMod N, (χ u).im = 0
        let T : ℝ := (2/(N.totient : ℝ)) * ∑ χ : DirichletCharacter ℂ N,
          if realValued χ ∧ χ (-1 : ZMod N) = -1 ∧ 64 < χ.conductor ∧ χ.LFunction (1/2 : ℂ) = 0 ∧
            (primitivePrime χ).re < -1/8 then
            (primitivePrime χ).re^2
          else 0
        T ≤ (1/512 : ℝ)) := by
  classical
  dsimp only
  intro N hN _ hg inst
  let : NeZero N := inst
  let P : DirichletCharacter ℂ N → Prop := fun χ =>
    (∀ u : ZMod N, (χ u).im = 0) ∧ χ (-1 : ZMod N) = -1 ∧ 64 < χ.conductor ∧
    χ.LFunction (1/2 : ℂ) = 0 ∧
    (SmoothTail.RealOddResponse.smoothPrime N χ.primitiveCharacter).re < -1/8
  have hP : ∀ χ, P χ → χ ∈ SmoothTail.OddBudget.family N ∧ 64 < χ.conductor := by
    intro χ hχ
    exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ χ, hχ.1, hχ.2.1⟩, hχ.2.2.1⟩
  exact (SmoothTail.energy hN hg P hP).trans (by norm_num)
