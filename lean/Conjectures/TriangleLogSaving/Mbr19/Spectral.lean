import Conjectures.TriangleLogSaving.Mbr19.Logs
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
namespace MBar
open MeasureTheory Real MBarLog
noncomputable section

def w (u : ℝ) : ℝ := 30*(u-1)^2*(2-u)^2
def dw (u : ℝ) : ℝ := 60*(u-1)*(2-u)^2 - 60*(u-1)^2*(2-u)
def ddw (u : ℝ) : ℝ := 60*(2-u)^2 - 240*(u-1)*(2-u) + 60*(u-1)^2
def transform (f : ℝ → ℝ) (a : ℝ) := ∫ t in (1:ℝ)..2, (f t:ℂ)*wave a t
def F := transform w

theorem w_cont : Continuous w := by unfold w; fun_prop
theorem w_nn (u : ℝ) : 0 ≤ w u := by unfold w; positivity
theorem w1 : w 1 = 0 := by norm_num [w]
theorem w2 : w 2 = 0 := by norm_num [w]
theorem w_deriv (u : ℝ) : HasDerivAt w (dw u) u := by
  unfold w dw
  convert (((((hasDerivAt_id' u).sub_const 1).pow 2).const_mul 30).mul
    (((hasDerivAt_id' u).const_sub 2).pow 2)) using 1
  simp only [Pi.pow_apply]
  ring
theorem dw_deriv (u : ℝ) : HasDerivAt dw (ddw u) u := by
  have h1 := (hasDerivAt_id' u).sub_const 1
  have h2 := (hasDerivAt_id' u).const_sub 2
  unfold dw ddw
  convert (((h1.const_mul 60).mul (h2.pow 2)).sub (((h1.pow 2).const_mul 60).mul h2)) using 1
  simp only [Pi.pow_apply]
  ring

theorem unit_poly {u : ℝ} (hu : u ∈ Set.Icc (1:ℝ) 2) :
    |u-1| ≤ 1 ∧ |2-u| ≤ 1 :=
  ⟨abs_le.mpr (by constructor <;> linarith [hu.1,hu.2]),
   abs_le.mpr (by constructor <;> linarith [hu.1,hu.2])⟩

theorem w_upper {u : ℝ} (hu : u ∈ Set.Icc (1:ℝ) 2) : w u ≤ 30 := by
  obtain ⟨h1,h2⟩ := unit_poly hu
  rw [←abs_of_nonneg (w_nn u),w,abs_mul,abs_mul,abs_pow,abs_pow,abs_of_pos
    (by norm_num : (0:ℝ)<30)]
  exact le_trans (by gcongr : (30:ℝ)*|u-1|^2*|2-u|^2 ≤ 30*1^2*1^2) (by norm_num)

theorem ddw_abs {u : ℝ} (hu : u ∈ Set.Icc (1:ℝ) 2) : |ddw u| ≤ 360 := by
  obtain ⟨h1,h2⟩ := unit_poly hu
  unfold ddw
  apply (abs_add_le _ _).trans
  apply (add_le_add (abs_sub _ _) le_rfl).trans
  simp only [abs_mul,abs_pow,abs_of_pos (by norm_num : (0:ℝ)<60),
    abs_of_pos (by norm_num : (0:ℝ)<240)]
  apply le_trans (b:=(60:ℝ)*1^2+240*1*1+60*1^2)
  · gcongr
  · norm_num

theorem w_lip {u v : ℝ} (hu : u ∈ Set.Icc (1:ℝ) 2) (hv : v ∈ Set.Icc (1:ℝ) 2) :
    |w u - w v| ≤ 120*|u-v| := by
  have hfac : w u-w v = 30*(u-v)*(3-u-v)*((u-1)*(2-u)+(v-1)*(2-v)) := by
    unfold w;ring
  obtain ⟨h1,h2⟩ := unit_poly hu
  obtain ⟨h3,h4⟩ := unit_poly hv
  have hd : |3-u-v| ≤ 1 := abs_le.mpr (by constructor <;> linarith [hu.1,hu.2,hv.1,hv.2])
  have he : |(u-1)*(2-u)+(v-1)*(2-v)| ≤ 2 := by
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_mul]
    exact (add_le_add (mul_le_mul h1 h2 (abs_nonneg _) (by norm_num))
      (mul_le_mul h3 h4 (abs_nonneg _) (by norm_num))).trans_eq (by norm_num)
  rw [hfac,abs_mul,abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<30)]
  apply le_trans (b:=(30:ℝ)*|u-v| *1*2)
  · gcongr
  · linarith [abs_nonneg (u-v)]

theorem w_integral : (∫ t in (1:ℝ)..2, w t) = 1 := by
  let W (t : ℝ) := 10*(t-1)^3-15*(t-1)^4+6*(t-1)^5
  have hh (t : ℝ) : HasDerivAt W (w t) t := by
    have h := (hasDerivAt_id' t).sub_const 1
    unfold W w
    convert ((((h.pow 3).const_mul 10).sub ((h.pow 4).const_mul 15)).add
      ((h.pow 5).const_mul 6)) using 1
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hh t)
    (w_cont.intervalIntegrable _ _)]
  norm_num [W]

theorem wave_cont (a : ℝ) : Continuous (wave a) := by unfold wave;fun_prop

theorem wave_deriv (a t : ℝ) : HasDerivAt (wave a) (wave a t * cz a) t := by
  have h : HasDerivAt (fun y : ℝ => (((a*y:ℝ):ℂ)*Complex.I)) (cz a) t := by
    simpa [cz] using (((hasDerivAt_id' t).const_mul a).ofReal_comp.mul_const Complex.I)
  exact h.cexp

theorem transform_deriv {f g : ℝ → ℝ} (hf : ∀ t, HasDerivAt f (g t) t)
    (hg : Continuous g) (ha : f 1 = 0) (hb : f 2 = 0) (a : ℝ) :
    transform f a * cz a = -transform g a := by
  have h := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a:=1) (b:=2)
    (u:=fun t => (f t:ℂ)) (u':=fun t => (g t:ℂ)) (v:=wave a) (v':=fun t => wave a t*cz a)
    (fun t _ => (hf t).ofReal_comp) (fun t _ => wave_deriv a t)
    ((Complex.continuous_ofReal.comp hg).intervalIntegrable _ _)
    (((wave_cont a).mul continuous_const).intervalIntegrable _ _)
  simp only [←mul_assoc,intervalIntegral.integral_mul_const,hb,ha,
    Complex.ofReal_zero,zero_mul,sub_zero,zero_sub] at h
  exact h

theorem F_decay (a : ℝ) : ‖F a‖ * a^2 ≤ 360 := by
  have h : F a * cz a * cz a = transform ddw a := by
    rw [F,transform_deriv w_deriv (by unfold dw;fun_prop) w1 w2,neg_mul,
      transform_deriv dw_deriv (by unfold ddw;fun_prop) (by norm_num [dw])
       (by norm_num [dw]),neg_neg]
  have hb : ‖transform ddw a‖ ≤ 360 := by
    have hh (u : ℝ) (hu : u ∈ Set.uIoc (1:ℝ) 2) : ‖(ddw u:ℂ)*wave a u‖ ≤ 360 := by
      rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,wave_norm,mul_one]
      rw [Set.uIoc_of_le (by norm_num : (1:ℝ) ≤ 2)] at hu
      exact ddw_abs ⟨hu.1.le,hu.2⟩
    exact (intervalIntegral.norm_integral_le_of_norm_le_const hh).trans_eq (by norm_num)
  rw [←h,norm_mul,norm_mul,cz,norm_mul,Complex.norm_I,mul_one,
    Complex.norm_real,Real.norm_eq_abs,mul_assoc,←sq,sq_abs] at hb
  exact hb

end
end MBar

namespace MBar
open MeasureTheory Real MBarLog
noncomputable section

theorem wave_lip (x y : ℝ) : ‖wave x 1 - wave y 1‖ ≤ |x-y| := by
  have h : wave x 1-wave y 1 = (wave (x-y) 1 - 1)*wave y 1 := by
    rw [sub_mul,one_mul]
    unfold wave
    rw [←Complex.exp_add]
    push_cast;ring_nf
  rw [h,norm_mul,wave_norm,mul_one,wave,mul_one,mul_comm _ Complex.I]
  exact Real.norm_exp_I_mul_ofReal_sub_one_le

theorem wave_mul (x y : ℝ) : wave x y = wave (x*y) 1 := by simp [wave]

theorem wave_swap (x y : ℝ) : wave x y = wave y x := by rw [wave_mul,mul_comm,←wave_mul]

theorem wave_add (x y s : ℝ) : wave (x+y) s = wave x s*wave y s := by
  simp [wave,add_mul,Complex.exp_add]

theorem F_bound {f : ℝ → ℂ} {C : ℝ} (h : ∀ u ∈ Set.Icc (1:ℝ) 2, ‖f u‖ ≤ C) :
    ‖∫ u in (1:ℝ)..2, (w u:ℂ)*f u‖ ≤ C := by
  have hm (u : ℝ) (hu : u ∈ Set.Ioc (1:ℝ) 2) :
      ‖(w u:ℂ)*f u‖ ≤ w u*C := by
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (w_nn _)]
    exact mul_le_mul_of_nonneg_left (h u ⟨hu.1.le,hu.2⟩) (w_nn _)
  have hh := intervalIntegral.norm_integral_le_of_norm_le (μ:=volume) (by norm_num : (1:ℝ)≤2)
    (Filter.Eventually.of_forall hm) ((w_cont.mul continuous_const).intervalIntegrable _ _)
  simpa only [intervalIntegral.integral_mul_const,w_integral,one_mul] using hh

theorem F_unit (a : ℝ) : ‖F a‖ ≤ 1 :=
  F_bound (fun u _ => (wave_norm a u).le)

theorem F_0 : F 0 = 1 := by
  unfold F transform
  simp only [wave,zero_mul,Complex.ofReal_zero,Complex.exp_zero,mul_one,
    intervalIntegral.integral_ofReal, w_integral,Complex.ofReal_one]

theorem F_diff (a b : ℝ) : ‖F a-F b‖ ≤ 2*|a-b| := by
  have hi (c : ℝ) : IntervalIntegrable (fun t => (w t:ℂ)*wave c t) volume 1 2 :=
    ((Complex.continuous_ofReal.comp w_cont).mul (wave_cont c)).intervalIntegrable _ _
  unfold F transform
  rw [←intervalIntegral.integral_sub (hi a) (hi b)]
  simp_rw [←mul_sub]
  apply F_bound
  intro u hu
  rw [wave_mul a,wave_mul b]
  apply (wave_lip _ _).trans
  rw [←sub_mul,abs_mul,mul_comm,abs_of_nonneg (by linarith [hu.1] : 0≤u)]
  exact mul_le_mul_of_nonneg_right hu.2 (abs_nonneg _)

theorem F_cont : Continuous F := by
  apply LipschitzWith.continuous (K:=2)
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [dist_eq_norm,Real.dist_eq]
  simpa using F_diff x y

theorem F_lower {a : ℝ} (ha : |a| ≤ 1) : 1/2 ≤ ‖F a‖ := by
  let c := wave a (3/2)
  have hi : IntervalIntegrable (fun t => (w t:ℂ)*wave a t) volume 1 2 :=
    ((Complex.continuous_ofReal.comp w_cont).mul (wave_cont a)).intervalIntegrable _ _
  have hk : IntervalIntegrable (fun t => (w t:ℂ)*c) volume 1 2 :=
    ((Complex.continuous_ofReal.comp w_cont).mul continuous_const).intervalIntegrable _ _
  have he : ‖F a-c‖ ≤ 1/2 := by
    have hc : c = ∫ t in (1:ℝ)..2, (w t:ℂ)*c := by
      rw [intervalIntegral.integral_mul_const,intervalIntegral.integral_ofReal,
        w_integral,Complex.ofReal_one,one_mul]
    rw [F,transform,hc,←intervalIntegral.integral_sub hi hk]
    simp_rw [←mul_sub]
    apply F_bound
    intro u hu
    unfold c
    rw [wave_mul a u,wave_mul a (3/2)]
    apply (wave_lip _ _).trans
    rw [←mul_sub,abs_mul]
    exact (mul_le_mul ha (show |u-3/(2:ℝ)| ≤ 1/2 from abs_le.mpr (by constructor <;> linarith [hu.1,hu.2]))
      (abs_nonneg _) (by norm_num)).trans_eq (by ring)
  have h := abs_norm_sub_norm_le (F a) c
  rw [show ‖c‖=1 from wave_norm _ _] at h
  linarith [(abs_le.mp (h.trans he)).1]

end
end MBar

namespace MBar
open Real MeasureTheory MBarLog Set
noncomputable section

def cutw (X y : ℝ) : ℝ := if y ∈ Icc X (2*X) then w (y/X) else 0

theorem scaled {X t : ℝ} (hx : 0 < X) (ht : t ∈ Icc X (2*X)) : t/X ∈ Icc (1:ℝ) 2 :=
  ⟨(le_div_iff₀ hx).mpr (by simpa using ht.1), (div_le_iff₀ hx).mpr ht.2⟩

theorem cutw_nn (X y : ℝ) : 0 ≤ cutw X y := by
  unfold cutw
  split
  · exact w_nn _
  · exact le_rfl

theorem cutw_lip {X : ℝ} (hx : 0 < X) {t : ℝ} (ht : t ∈ Icc X (2*X)) (y : ℝ) :
    |w (t/X)-cutw X y| ≤ (120/X)*|t-y| := by
  have hh (z : ℝ) (hz : z ∈ Icc X (2*X)) : |w (t/X)-w (z/X)| ≤ 120/X*|t-z| := by
    apply (w_lip (scaled hx ht) (scaled hx hz)).trans_eq
    rw [←sub_div,abs_div,abs_of_pos hx]
    ring
  unfold cutw
  split
  · exact hh _ ‹_›
  next h =>
    rcases lt_or_ge y X with h1|h1
    · have h2 := hh X ⟨le_rfl,by linarith⟩
      rw [div_self hx.ne',w1,abs_of_nonneg (sub_nonneg.mpr ht.1)] at h2
      exact h2.trans (mul_le_mul_of_nonneg_left (le_trans (by linarith) (le_abs_self _))
        (by positivity))
    · have h2 := hh (2*X) ⟨by linarith,le_rfl⟩
      have h3 : 2*X < y := lt_of_not_ge (fun h4 => h ⟨h1,h4⟩)
      rw [mul_div_cancel_right₀ _ hx.ne',w2,abs_of_nonpos (sub_nonpos.mpr ht.2)] at h2
      exact h2.trans (mul_le_mul_of_nonneg_left (le_trans (by linarith) (neg_le_abs _))
        (by positivity))

theorem pulse_integral (X y : ℝ) :
    (∫ s in X..2*X, pulse y s) = 2*(arctan (2*X-y)+arctan (y-X)) := by
  have hd (s : ℝ) : HasDerivAt (fun t => 2*arctan (t-y)) (pulse y s) s := by
    have hh := ((Real.hasDerivAt_arctan (s-y)).comp s
      ((hasDerivAt_id' s).sub_const y)).const_mul 2
    simpa only [Function.comp_def,mul_one,one_mul,pulse,show (y-s)^2=(s-y)^2 by ring,div_eq_mul_inv]
      using hh
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hd s)
    (Continuous.intervalIntegrable (by unfold pulse; fun_prop (disch := intro; positivity)) _ _),
    show X-y = -(y-X) by ring, Real.arctan_neg]
  ring

theorem arctan_err {z b k : ℝ} (hz : 0 ≤ z) (hb : 0 ≤ b) (hk : 0 ≤ k) (hb' : b ≤ k*z) :
    b * |π/2-arctan z| ≤ k := by
  rcases hz.eq_or_lt with h|h
  · rw [←h,mul_zero] at hb'
    rw [le_antisymm hb' hb,zero_mul]; exact hk
  · rw [←arctan_inv_of_pos h,abs_of_nonneg (arctan_nonneg.mpr (by positivity))]
    apply (mul_le_mul hb' (arctan_le_self (inv_nonneg.mpr hz))
      (arctan_nonneg.mpr (by positivity)) (by positivity)).trans_eq
    field_simp

theorem pulse_mass {X : ℝ} (hx : 0 < X) (y : ℝ) :
    |cutw X y * ((∫ s in X..2*X, pulse y s) - 2*π)| ≤ 480/X := by
  by_cases h : y ∈ Icc X (2*X)
  · have h1 := cutw_lip hx (show X ∈ Icc X (2*X) from ⟨le_rfl,by linarith⟩) y
    have h2 := cutw_lip hx (show 2*X ∈ Icc X (2*X) from ⟨by linarith,le_rfl⟩) y
    rw [div_self hx.ne',w1,zero_sub,abs_neg,abs_of_nonneg (cutw_nn _ _),
      abs_of_nonpos (sub_nonpos.mpr h.1),neg_sub] at h1
    rw [mul_div_cancel_right₀ _ hx.ne',w2,zero_sub,abs_neg,abs_of_nonneg (cutw_nn _ _),
      abs_of_nonneg (sub_nonneg.mpr h.2)] at h2
    have ha := arctan_err (sub_nonneg.mpr h.1) (cutw_nn X y) (by positivity) h1
    have hb := arctan_err (sub_nonneg.mpr h.2) (cutw_nn X y) (by positivity) h2
    rw [pulse_integral,abs_mul,abs_of_nonneg (cutw_nn _ _),
      show 2*(arctan (2*X-y)+arctan (y-X))-2*π =
        -(2*((π/2-arctan (y-X))+(π/2-arctan (2*X-y)))) by ring,abs_neg,abs_mul,
        abs_of_pos (by norm_num : (0:ℝ)<2)]
    apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (abs_add_le _ _)
      (by norm_num : (0:ℝ)≤2)) (cutw_nn _ _)).trans
    exact (le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_left (add_le_add ha hb) (by norm_num : (0:ℝ) ≤ 2))).trans_eq (by ring)
  · simp only [cutw,h,ite_false,zero_mul,abs_zero]
    positivity

end
end MBar

namespace MBar
open MeasureTheory Real MBarLog Set
noncomputable section

def dif (y t : ℝ) := (t-y)*pulse y t
def lb (X : ℝ) := log (1+(3*X)^2)

theorem pulse_cont (y : ℝ) : Continuous (pulse y) := by
  unfold pulse; fun_prop (disch := intro; positivity)

theorem dif_cont (y : ℝ) : Continuous (dif y) :=
  (continuous_id.sub continuous_const).mul (pulse_cont y)

theorem dif_integral (a b y : ℝ) :
    (∫ s in a..b, dif y s) = log (1+(b-y)^2)-log (1+(a-y)^2) := by
  have h (t : ℝ) : HasDerivAt (fun s => log (1+(s-y)^2)) (dif y t) t := by
    have hh := ((((hasDerivAt_id' t).sub_const y).pow 2).const_add 1).log
      (by positivity : (1:ℝ)+(t-y)^2 ≠ 0)
    convert hh using 1
    simp only [Pi.pow_apply]
    unfold dif pulse
    rw [show (y-t)^2=(t-y)^2 by ring]
    ring
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => h s)
    ((dif_cont y).intervalIntegrable _ _)

theorem abs_dif_bound {X y : ℝ} (hx : 0 < X) (hy : 0 ≤ y) (hy' : y ≤ 3*X) :
    (∫ s in X..2*X, |dif y s|) ≤ 2*lb X := by
  have hle : X ≤ 2*X := by linarith
  have hlb : 0 ≤ lb X := Real.log_nonneg (by linarith [sq_nonneg (3*X)])
  have hu (s : ℝ) (hs : s ∈ Icc X (2*X)) : log (1+(s-y)^2) ≤ lb X := by
    have ht : |s-y| ≤ 3*X := abs_le.mpr (by constructor <;> linarith [hs.1,hs.2])
    unfold lb
    exact Real.log_le_log (by positivity) (add_le_add le_rfl (by rw [←sq_abs];gcongr))
  have hnn (s : ℝ) : 0 ≤ log (1+(s-y)^2) := Real.log_nonneg (by linarith [sq_nonneg (s-y)])
  have h1 (b : ℝ) (hb : X ≤ b) (hyb : b ≤ y) :
      (∫ s in X..b, |dif y s|) ≤ lb X := by
    have he : (∫ s in X..b, |dif y s|) = ∫ s in X..b, -dif y s := by
      apply intervalIntegral.integral_congr
      intro t ht
      rw [Set.uIcc_of_le hb] at ht
      exact abs_of_nonpos (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (ht.2.trans hyb))
        (by unfold pulse; positivity))
    rw [he,intervalIntegral.integral_neg,dif_integral]
    linarith [hu X ⟨le_rfl,hle⟩,hnn b]
  have h2 (a : ℝ) (ha : a ≤ 2*X) (hya : y ≤ a) :
      (∫ s in a..2*X, |dif y s|) ≤ lb X := by
    have he : (∫ s in a..2*X, |dif y s|) = ∫ s in a..2*X, dif y s := by
      apply intervalIntegral.integral_congr
      intro t ht
      rw [Set.uIcc_of_le ha] at ht
      exact abs_of_nonneg (mul_nonneg (sub_nonneg.mpr (hya.trans ht.1))
        (by unfold pulse; positivity))
    rw [he,dif_integral]
    linarith [hu (2*X) ⟨hle,le_rfl⟩,hnn a]
  rcases le_total y X with h|h
  · linarith [h2 X hle h]
  rcases le_total (2*X) y with h'|h'
  · linarith [h1 (2*X) hle h']
  have hi := (dif_cont y).abs
  rw [←intervalIntegral.integral_add_adjacent_intervals (hi.intervalIntegrable X y)
    (hi.intervalIntegrable y (2*X))]
  linarith [h1 y h le_rfl,h2 y h' le_rfl]

def conv (X y : ℝ) := ∫ s in X..2*X, w (s/X)*pulse y s

theorem conv_bound {X y : ℝ} (hx : 0 < X) (hy : 0 ≤ y) (hy' : y ≤ 3*X) :
    |conv X y-cutw X y*(2*π)| ≤ (240*lb X+480)/X := by
  have h1 : Continuous (fun s => w (s/X)*pulse y s) :=
    (w_cont.comp (continuous_id.div_const X)).mul (pulse_cont y)
  have h2 : Continuous (fun s => cutw X y*pulse y s) := continuous_const.mul (pulse_cont y)
  have he : |conv X y-cutw X y*(∫ s in X..2*X, pulse y s)| ≤ 120/X*(2*lb X) := by
    rw [conv,←intervalIntegral.integral_const_mul,←intervalIntegral.integral_sub
      (h1.intervalIntegrable _ _) (h2.intervalIntegrable _ _),←Real.norm_eq_abs]
    have hq (s : ℝ) (hs : s ∈ Ioc X (2*X)) :
        ‖w (s/X)*pulse y s-cutw X y*pulse y s‖ ≤ 120/X*|dif y s| := by
      rw [Real.norm_eq_abs,←sub_mul,abs_mul,dif,abs_mul,←mul_assoc]
      exact mul_le_mul_of_nonneg_right (cutw_lip hx ⟨hs.1.le,hs.2⟩ y) (abs_nonneg _)
    apply (intervalIntegral.norm_integral_le_of_norm_le (by linarith : X ≤ 2*X)
      (Filter.Eventually.of_forall hq)
      ((continuous_const.mul (dif_cont y).abs).intervalIntegrable _ _)).trans
    rw [intervalIntegral.integral_const_mul]
    exact mul_le_mul_of_nonneg_left (abs_dif_bound hx hy hy') (by positivity)
  apply (abs_sub_le _ (cutw X y*(∫ s in X..2*X, pulse y s)) _).trans
  rw [←mul_sub]
  exact (add_le_add he (pulse_mass hx y)).trans_eq (by ring)

end
end MBar

namespace MBar
open MBarLog Real Filter Topology AM110Seed AnalyticNumberTheory.RiemannZeta
open Conjectures.TriangleLogSaving.Pc04.ZeroBlocks
noncomputable section

def L (X : ℝ) := 1+log X
def big (X : ℝ) := 1 ≤ X ∧ L X ^ 2 ≤ sqrt X

theorem eventually_big : ∀ᶠ x : ℝ in atTop, big x := by
  have hlim : Tendsto (fun x : ℝ => log x ^ 4 / x) atTop (𝓝 0) := by
    simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 4 one_ne_zero
  filter_upwards [eventually_ge_atTop 1,
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop 1),
    hlim.eventually (gt_mem_nhds (show (0:ℝ)<1/16 by norm_num))] with X h1 h2 h3
  have h0 : 0 < X := by linarith
  refine ⟨h1, Real.le_sqrt_of_sq_le ?_⟩
  rw [←pow_mul]
  have hL : L X ≤ 2*log X := by unfold L;linarith
  change 1 ≤ log X at h2
  have hL0 : 0 ≤ L X := by unfold L;linarith
  have h4 : log X ^ 4 < 1/16 * X := (div_lt_iff₀ h0).mp h3
  exact (pow_le_pow_left₀ hL0 hL 4).trans (by linarith)

theorem L_one {X : ℝ} (hx : 1 ≤ X) : 1 ≤ L X := by
  unfold L;linarith [Real.log_nonneg hx]

theorem L_pos {X : ℝ} (hx : 1 ≤ X) : 0 < L X := by linarith [L_one hx]

theorem L_bound {X : ℝ} (hx : 1 ≤ X) : log (3*X+3) ≤ 6*L X := by
  have h0 : 0 < X := by linarith
  have h := Real.log_le_log (by positivity : 0 < 3*X+3) (by linarith : 3*X+3 ≤ 6*X)
  rw [Real.log_mul (by norm_num) h0.ne'] at h
  unfold L
  linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<6),Real.log_nonneg hx]

theorem lb_bound {X : ℝ} (hx : 1 ≤ X) : lb X ≤ 10*L X := by
  have h0 : 0 < X := by linarith
  have h := Real.log_le_log (by positivity : 0 < 1+(3*X)^2)
    (by nlinarith : 1+(3*X)^2 ≤ 10*X^2)
  rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow] at h
  unfold L lb
  push_cast at h
  linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<10),Real.log_nonneg hx]

theorem card_bound (Z : ZetaZeroEnumeration) (rh : RiemannHypothesis) :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℝ, 1 ≤ X → ((posNum Z (3*X)).card:ℝ) ≤ C*X*L X := by
  obtain ⟨C,hC,h⟩ := zero_cauchy_sum_le Z rh
  refine ⟨120*C,by positivity,?_⟩
  intro X hx
  let S := posNum Z (3*X)
  let K := Finset.range (⌊3*X⌋₊+1)
  have h0 : 0 < X := by linarith
  have h1 (n : ℕ) (hn : n ∈ S) : 1 ≤ ∑ k ∈ K, 5*lor Z k n := by
    let y := (Z.zero n).im
    have hy : 0 < y ∧ y ≤ 3*X := (mem_posNum_iff Z (3*X) n).mp hn
    have hk : ⌊y⌋₊ ∈ K := Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.floor_mono hy.2))
    apply le_trans _ (Finset.single_le_sum
      (f:=fun k : ℕ => 5*lor Z k n) (fun k _ => by unfold lor;positivity) hk)
    change 1 ≤ 5*(1/(4+(y-⌊y⌋₊)^2))
    rw [←mul_div_assoc,le_div_iff₀ (by positivity)]
    have hh : 0 ≤ y-⌊y⌋₊ := sub_nonneg.mpr (Nat.floor_le hy.1.le)
    nlinarith [Nat.lt_floor_add_one y]
  have h2 (k : ℕ) (hk : k ∈ K) : (∑ n ∈ S, 5*lor Z k n) ≤ 5*(C*(6*L X)) := by
    have hkX : (k:ℝ) ≤ 3*X :=
      (Nat.cast_le.mpr (Nat.le_of_lt_succ (Finset.mem_range.mp hk))).trans
        (Nat.floor_le (by positivity))
    rw [←Finset.mul_sum]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    apply (Summable.sum_le_tsum (s:=S) (f:=lor Z k)
      (fun _ _ => by unfold lor;positivity) (h k).1).trans
    apply (h k).2.trans
    rw [abs_of_nonneg (Nat.cast_nonneg _)]
    exact mul_le_mul_of_nonneg_left
      ((Real.log_le_log (by positivity) (by linarith : (k:ℝ)+3 ≤ 3*X+3)).trans
        (L_bound hx)) hC.le
  have h3 : (K.card:ℝ) ≤ 4*X := by
    rw [show K.card=⌊3*X⌋₊+1 from Finset.card_range _]
    push_cast
    linarith [Nat.floor_le (by positivity : 0 ≤ 3*X)]
  have h4 := Finset.sum_le_sum h1
  rw [Finset.sum_const,nsmul_eq_mul,mul_one,Finset.sum_comm] at h4
  apply h4.trans
  apply (Finset.sum_le_sum h2).trans
  rw [Finset.sum_const,nsmul_eq_mul]
  have hL := L_pos hx
  exact (mul_le_mul_of_nonneg_right h3 (by positivity : 0 ≤ 5*(C*(6*L X)))).trans_eq
    (by ring)

end
end MBar

namespace MBar

open MBarLog Real MeasureTheory Set AM110Seed AnalyticNumberTheory.RiemannZeta
open Conjectures.TriangleLogSaving.Pc04.ZeroBlocks
noncomputable section

theorem small_triv {x : ℝ} (hx : 1 ≤ x) (s : ℝ) :
    ‖∑' n, plot (Real.log x) (-s) (trivialZetaZero n)‖ ≤ 2*tiny (Real.log x)*J2 := by
  have hg : Summable (fun n : ℕ => 1/((n:ℝ)+1)^2) := by
    simpa only [Nat.cast_add,Nat.cast_one] using ((summable_nat_add_iff 1).mpr
      (Real.summable_one_div_nat_pow.mpr (by norm_num : 1<(2:ℕ))))
  rw [J2,←tsum_mul_left]
  exact zsum_le (hg.mul_left (2*tiny (Real.log x))) (trivial_size (Real.log_nonneg hx) s)

theorem small_tiny {X x : ℝ} (hx : 1 ≤ X) (h1 : X ≤ x) (h2 : x ≤ 2*X) :
    tiny (log x) ≤ 12*L X/X := by
  have hp : 0 < X := by linarith
  have hp' : 0 < x := by linarith
  have hu := (Real.log_le_log hp' h2)
  rw [Real.log_mul (by norm_num) hp.ne'] at hu
  rw [tiny,Real.exp_neg,Real.exp_log hp',←div_eq_mul_inv]
  apply div_le_div₀ (by have := L_pos hx;positivity) _ hp h1
  unfold L;linarith [Real.log_nonneg hx, Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]

theorem sqrt_id {X : ℝ} (hx : 0 < X) : 1/sqrt X = sqrt X/X := by
  rw [div_eq_div_iff (by positivity) hx.ne',←sq,Real.sq_sqrt hx.le,one_mul]

theorem near_estimate (Z : ZetaZeroEnumeration) (rh : RiemannHypothesis) :
    ∃ K : ℝ, 0 < K ∧ ∀ X x : ℝ, big X → X ≤ x → x ≤ 2*X → ∀ s ∈ Icc X (2*X),
      ‖primes x (-s)+cut Z (log x) (3*X) s‖ ≤ K*(sqrt X / X) := by
  obtain ⟨C,hC,hZ⟩ := zero_cauchy_sum_le Z rh
  obtain ⟨D,hD,hO⟩ := out_cauchy_pointwise Z rh
  have hj := J2_nonneg
  refine ⟨180+288*C+26*D+24*J2,by positivity,?_⟩
  intro X x hX hx hx' s hs
  have hx1 : 1 ≤ x := hX.1.trans hx
  have hp : 0 < X := by linarith [hX.1]
  have hl := L_pos hX.1
  have hl' : L X ≤ sqrt X := by nlinarith [L_one hX.1,hX.2]
  have hs0 : 0 ≤ s := by linarith [hs.1]
  have hst : s ≤ 3*X := by linarith [hs.2]
  have ht := small_tiny hX.1 hx hx'
  have hn := tiny_nn (Real.log_nonneg hx1)
  obtain ⟨hz,_,hf⟩ := formula Z hx1 (-s)
  obtain ⟨hlor,hlor'⟩ := hZ s
  have hrest := trim Z rh (Real.log_nonneg hx1) (3*X) s hlor hz
  have hinner : 4*tiny (Real.log x)*(∑' n, lor Z s n) ≤ 288*C*(sqrt X/X) := by
    have hZ' : (∑' n, lor Z s n) ≤ C*(6*L X) := by
      apply hlor'.trans
      rw [abs_of_nonneg hs0]
      exact mul_le_mul_of_nonneg_left ((Real.log_le_log (by positivity)
        (add_le_add_left hst 3)).trans (L_bound hX.1)) hC.le
    calc
      _ ≤ 4*tiny (log x)*(C*(6*L X)) := by gcongr
      _ ≤ 4*(12*L X/X)*(C*(6*L X)) := by gcongr
      _ = 288*C*((L X)^2/X) := by ring
      _ ≤ _ := by gcongr;exact hX.2
  have houter : 2*(∑' n, exterior Z (3*X) s n) ≤ 26*D*(sqrt X/X) := by
    apply (mul_le_mul_of_nonneg_left (hO (3*X) (by linarith [hX.1]) s ⟨hs0,hst⟩)
      (by norm_num : (0:ℝ)≤2)).trans
    have hlog : log (3*X+3) ≤ 6*sqrt X := (L_bound hX.1).trans
      (mul_le_mul_of_nonneg_left hl' (by norm_num))
    have hd1 := div_le_div₀ (by positivity : 0 ≤ 6*sqrt X) hlog hp (by linarith [hs.1] : X ≤ 1+s)
    have hd2 := div_le_div₀ (by positivity : 0 ≤ 6*sqrt X) hlog hp (by linarith [hs.2] : X ≤ 1+(3*X-s))
    have hd3 : 1/sqrt (3*X) ≤ sqrt X/X := by
      rw [←sqrt_id hp]
      gcongr
      linarith
    calc
      _ ≤ 2*(D*(6*sqrt X/X+6*sqrt X/X+sqrt X/X)) := by
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (add_le_add (add_le_add hd1 hd2) hd3) hD.le) (by norm_num)
      _ = _ := by ring
  have hpole : ‖plot (log x) (-s) 1‖ ≤ 180*(sqrt X/X) := by
    have hroot : sqrt x ≤ 2*sqrt X :=
      (Real.sqrt_le_iff.mpr ⟨by positivity,by nlinarith [Real.sq_sqrt hp.le]⟩)
    apply (pole_size hx1 s).trans
    rw [abs_of_nonneg hs0]
    apply (div_le_div₀ (by positivity : 0 ≤ 90*(2*sqrt X)) (mul_le_mul_of_nonneg_left hroot (by norm_num : (0:ℝ)≤90))
      hp (by linarith [hs.1] : X ≤ 1+s)).trans_eq
    ring
  have htriv : ‖∑' n, plot (log x) (-s) (trivialZetaZero n)‖ ≤ 24*J2*(sqrt X/X) := by
    apply (small_triv hx1 s).trans
    apply le_trans (b:=2*(12*sqrt X/X)*J2)
    · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (ht.trans (by gcongr)) (by norm_num)) hj
    · exact le_of_eq (by ring)
  rw [hf,show ∀ a b c d : ℂ, a-b-c+d = a-(b-d)-c from fun a b c d => by ring]
  exact (norm_sub_le _ _).trans ((add_le_add ((norm_sub_le _ _).trans
    (add_le_add hpole (hrest.trans (add_le_add hinner houter)))) htriv).trans_eq (by ring))

end
end MBar

namespace MBar
open Real MeasureTheory AM110Seed MBarLog AnalyticNumberTheory.RiemannZeta
open Conjectures.TriangleLogSaving.Pc04.ZeroBlocks
noncomputable section

def table (rh : RiemannHypothesis) (X : ℝ) :=
  (positiveOrdinates rh (3*X)).filter (fun y => y ∈ Set.Icc X (2*X))

def zsum (rh : RiemannHypothesis) (X x : ℝ) :=
  ∑ y ∈ table rh X, (ord y:ℂ)*(w (y/X):ℂ)*wave (log x) y

def kernel (X x s : ℝ) := (w (s/X):ℂ)*wave (log x) s

def zavg (Z : ZetaZeroEnumeration) (X x : ℝ) :=
  ∫ s in X..2*X, kernel X x s*cut Z (log x) (3*X) s

def pavg (X x : ℝ) := ∫ s in X..2*X, kernel X x s*primes x (-s)

theorem table_iff (rh : RiemannHypothesis) {X : ℝ} (hx : 0 < X) (y : ℝ) :
    y ∈ table rh X ↔ y ∈ Set.Icc X (2*X) ∧ 0 < ord y := by
  rw [table, Finset.mem_filter,positiveOrdinates_spec]
  exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h =>
    ⟨⟨⟨hx.trans_le h.1.1,by linarith [h.1.2]⟩,h.2⟩,h.1⟩⟩

theorem zsum_eq (Z : ZetaZeroEnumeration) (rh : RiemannHypothesis) (X x : ℝ) :
    zsum rh X x = ∑ n ∈ posNum Z (3*X), (cutw X (Z.zero n).im:ℂ)*wave (log x) (Z.zero n).im := by
  rw [posNum_sum_eq_full Z rh (positiveOrdinates_spec rh (3*X))
    (fun y => (cutw X y:ℂ)*wave (log x) y), zsum, table, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro y _
  rw [nsmul_eq_mul,cutw]
  split <;> simp [mul_assoc]

theorem kernel_cont (X x : ℝ) : Continuous (kernel X x) :=
  (Complex.continuous_ofReal.comp (w_cont.comp (continuous_id.div_const X))).mul
    (wave_cont (log x))

theorem kernel_upper {X : ℝ} (hx : 0 < X) (x : ℝ) {s : ℝ}
    (hs : s ∈ Set.Icc X (2*X)) : ‖kernel X x s‖ ≤ 30 := by
  rw [kernel,norm_mul,wave_norm,mul_one,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (w_nn _)]
  exact w_upper (scaled hx hs)

theorem zavg_term (X x y s : ℝ) : kernel X x s * core (log x) s y =
    ((w (s/X)*pulse y s:ℝ):ℂ)*wave (log x) y := by
  have hc : core (log x) s y = (pulse y s:ℂ)*wave (log x) (y-s) := by
    unfold core pulse jet wave cz
    push_cast
    congr 2
    ring
  have hw : wave (log x) s*wave (log x) (y-s) = wave (log x) y := by
    unfold wave
    rw [←Complex.exp_add]
    push_cast; congr 1;ring
  rw [hc,kernel,←hw]
  push_cast
  ring

theorem zavg_eq (Z : ZetaZeroEnumeration) (X x : ℝ) :
    zavg Z X x = ∑ n ∈ posNum Z (3*X),
      (conv X (Z.zero n).im:ℂ)*wave (log x) (Z.zero n).im := by
  have hi (y : ℝ) : Continuous (fun s => ((w (s/X)*pulse y s:ℝ):ℂ)*wave (log x) y) :=
    (Complex.continuous_ofReal.comp
      ((w_cont.comp (continuous_id.div_const X)).mul (pulse_cont y))).mul continuous_const
  unfold zavg cut
  simp_rw [Finset.mul_sum,zavg_term]
  rw [intervalIntegral.integral_finsetSum (fun n _ =>
    (hi (Z.zero n).im).intervalIntegrable _ _)]
  simp_rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_ofReal,conv]

theorem zavg_close (Z : ZetaZeroEnumeration) (rh : RiemannHypothesis) :
    ∃ C : ℝ,0 < C ∧ ∀ X x : ℝ, big X →
      ‖zavg Z X x-((2*π:ℝ):ℂ)*zsum rh X x‖ ≤ C*sqrt X := by
  obtain ⟨B,hB,hb⟩ := card_bound Z rh
  refine ⟨B*2880,by positivity,?_⟩
  intro X x hX
  have hx : 0 < X := by linarith [hX.1]
  have hL := L_pos hX.1
  rw [zsum_eq Z rh,zavg_eq,Finset.mul_sum,←Finset.sum_sub_distrib]
  apply (norm_sum_le _ _).trans
  have hterm (n : ℕ) (hn : n ∈ posNum Z (3*X)) :
      ‖(conv X (Z.zero n).im:ℂ)*wave (log x) (Z.zero n).im -
      ((2*π:ℝ):ℂ)*((cutw X (Z.zero n).im:ℂ)*wave (log x) (Z.zero n).im)‖ ≤
        2880*L X / X := by
    obtain ⟨h,h'⟩ := (mem_posNum_iff Z (3*X) n).mp hn
    rw [←mul_assoc,mul_comm ((2*π:ℝ):ℂ) _,←sub_mul,norm_mul,wave_norm,mul_one,
      ←Complex.ofReal_mul,←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
    apply (conv_bound hx h.le h').trans
    exact div_le_div_of_nonneg_right (by linarith [L_one hX.1,lb_bound hX.1]) hx.le
  apply (Finset.sum_le_sum hterm).trans
  rw [Finset.sum_const,nsmul_eq_mul]
  apply (mul_le_mul_of_nonneg_right (hb X hX.1) (by positivity : 0 ≤ 2880*L X/X)).trans
  apply le_trans (b:=B*2880*(L X)^2)
  · exact le_of_eq (by field_simp)
  · exact mul_le_mul_of_nonneg_left hX.2 (by positivity)

theorem pavg_close (Z : ZetaZeroEnumeration) (rh : RiemannHypothesis) :
    ∃ C : ℝ,0 < C ∧ ∀ X x : ℝ, big X → X ≤ x → x ≤ 2*X →
      ‖pavg X x + zavg Z X x‖ ≤ C*sqrt X := by
  obtain ⟨B,hB,hb⟩ := near_estimate Z rh
  refine ⟨30*B,by positivity,?_⟩
  intro X x hX h1 h2
  have hx : 0 < X := by linarith [hX.1]
  have hi : Continuous (fun s => kernel X x s*primes x (-s)) :=
    (kernel_cont X x).mul ((primes_cont x).comp continuous_id.neg)
  have hj : Continuous (fun s => kernel X x s*cut Z (log x) (3*X) s) :=
    (kernel_cont X x).mul (cut_cont Z _ _)
  rw [pavg,zavg,←intervalIntegral.integral_add (hi.intervalIntegrable _ _)
    (hj.intervalIntegrable _ _)]
  apply (intervalIntegral.norm_integral_le_of_norm_le_const
    (C:=30*(B*(sqrt X/X))) ?_).trans_eq
  · rw [show 2*X-X=X by ring,abs_of_pos hx]
    field_simp
  · intro t ht
    rw [Set.uIoc_of_le (by linarith : X ≤ 2*X)] at ht
    rw [←mul_add,norm_mul]
    exact mul_le_mul (kernel_upper hx x ⟨ht.1.le,ht.2⟩)
      (hb X x hX h1 h2 t ⟨ht.1.le,ht.2⟩) (norm_nonneg _) (by norm_num)

end
end MBar
