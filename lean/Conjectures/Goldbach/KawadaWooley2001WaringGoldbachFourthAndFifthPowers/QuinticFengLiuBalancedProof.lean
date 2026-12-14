import Mathlib
import Conjectures.Goldbach.KawadaWooley2001WaringGoldbachFourthAndFifthPowers.QuinticDyadicWindows
import Conjectures.Goldbach.KawadaWooley2001WaringGoldbachFourthAndFifthPowers.QuinticFengLiuCharacters
import Mathlib.NumberTheory.DirichletCharacter.Bounds
import Conjectures.Goldbach.KawadaWooley2001WaringGoldbachFourthAndFifthPowers.QuinticFengLiuHeight
import Conjectures.Goldbach.KawadaWooley2001WaringGoldbachFourthAndFifthPowers.QuinticFengLiuBalancedInput

section
namespace KawadaWooley.QuinticFengLiu
open MeasureTheory Finset
noncomputable section

/-- Logarithms of integers in a dyadic interval are separated by their
ordinary distance divided by the upper endpoint. -/
theorem log_separation {m n M : ℝ} (hm : 0 < m) (hmn : m < n) (hnM : n≤M) :
    n-m ≤ M*(Real.log n-Real.log m) := by
  have hn := hm.trans hmn
  have hlog := Real.one_sub_inv_le_log_of_pos (div_pos hn hm)
  rw [Real.log_div hn.ne' hm.ne',inv_div] at hlog
  have hh : (1-m/n)*n ≤ (Real.log n-Real.log m)*n := mul_le_mul_of_nonneg_right hlog hn.le
  have he : (1-m/n)*n=n-m := by field_simp
  rw [he] at hh
  have hp : 0 ≤ Real.log n-Real.log m := sub_nonneg.mpr (Real.log_le_log hm hmn.le)
  exact hh.trans ((mul_le_mul_of_nonneg_left hnM hp).trans_eq (mul_comm ..))

def hybridKernel (T s : ℝ) : ℂ :=
  ∫ t in (-T)..T,Complex.exp (((s:ℂ)*Complex.I)*t)

/-- The Fourier transform of the sharp frequency interval at a nonzero real frequency. -/
theorem hybridKernel_norm {T s : ℝ} (hs : s≠0) : ‖hybridKernel T s‖≤2/|s| := by
  let c := (s:ℂ)*Complex.I
  have hcn : c≠0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr hs) Complex.I_ne_zero
  have hcnorm : ‖c‖=|s| := by simp [c]
  have hn (t : ℝ) : ‖Complex.exp (c*(t:ℂ))‖=1 := by
    rw [Complex.norm_exp]
    simp [c,Complex.mul_re,Complex.mul_im]
  unfold hybridKernel
  rw [integral_exp_mul_complex (a:=-T) (b:=T) hcn,norm_div,hcnorm]
  apply div_le_div_of_nonneg_right _ (abs_nonneg _)
  exact (norm_sub_le ..).trans_eq (by rw [hn,hn];norm_num)

/-- The off-diagonal kernel bound from Ren's fixed-modulus mean, before
grouping pairs with equal residue classes. -/
theorem hybridKernel_log {T m n M : ℝ} (hm : 0 < m) (hmn : m < n) (hnM : n≤M) :
    ‖hybridKernel T (Real.log n-Real.log m)‖≤2*M/(n-m) := by
  have hp : 0 < Real.log n-Real.log m := sub_pos.mpr (Real.log_lt_log hm hmn)
  have hh := hybridKernel_norm (T:=T) hp.ne'
  rw [abs_of_pos hp] at hh
  apply hh.trans
  apply (div_le_div_iff₀ hp (sub_pos.mpr hmn)).mpr
  nlinarith only [log_separation hm hmn hnM]

end
end KawadaWooley.QuinticFengLiu
end

section
namespace KawadaWooley.QuinticFengLiu
open MeasureTheory Set
noncomputable section

/-- The first derivative estimate on a nonstationary interval. The reciprocal
speed is real and decreasing, so its total variation is determined by its
endpoint values. The phase itself has norm one. -/
theorem first_derivative_interval {a b L : ℝ} (hab : a≤b)
    (v v' : ℝ → ℂ) (g k : ℝ → ℝ)
    (hg : ∀ x ∈ Icc a b, HasDerivAt g (k x) x)
    (hv : ∀ x ∈ Icc a b, HasDerivAt v (v' x) x)
    (hk : ContinuousOn k (Icc a b)) (hv' : ContinuousOn v' (Icc a b))
    (hsign : ∀ x ∈ Icc a b, k x ≤ 0)
    (hunit : ∀ x ∈ Icc a b, ‖v x‖=1)
    (hspeed : ∀ x ∈ Icc a b, (g x:ℂ)*v' x=Complex.I*v x)
    (ha : |g a|≤L) (hb : |g b|≤L) :
    ‖∫ x in a..b,v x‖ ≤ 4*L := by
  have heq := uIcc_of_le hab
  have hder (x : ℝ) (hx : x∈uIcc a b) := hg x (heq ▸ hx)
  have hder' (x : ℝ) (hx : x∈uIcc a b) := hv x (heq ▸ hx)
  have hkc : ContinuousOn (fun x => (k x:ℂ)) (uIcc a b) := by
    rw [heq]
    exact Complex.continuous_ofReal.comp_continuousOn hk
  have hparts := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivWithinAt
    (u:=fun x => (g x:ℂ)) (v:=v)
    (fun x hx => (hder x hx).ofReal_comp.hasDerivWithinAt)
    (fun x hx => (hder' x hx).hasDerivWithinAt) hkc.intervalIntegrable
    ((heq.symm ▸ hv').intervalIntegrable)
  have hi : Complex.I*(∫ x in a..b,v x) =
      (g b:ℂ)*v b-(g a:ℂ)*v a-(∫ x in a..b,(k x:ℂ)*v x) := by
    rw [←intervalIntegral.integral_const_mul,←hparts]
    apply intervalIntegral.integral_congr
    intro x hx
    exact (hspeed x (heq ▸ hx)).symm
  have herr : ‖∫ x in a..b,(k x:ℂ)*v x‖ ≤ g a-g b := by
    apply (intervalIntegral.norm_integral_le_integral_norm hab).trans
    have hsame : (∫ x in a..b,‖(k x:ℂ)*v x‖) = ∫ x in a..b,-k x := by
      apply intervalIntegral.integral_congr
      intro x hx
      change ‖(k x:ℂ)*v x‖ = -k x
      rw [norm_mul,hunit x (heq ▸ hx),mul_one,Complex.norm_real,Real.norm_eq_abs,
        abs_of_nonpos (hsign x (heq ▸ hx))]
    rw [hsame,intervalIntegral.integral_neg,intervalIntegral.integral_eq_sub_of_hasDerivAt hder]
    · linarith
    · exact (heq.symm ▸ hk).intervalIntegrable
  have hga : g a ≤ L := (le_abs_self _).trans ha
  have hgb : -g b ≤ L := (neg_le_abs _).trans hb
  have hbound := (norm_sub_le ((g b:ℂ)*v b-(g a:ℂ)*v a) (∫ x in a..b,(k x:ℂ)*v x)).trans
    (add_le_add (norm_sub_le ((g b:ℂ)*v b) ((g a:ℂ)*v a)) le_rfl)
  rw [←hi,norm_mul,Complex.norm_I,one_mul] at hbound
  simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs,hunit a ⟨le_rfl,hab⟩,
    hunit b ⟨hab,le_rfl⟩,mul_one] at hbound
  linarith only [hbound,herr,ha,hb,hga,hgb]

end
end KawadaWooley.QuinticFengLiu
end

section
noncomputable section
namespace KawadaWooley.QuinticFengLiu
open Set MeasureTheory

def mellinWave (B w x : ℝ) : ℂ :=
  Complex.exp (((B*Real.exp (5*x)-w*x:ℝ):ℂ)*Complex.I)

def mellinSpeed (B w x : ℝ) := 5*B*Real.exp (5*x)-w

theorem mellinWave_norm (B w x : ℝ) : ‖mellinWave B w x‖=1 := by
  exact Complex.norm_exp_ofReal_mul_I _

theorem mellinWave_continuous (B w : ℝ) : Continuous (mellinWave B w) := by
  unfold mellinWave
  fun_prop

theorem mellinSpeed_strict {B : ℝ} (hB : 0<B) (w : ℝ) : StrictMono (mellinSpeed B w) := by
  intro x y hxy
  unfold mellinSpeed
  exact sub_lt_sub_right (mul_lt_mul_of_pos_left
    (Real.exp_lt_exp.mpr (by linarith)) (by positivity)) _

private theorem deriv_exp_five (x : ℝ) : HasDerivAt (fun y : ℝ => Real.exp (5*y)) (5*Real.exp (5*x)) x := by
  convert ((hasDerivAt_id x).const_mul (5:ℝ)).exp using 1 <;> simp <;> ring

theorem mellinSpeed_deriv (B w x : ℝ) :
    HasDerivAt (mellinSpeed B w) (25*B*Real.exp (5*x)) x := by
  unfold mellinSpeed
  convert ((deriv_exp_five x).const_mul (5*B)).sub_const w using 1 <;> first | rfl | ring

theorem mellinWave_deriv (B w x : ℝ) :
    HasDerivAt (mellinWave B w)
      ((mellinSpeed B w x:ℂ)*Complex.I*mellinWave B w x) x := by
  have hd : HasDerivAt (fun y : ℝ => B*Real.exp (5*y)-w*y) (mellinSpeed B w x) x := by
    unfold mellinSpeed
    convert ((deriv_exp_five x).const_mul B).sub ((hasDerivAt_id x).const_mul w) using 1 <;>
      first | rfl | ring
  unfold mellinWave
  convert (hd.ofReal_comp.mul_const Complex.I).cexp using 1 <;> first | rfl | ring

/-- On a positive logarithmic interval the derivative increases by at least
25B per unit length. This bounds the width of any stationary region. -/
theorem mellinSpeed_gap {B w x y : ℝ} (hB : 0≤B) (hx : 0≤x) (hxy : x≤y) :
    25*B*(y-x) ≤ mellinSpeed B w y-mellinSpeed B w x := by
  have he := Real.add_one_le_exp (5*(y-x))
  have h₁ : 1 ≤ Real.exp (5*x) := Real.one_le_exp (by linarith)
  have he' : 5*(y-x) ≤ Real.exp (5*y)-Real.exp (5*x) := by
    have h₂ := mul_le_mul_of_nonneg_left he (Real.exp_pos (5*x)).le
    rw [←Real.exp_add,show 5*x+5*(y-x)=5*y by ring] at h₂
    nlinarith only [h₂,mul_nonneg (sub_nonneg.mpr h₁) (sub_nonneg.mpr hxy)]
  have h := mul_le_mul_of_nonneg_left he' (show 0≤5*B by positivity)
  unfold mellinSpeed
  linarith only [h]

/-- Truncations to intervals on either side of the real stationary point
are uniform in the Mellin frequency. -/
theorem mellin_nonstationary {a b B w S : ℝ} (hab : a≤b) (hB : 0≤B) (hS : 0<S)
    (hgap : ∀ x∈Icc a b,S ≤ |mellinSpeed B w x|) :
    ‖∫ x in a..b,mellinWave B w x‖ ≤ 4/S := by
  let d := mellinSpeed B w
  let v := mellinWave B w
  let k (x : ℝ) := -(25*B*Real.exp (5*x))/(d x)^2
  have hd (x : ℝ) (hx : x∈Icc a b) : d x ≠ 0 :=
    abs_pos.mp (hS.trans_le (hgap x hx))
  have hdc : Continuous d := continuous_iff_continuousAt.mpr (fun x => (mellinSpeed_deriv B w x).continuousAt)
  have hk : ContinuousOn k (Icc a b) := by
    change ContinuousOn (fun x => -(25*B*Real.exp (5*x))/(d x)^2) _
    apply ContinuousOn.div
    · exact (continuous_const.mul ((Real.continuous_exp.comp
        (continuous_const.mul continuous_id)))).neg.continuousOn
    · exact (hdc.pow 2).continuousOn
    · intro x hx;exact pow_ne_zero 2 (hd x hx)
  have hbnd (x : ℝ) (hx : x∈Icc a b) : |(d x)⁻¹| ≤ S⁻¹ := by
    rw [abs_inv]
    exact inv_anti₀ hS (hgap x hx)
  rw [div_eq_mul_inv]
  apply first_derivative_interval hab v (fun x => (d x:ℂ)*Complex.I*v x) (fun x => (d x)⁻¹) k
  · intro x hx;exact (mellinSpeed_deriv B w x).inv (hd x hx)
  · exact fun x _ => mellinWave_deriv B w x
  · exact hk
  · exact (((Complex.continuous_ofReal.comp hdc).mul continuous_const).mul
      (mellinWave_continuous B w)).continuousOn
  · intro x _
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) (sq_nonneg _)
  · exact fun x _ => mellinWave_norm B w x
  · intro x hx
    push_cast
    have hn : (d x:ℂ)≠0 := Complex.ofReal_ne_zero.mpr (hd x hx)
    field_simp
  · exact hbnd a ⟨le_rfl,hab⟩
  · exact hbnd b ⟨hab,le_rfl⟩

end KawadaWooley.QuinticFengLiu
end
end

section
noncomputable section
namespace KawadaWooley.QuinticFengLiu
open Set MeasureTheory

private theorem crossing_segment {a b U : ℝ} (hab : a ≤ b) (hU : 0 ≤ U) (d : ℝ → ℝ)
    (hcont : Continuous d) (hmono : StrictMono d) :
    ∃ s t : ℝ, a ≤ s ∧ s ≤ t ∧ t ≤ b ∧ d t-d s ≤ 2*U ∧
      (a < s → ∀ x∈Icc a s,d x ≤ -U) ∧ (t < b → ∀ x∈Icc t b,U ≤ d x) := by
  let clip (v : ℝ) := min (d b) (max (d a) v)
  have hab' := hmono.monotone hab
  have range_clip (v : ℝ) : clip v ∈ Icc (d a) (d b) :=
    ⟨le_min hab' (le_max_left _ _),min_le_left _ _⟩
  have iv := intermediate_value_Icc hab hcont.continuousOn
  obtain ⟨s,hs,hs'⟩ := iv (range_clip (-U))
  obtain ⟨t,ht,ht'⟩ := iv (range_clip U)
  have hst : s ≤ t := hmono.le_iff_le.mp (by
    rw [hs',ht']; exact min_le_min_left _ (max_le_max_left _ (neg_le_self hU)))
  refine ⟨s,t,hs.1,hst,ht.2,?_,?_,?_⟩
  · rw [hs',ht']
    unfold clip
    grind [min_def,max_def]
  · intro has x hx
    have hm := hmono has
    rw [hs'] at hm
    have hu : d a < -U := by
      by_contra! h
      exact (not_lt_of_ge (min_le_right _ _)) (show d a < min (d b) (d a) by
        simpa only [clip,max_eq_left h] using hm)
    exact (hmono.monotone hx.2).trans (hs'.le.trans
      ((min_le_right _ _).trans (max_eq_right hu.le).le))
  · intro htb x hx
    have hm := hmono htb
    rw [ht'] at hm
    have hu : max (d a) U < d b := by
      by_contra! h
      exact (lt_irrefl (d b)) (by simpa only [clip,min_eq_left h] using hm)
    have hUt : U ≤ d t := by
      rw [ht']
      change U ≤ min (d b) (max (d a) U)
      rw [min_eq_right hu.le]
      exact le_max_right _ _
    exact hUt.trans (hmono.monotone hx.1)

/-- Uniform second derivative estimate for every subinterval in the positive
logarithmic range and every Fourier frequency, including a stationary point. -/
theorem mellin_stationary {a b B : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hB : 0 < B) (w : ℝ) :
    ‖∫ x in a..b,mellinWave B w x‖ ≤ 10/Real.sqrt B := by
  let d := mellinSpeed B w
  let S := Real.sqrt B
  have hS : 0 < S := Real.sqrt_pos.mpr hB
  have hS2 : S^2=B := Real.sq_sqrt hB.le
  obtain ⟨s,t,has,hst,htb,hwidth,hlo,hhi⟩ :=
    crossing_segment hab hS.le d (continuous_iff_continuousAt.mpr
      (fun x => (mellinSpeed_deriv B w x).continuousAt)) (mellinSpeed_strict hB w)
  let v := mellinWave B w
  have left : ‖∫ x in a..s,v x‖ ≤ 4/S := by
    rcases has.eq_or_lt with e|h
    · rw [e];simp;positivity
    · apply mellin_nonstationary has hB.le hS
      intro x hx
      exact (show S ≤ -d x by linarith only [hlo h x hx]).trans (neg_le_abs _)
  have right : ‖∫ x in t..b,v x‖ ≤ 4/S := by
    rcases htb.eq_or_lt with e|h
    · rw [e];simp;positivity
    · apply mellin_nonstationary htb hB.le hS
      intro x hx
      exact (hhi h x hx).trans (le_abs_self _)
  have hg : 25*B*(t-s) ≤ 2*S := (mellinSpeed_gap hB.le (ha.trans has) hst).trans hwidth
  have hlen : t-s ≤ 2/S := by
    apply (le_div_iff₀ hS).mpr
    apply le_of_mul_le_mul_left (a:=S) _ hS
    nlinarith only [hg,hS2,mul_nonneg hB.le (sub_nonneg.mpr hst),
      congrArg (fun z : ℝ => z*(t-s)) hS2]
  have middle : ‖∫ x in s..t,v x‖ ≤ 2/S := by
    have h := intervalIntegral.norm_integral_le_of_norm_le_const
      (a:=s) (b:=t) (C:=1) (f:=v) (fun x _ => (mellinWave_norm B w x).le)
    exact (by simpa only [one_mul,mul_one,abs_of_nonneg (sub_nonneg.mpr hst)] using h :
      ‖∫ x in s..t,v x‖ ≤ t-s).trans hlen
  have hInt (c e : ℝ) : IntervalIntegrable v volume c e := (mellinWave_continuous B w).intervalIntegrable ..
  rw [←intervalIntegral.integral_add_adjacent_intervals (hInt a t) (hInt t b),
    ←intervalIntegral.integral_add_adjacent_intervals (hInt a s) (hInt s t)]
  apply (norm_add_le ..).trans (le_trans (add_le_add (norm_add_le ..) le_rfl) ?_)
  change _ ≤ 10/S
  exact (add_le_add (add_le_add left middle) right).trans_eq (by ring)

end KawadaWooley.QuinticFengLiu
end
end

section
noncomputable section
namespace KawadaWooley.QuinticFengLiu
open Set MeasureTheory
open scoped ComplexConjugate

/-- The Mellin kernel for a sharp logarithmic interval. -/
def mellinKernel (a b B w : ℝ) := ∫ x in a..b,mellinWave B w x

theorem mellinKernel_reflect (a b B w : ℝ) :
    ‖mellinKernel a b (-B) (-w)‖ = ‖mellinKernel a b B w‖ := by
  have hc (x : ℝ) : mellinWave (-B) (-w) x = conj (mellinWave B w x) := by
    rw [mellinWave,mellinWave,←Complex.exp_conj,map_mul,Complex.conj_ofReal,Complex.conj_I]
    congr 1
    push_cast
    ring
  simp only [mellinKernel,hc,intervalIntegral.intervalIntegral_conj,RCLike.norm_conj]

/-- A uniform bound on a fixed positive logarithmic range, valid at either
sign of the quintic coefficient and at every real Fourier frequency. -/
theorem mellinKernel_uniform {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 4) (B w : ℝ) :
    ‖mellinKernel a b B w‖ ≤ 20/Real.sqrt (1+|B|) := by
  have hpos : 0 < Real.sqrt (1+|B|) := Real.sqrt_pos.mpr (by positivity)
  by_cases h : |B| ≤ 1
  · have htriv := intervalIntegral.norm_integral_le_of_norm_le_const
      (a:=a) (b:=b) (C:=1) (f:=mellinWave B w) (fun x _ => (mellinWave_norm B w x).le)
    have hl : ‖mellinKernel a b B w‖≤4 := by
      simpa only [mellinKernel,one_mul,abs_of_nonneg (sub_nonneg.mpr hab)] using
        (htriv.trans (by rw [one_mul,abs_of_nonneg (sub_nonneg.mpr hab)];linarith : 1*|b-a| ≤ 4))
    have hs : Real.sqrt (1+|B|) ≤ 2 := by
      apply (Real.sqrt_le_iff).mpr
      constructor <;> linarith
    apply (le_div_iff₀ hpos).mpr
    exact (mul_le_mul hl hs hpos.le (by norm_num)).trans (by norm_num)
  · have hlarge : 0 < |B| := by linarith
    have hbound : ‖mellinKernel a b B w‖ ≤ 10/Real.sqrt |B| := by
      rcases le_or_gt 0 B with hB|hB
      · rw [abs_of_nonneg hB] at hlarge ⊢
        exact mellin_stationary ha hab hlarge w
      · rw [abs_of_neg hB,←mellinKernel_reflect a b B w]
        exact mellin_stationary ha hab (neg_pos.mpr hB) (-w)
    have hroot := Real.sqrt_pos.mpr hlarge
    have hs : Real.sqrt (1+|B|) ≤ 2*Real.sqrt |B| := by
      apply (Real.sqrt_le_iff).mpr
      refine ⟨by positivity,?_⟩
      nlinarith only [Real.sq_sqrt hlarge.le,show 1 ≤ |B| by linarith]
    exact hbound.trans ((div_le_div_iff₀ hroot hpos).mpr (by linarith only [hs]))

private theorem tail_nonneg {a b B w : ℝ} (hab : a ≤ b) (hb : b ≤ 4) (hB : 0 ≤ B)
    (hw : 0 < |w|) (hbig : 10*Real.exp 20*B ≤ |w|) :
    ‖mellinKernel a b B w‖ ≤ 8/|w| := by
  have hspeed (x : ℝ) (hx : x∈Icc a b) : |w|/2 ≤ |mellinSpeed B w x| := by
    have he : Real.exp (5*x) ≤ Real.exp 20 := Real.exp_le_exp.mpr (by linarith [hx.2])
    have hm := mul_le_mul_of_nonneg_left he (show 0 ≤ 5*B by positivity)
    have htri := abs_sub_abs_le_abs_sub w (5*B*Real.exp (5*x))
    rw [abs_of_nonneg (by positivity : 0 ≤ 5*B*Real.exp (5*x)),abs_sub_comm] at htri
    unfold mellinSpeed
    linarith only [htri,hm,hbig]
  have hh := mellin_nonstationary hab hB (half_pos hw) hspeed
  exact hh.trans_eq (by ring)

/-- Reciprocal-frequency decay beyond the stationary range, uniform on
all subintervals. -/
theorem mellinKernel_tail {a b B w : ℝ} (hab : a ≤ b) (hb : b ≤ 4)
    (hw : 0 < |w|) (hbig : 10*Real.exp 20*|B| ≤ |w|) :
    ‖mellinKernel a b B w‖ ≤ 8/|w| := by
  rcases le_or_gt 0 B with hp|hn
  · rw [abs_of_nonneg hp] at hbig
    exact tail_nonneg hab hb hp hw hbig
  · rw [←mellinKernel_reflect a b B w]
    simpa only [abs_neg] using tail_nonneg (w:=-w) hab hb (neg_nonneg.mpr hn.le)
      (by simpa only [abs_neg] using hw) (by simpa only [abs_of_neg hn,abs_neg] using hbig)

end KawadaWooley.QuinticFengLiu
end
end

section
noncomputable section
namespace KawadaWooley.QuinticFengLiu
open Set MeasureTheory FourierTransform
open scoped Convolution

/-- The Fourier transform of an interval truncation in the real convention
with the factor 2π in the exponent. -/
theorem window_fourier {a b : ℝ} (hab : a ≤ b) (f : ℝ → ℂ) (t : ℝ) :
    𝓕 ((Ioc a b).indicator f) t =
      ∫ x in a..b,Complex.exp (((-2*Real.pi*(x*t):ℝ):ℂ)*Complex.I)*f x := by
  rw [Real.fourier_eq',intervalIntegral.integral_of_le hab,←integral_indicator measurableSet_Ioc]
  apply integral_congr_ae
  filter_upwards with x
  by_cases hx : x∈Ioc a b
  · simp only [Real.inner_apply,smul_eq_mul,Set.indicator_of_mem hx]
  · simp only [Real.inner_apply,smul_eq_mul,Set.indicator_of_notMem hx,mul_zero]

/-- The normalized box of width 2δ used to approximate a truncated phase at
integer products. -/
def mellinBox (δ : ℝ) : ℝ → ℂ := (Ioc (-δ) δ).indicator (fun _ => ((2*δ:ℝ):ℂ)⁻¹)

theorem mellinBox_integrable (δ : ℝ) : Integrable (mellinBox δ) :=
  continuous_const.integrableOn_Ioc.integrable_indicator measurableSet_Ioc

theorem mellinBox_fourier {δ : ℝ} (hd : 0 < δ) (t : ℝ) :
    𝓕 (mellinBox δ) t = ((2*δ:ℝ):ℂ)⁻¹ * hybridKernel δ (-2*Real.pi*t) := by
  rw [mellinBox,window_fourier (neg_le_self hd.le),hybridKernel,←intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro x _
  change Complex.exp _ * _ = _ * Complex.exp _
  rw [mul_comm]
  congr 2
  push_cast
  ring

theorem mellinBox_norm {δ : ℝ} (hd : 0 < δ) (t : ℝ) : ‖𝓕 (mellinBox δ) t‖ ≤ 1 := by
  rw [mellinBox_fourier hd,norm_mul,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by positivity)]
  have hh := intervalIntegral.norm_integral_le_of_norm_le_const
    (a:=-δ) (b:=δ) (C:=1) (f:=fun x : ℝ => Complex.exp ((((-2*Real.pi*t:ℝ):ℂ)*Complex.I)*x))
    (fun x _ => by
      rw [show ((((-2*Real.pi*t:ℝ):ℂ)*Complex.I)*(x:ℂ)) =
        ((((-2*Real.pi*t)*x:ℝ):ℂ)*Complex.I) by push_cast;ring,Complex.norm_exp_ofReal_mul_I])
  have hk : ‖hybridKernel δ (-2*Real.pi*t)‖ ≤ 2*δ := by
    unfold hybridKernel
    exact hh.trans_eq (by rw [one_mul,sub_neg_eq_add,←two_mul,abs_of_pos (by positivity)])
  exact (mul_le_mul_of_nonneg_left hk (by positivity)).trans_eq (inv_mul_cancel₀ (by positivity))

theorem mellinBox_decay {δ t : ℝ} (hd : 0 < δ) (ht : t≠0) :
    ‖𝓕 (mellinBox δ) t‖ ≤ (δ*|2*Real.pi*t|)⁻¹ := by
  rw [mellinBox_fourier hd,norm_mul,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by positivity)]
  have hn : -2*Real.pi*t≠0 := mul_ne_zero (mul_ne_zero (by norm_num) Real.pi_ne_zero) ht
  apply (mul_le_mul_of_nonneg_left (hybridKernel_norm (T:=δ) hn) (by positivity)).trans_eq
  rw [show -2*Real.pi*t = -(2*Real.pi*t) by ring,abs_neg]
  ring

def boxMean (δ : ℝ) (f : ℝ → ℂ) : ℝ → ℂ := f ⋆[ContinuousLinearMap.mul ℂ ℂ] mellinBox δ

theorem boxMean_eq {δ : ℝ} (hd : 0 < δ) (f : ℝ → ℂ) (x : ℝ) :
    boxMean δ f x = ((2*δ:ℝ):ℂ)⁻¹*(∫ t in (x-δ)..(x+δ),f t) := by
  rw [boxMean,convolution_def,intervalIntegral.integral_of_le (by linarith : x-δ ≤ x+δ),
    ←integral_Ico_eq_integral_Ioc,←integral_indicator measurableSet_Ico,←integral_const_mul]
  apply integral_congr_ae
  filter_upwards with t
  have hr : x-t∈Ioc (-δ) δ ↔ t∈Ico (x-δ) (x+δ) := by
    simp only [mem_Ioc,mem_Ico]
    constructor <;> rintro ⟨h,k⟩ <;> constructor <;> linarith
  change f t*mellinBox δ (x-t)=_ * (Ico (x-δ) (x+δ)).indicator f t
  by_cases hx : t∈Ico (x-δ) (x+δ)
  · rw [mellinBox,indicator_of_mem (hr.mpr hx),indicator_of_mem hx,mul_comm]
  · rw [mellinBox,indicator_of_notMem (hr.not.mpr hx),indicator_of_notMem hx,mul_zero,mul_zero]

theorem boxMean_continuous {δ : ℝ} (hd : 0 < δ) {f : ℝ → ℂ} (hf : Integrable f) :
    Continuous (boxMean δ f) := by
  let F (b : ℝ) := ∫ x in (0:ℝ)..b,f x
  have hc : Continuous F := hf.continuous_primitive 0
  have h (x : ℝ) : boxMean δ f x = ((2*δ:ℝ):ℂ)⁻¹*(F (x+δ)-F (x-δ)) := by
    rw [boxMean_eq hd]
    congr 1
    exact eq_sub_of_add_eq' (intervalIntegral.integral_add_adjacent_intervals
      (a:=0) (b:=x-δ) (c:=x+δ) hf.intervalIntegrable hf.intervalIntegrable)
  rw [funext h]
  exact continuous_const.mul ((hc.comp (continuous_id.add continuous_const)).sub
    (hc.comp (continuous_id.sub continuous_const)))

theorem boxMean_fourier {δ : ℝ} {f : ℝ → ℂ} (hf : Integrable f) (t : ℝ) :
    𝓕 (boxMean δ f) t = 𝓕 f t * 𝓕 (mellinBox δ) t :=
  Real.fourier_mul_convolution_eq hf (mellinBox_integrable _) t

end KawadaWooley.QuinticFengLiu
end
end

section
noncomputable section
namespace KawadaWooley.QuinticFengLiu
open Set MeasureTheory FourierTransform
open scoped Convolution

def truncatedPhase (a b B : ℝ) : ℝ → ℂ := (Ioc a b).indicator (mellinWave B 0)

theorem truncatedPhase_integrable (a b B : ℝ) : Integrable (truncatedPhase a b B) :=
  (mellinWave_continuous B 0).integrableOn_Ioc.integrable_indicator measurableSet_Ioc

theorem truncatedPhase_fourier {a b : ℝ} (hab : a ≤ b) (B t : ℝ) :
    𝓕 (truncatedPhase a b B) t = mellinKernel a b B (2*Real.pi*t) := by
  rw [truncatedPhase,window_fourier hab,mellinKernel]
  apply intervalIntegral.integral_congr
  intro x _
  change Complex.exp _*mellinWave B 0 x=mellinWave B (2*Real.pi*t) x
  unfold mellinWave
  rw [←Complex.exp_add]
  congr 1
  push_cast
  ring

theorem smoothed_fourier {a b : ℝ} (hab : a ≤ b) (δ B t : ℝ) :
    𝓕 (boxMean δ (truncatedPhase a b B)) t =
      mellinKernel a b B (2*Real.pi*t) * 𝓕 (mellinBox δ) t := by
  rw [boxMean_fourier (truncatedPhase_integrable ..),truncatedPhase_fourier hab]

private theorem integrable_with_tail {f : ℝ → ℂ} (hf : AEStronglyMeasurable f)
    {A D M : ℝ} (hA : 0 ≤ A) (hD : 0 ≤ D) (hM : 1 ≤ M)
    (ht : ∀ t, ‖f t‖ ≤ A) (htail : ∀ t,M ≤ |t| → ‖f t‖*t^2 ≤ D) : Integrable f := by
  let K := A*(1+M^2)+2*D
  apply (integrable_inv_one_add_sq.const_mul K).mono' hf
  filter_upwards with t
  rw [←div_eq_mul_inv]
  apply (le_div_iff₀ (by positivity : 0 < 1+t^2)).mpr
  by_cases hm : M ≤ |t|
  · have hs : 1 ≤ t^2 := by nlinarith only [hM.trans hm,sq_abs t,sq_nonneg (|t|-1)]
    have hb : ‖f t‖*1 ≤ ‖f t‖*t^2 := mul_le_mul_of_nonneg_left hs (norm_nonneg _)
    dsimp [K]
    nlinarith only [hb,htail t hm,mul_nonneg hA (show 0 ≤ 1+M^2 by positivity)]
  · have hsq : t^2 ≤ M^2 := by
      rw [←sq_abs t]
      exact pow_le_pow_left₀ (abs_nonneg _) (le_of_not_ge hm) 2
    exact (mul_le_mul (ht t) (add_le_add le_rfl hsq : 1+t^2 ≤ 1+M^2) (by positivity) hA).trans
      (by dsimp [K];linarith only [hD])

/-- Absolute integrability of the smoothed Mellin transform. -/
theorem smoothed_transform_integrable {a b δ : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (hb : b ≤ 4) (hd : 0 < δ) (B : ℝ) : Integrable (𝓕 (boxMean δ (truncatedPhase a b B))) := by
  let F := boxMean δ (truncatedPhase a b B)
  have hf : Integrable F := (truncatedPhase_integrable a b B).integrable_convolution
    (ContinuousLinearMap.mul ℂ ℂ) (mellinBox_integrable δ)
  have hfc : Continuous (𝓕 F) := VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
    (innerSL ℝ).continuous₂ hf
  let M := 1+10*Real.exp 20*|B|
  have hm : 1 ≤ M := le_add_of_nonneg_right (by positivity)
  have hip : 1 ≤ 2*Real.pi := by linarith [Real.pi_gt_three]
  have hfreq (t : ℝ) : |t| ≤ |2*Real.pi*t| := by
    rw [abs_mul,abs_of_pos (by positivity : 0 < 2*Real.pi)]
    exact le_mul_of_one_le_left (abs_nonneg _) hip
  have hiF : Integrable (𝓕 F) := by
    apply integrable_with_tail hfc.aestronglyMeasurable (A:=4) (D:=8/δ) (by norm_num) (by positivity) hm
    · intro t
      rw [show F=boxMean δ (truncatedPhase a b B) from rfl,smoothed_fourier hab,norm_mul]
      have h := intervalIntegral.norm_integral_le_of_norm_le_const
        (a:=a) (b:=b) (C:=1) (f:=mellinWave B (2*Real.pi*t))
        (fun y _ => (mellinWave_norm ..).le)
      have hk : ‖mellinKernel a b B (2*Real.pi*t)‖ ≤ 4 := by
        exact h.trans (by rw [one_mul,abs_of_nonneg (sub_nonneg.mpr hab)];linarith)
      exact (mul_le_mul hk (mellinBox_norm hd t) (norm_nonneg _) (by norm_num)).trans_eq (mul_one _)
    · intro t ht
      have htp : 0 < |t| := zero_lt_one.trans_le (hm.trans ht)
      have hw := htp.trans_le (hfreq t)
      have hh : 10*Real.exp 20*|B| ≤ |2*Real.pi*t| := by
        exact (show _ ≤ M by dsimp [M];linarith).trans (ht.trans (hfreq t))
      have hk := mellinKernel_tail hab hb hw hh
      rw [show F=boxMean δ (truncatedPhase a b B) from rfl,smoothed_fourier hab,norm_mul]
      have hprod := mul_le_mul hk (mellinBox_decay hd (abs_pos.mp htp)) (norm_nonneg _) (by positivity)
      have hs : t^2 ≤ |2*Real.pi*t|^2 := by
        rw [←sq_abs t]
        exact pow_le_pow_left₀ (abs_nonneg _) (hfreq t) 2
      apply (mul_le_mul hprod hs (sq_nonneg _) (by positivity)).trans_eq
      field_simp [hw.ne',hd.ne']
  exact hiF

theorem mellinMultiplier_integrable {a b δ : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (hb : b ≤ 4) (hd : 0 < δ) (B : ℝ) :
    Integrable (fun t => mellinKernel a b B (2*Real.pi*t)*𝓕 (mellinBox δ) t) :=
  (smoothed_transform_integrable ha hab hb hd B).congr
    (Filter.Eventually.of_forall (smoothed_fourier hab δ B))

/-- Ordinary Fourier inversion of the smoothed sharp Mellin window. -/
theorem smoothed_inversion {a b δ : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 4) (hd : 0 < δ)
    (B x : ℝ) :
    boxMean δ (truncatedPhase a b B) x = ∫ t : ℝ,
      Complex.exp (((2*Real.pi*(t*x):ℝ):ℂ)*Complex.I) *
      (mellinKernel a b B (2*Real.pi*t)*𝓕 (mellinBox δ) t) := by
  let F := boxMean δ (truncatedPhase a b B)
  have hf : Integrable F := (truncatedPhase_integrable a b B).integrable_convolution
    (ContinuousLinearMap.mul ℂ ℂ) (mellinBox_integrable δ)
  have hc : Continuous F := boxMean_continuous hd (truncatedPhase_integrable ..)
  have hiF := smoothed_transform_integrable ha hab hb hd B
  have hinv := hf.fourierInv_fourier_eq hiF (hc.continuousAt (x:=x))
  change F x = _
  rw [←hinv,Real.fourierInv_eq']
  simp only [Real.inner_apply,smul_eq_mul,F,smoothed_fourier hab]

end KawadaWooley.QuinticFengLiu
end
end

section
namespace KawadaWooley.QuinticFengLiu
open Finset MeasureTheory
open scoped Classical
noncomputable section

def dirichletWave (n : ℕ) (t : ℝ) : ℂ :=
  Complex.exp (((Real.log n:ℂ)*Complex.I)*t)

private theorem wave_pair (m n : ℕ) (t : ℝ) :
    dirichletWave m t*star (dirichletWave n t) =
      Complex.exp ((((Real.log m-Real.log n:ℝ):ℂ)*Complex.I)*t) := by
  simp only [dirichletWave,Complex.star_def,←Complex.exp_conj,←Complex.exp_add,map_mul,
    Complex.conj_ofReal,Complex.conj_I,Complex.ofReal_sub]
  congr 1
  ring

theorem hybrid_energy (S : Finset ℕ) (a : ℕ → ℂ) (T : ℝ) :
    ((∫ t in (-T)..T, ‖∑ n ∈ S,a n*dirichletWave n t‖^2 : ℝ):ℂ) =
      ∑ m ∈ S,∑ n ∈ S,(a m*star (a n))*hybridKernel T (Real.log m-Real.log n) := by
  let F (m n : ℕ) (t : ℝ) := (a m*star (a n))*
    Complex.exp ((((Real.log m-Real.log n:ℝ):ℂ)*Complex.I)*t)
  have hF (m n : ℕ) : Continuous (F m n) := by dsimp [F]; fun_prop
  have hpoint (t : ℝ) : ((‖∑ n ∈ S,a n*dirichletWave n t‖^2:ℝ):ℂ) =
      ∑ m ∈ S,∑ n ∈ S,F m n t := by
    rw [Complex.ofReal_pow,←Complex.mul_conj']
    change _ * star _ = _
    rw [star_sum,sum_mul_sum]
    apply sum_congr rfl
    intro m _
    apply sum_congr rfl
    intro n _
    simp only [star_mul,F,←wave_pair]
    ring
  rw [←intervalIntegral.integral_ofReal]
  simp_rw [hpoint]
  rw [intervalIntegral.integral_finsetSum]
  · apply sum_congr rfl
    intro m _
    rw [intervalIntegral.integral_finsetSum]
    · apply sum_congr rfl
      intro n _
      exact intervalIntegral.integral_const_mul ..
    · intro n _
      exact (hF m n).intervalIntegrable ..
  · intro m _
    exact (continuous_finsetSum _ (fun n _ => hF m n)).intervalIntegrable ..

private theorem char_pair {q : ℕ} [NeZero q] (m n : ℕ) (hn : Nat.Coprime n q) :
    (∑ χ : DirichletCharacter ℂ q,χ (m:ZMod q)*star (χ (n:ZMod q))) =
      if n ≡ m [MOD q] then (q.totient:ℂ) else 0 := by
  have hu := (ZMod.isUnit_iff_coprime n q).mpr hn
  have hs (χ : DirichletCharacter ℂ q) : star (χ (n:ZMod q))=χ (n:ZMod q)⁻¹ := by
    obtain ⟨u,he⟩ := hu
    rw [←he,Complex.star_def,←Complex.inv_eq_conj (χ.unit_norm_eq_one u)]
    symm
    apply eq_inv_of_mul_eq_one_left
    rw [←map_mul,(ZMod.inv_mul_eq_one_of_isUnit u.isUnit _).mpr rfl,map_one]
  calc
    _ = ∑ χ : DirichletCharacter ℂ q,χ (n:ZMod q)⁻¹*χ (m:ZMod q) := by
      apply sum_congr rfl
      intro χ _
      rw [hs,mul_comm]
    _ = _ := by simp only [DirichletCharacter.sum_char_inv_mul_char_eq ℂ hu,ZMod.natCast_eq_natCast_iff]

/-- The sum over all characters leaves precisely the pairs in the same
residue class. The real frequency variable is integrated on the full interval. -/
theorem hybrid_gram {q : ℕ} [NeZero q] (S : Finset ℕ) (a : ℕ → ℂ) (T : ℝ)
    (hcop : ∀ n ∈ S,Nat.Coprime n q) :
    ((∑ χ : DirichletCharacter ℂ q, ∫ t in (-T)..T,
      ‖∑ n ∈ S,(a n*χ (n:ZMod q))*dirichletWave n t‖^2:ℝ):ℂ) =
      ∑ m ∈ S,∑ n ∈ S, if n ≡ m [MOD q] then
        (q.totient:ℂ)*(a m*star (a n))*hybridKernel T (Real.log m-Real.log n) else 0 := by
  rw [Complex.ofReal_sum]
  simp_rw [hybrid_energy]
  rw [sum_comm]
  apply sum_congr rfl
  intro m _
  rw [sum_comm]
  apply sum_congr rfl
  intro n hn
  let c := (a m*star (a n))*hybridKernel T (Real.log m-Real.log n)
  calc
    _ = c*∑ χ : DirichletCharacter ℂ q,χ (m:ZMod q)*star (χ (n:ZMod q)) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro χ _
      simp only [c,star_mul]
      ring
    _ = _ := by rw [char_pair m n (hcop n hn)]; split_ifs <;> dsimp [c] <;> ring

end
end KawadaWooley.QuinticFengLiu
end

section
namespace KawadaWooley.QuinticFengLiu
open Finset
noncomputable section
open scoped Classical

/-- The nonzero separations in a single residue class are integral multiples
of the modulus. At each separation there are at most two possible integers. -/
theorem reciprocal_row {q N m : ℕ} (hq : 0<q) (hm : m≤N) :
    let B := (Icc 1 N).filter (fun n => n≠m ∧ n ≡ m [MOD q])
    (∑ n ∈ B, (((Nat.dist n m):ℕ):ℝ)⁻¹) ≤ (2/(q:ℝ))*(1+Real.log N) := by
  let B := (Icc 1 N).filter (fun n => n≠m ∧ n ≡ m [MOD q])
  let k (n : ℕ) := Nat.dist n m / q
  have hdist (n : ℕ) (hn : n∈B) : q*(k n)=Nat.dist n m := by
    obtain ⟨_,hne,hmod⟩ := mem_filter.mp hn
    apply Nat.mul_div_cancel'
    rcases le_total n m with h | h
    · rw [Nat.dist_eq_sub_of_le h]
      exact (Nat.modEq_iff_dvd' h).mp hmod
    · rw [Nat.dist_eq_sub_of_le_right h]
      exact (Nat.modEq_iff_dvd' h).mp hmod.symm
  have hkn (n : ℕ) (hn : n∈B) : k n∈Icc 1 N := by
    have hnN := (mem_Icc.mp (mem_filter.mp hn).1).2
    have hh := hdist n hn
    have hn' := (mem_filter.mp hn).2.1
    have hk : k n≠0 := by
      intro he
      rw [he,mul_zero] at hh
      exact hn' (Nat.eq_of_dist_eq_zero hh.symm)
    exact mem_Icc.mpr ⟨by omega,(Nat.div_le_self ..).trans (by unfold Nat.dist;omega)⟩
  have hsmall (j : ℕ) : (B.filter (fun n => k n=j)).card≤2 := by
    have hin : B.filter (fun n => k n=j) ⊆ {m-q*j,m+q*j} := by
      intro n hn
      obtain ⟨hB,hkj⟩ := mem_filter.mp hn
      have h := hdist n hB
      rw [hkj,Nat.dist] at h
      simp only [mem_insert,mem_singleton]
      omega
    exact (card_le_card hin).trans Finset.card_le_two
  change (∑ n∈B,((Nat.dist n m:ℕ):ℝ)⁻¹)≤_
  calc _ = ∑ j∈Icc 1 N, ∑ n∈B.filter (fun n => k n=j),((Nat.dist n m:ℕ):ℝ)⁻¹ :=
             (sum_fiberwise_of_maps_to hkn _).symm
       _ ≤ ∑ j∈Icc 1 N,(2/(q:ℝ))*(j:ℝ)⁻¹ := by
         apply sum_le_sum fun j hj => ?_
         calc _ = ∑ _n∈B.filter (fun n => k n=j),((q:ℝ)*(j:ℝ))⁻¹ := by
                    apply sum_congr rfl fun n hn => ?_
                    obtain ⟨hB,hkj⟩ := mem_filter.mp hn
                    rw [←hdist n hB,hkj,Nat.cast_mul]
              _ = ((B.filter (fun n => k n=j)).card:ℝ)*((q:ℝ)*(j:ℝ))⁻¹ := by simp
              _ ≤ (2:ℝ)*((q:ℝ)*(j:ℝ))⁻¹ :=
                    mul_le_mul_of_nonneg_right (by exact_mod_cast hsmall j) (by positivity)
              _ = _ := by rw [mul_inv_rev];ring
       _ = (2/(q:ℝ))*(harmonic N:ℝ) := by simp [harmonic_eq_sum_Icc,mul_sum]
       _ ≤ _ := mul_le_mul_of_nonneg_left (harmonic_le_one_add_log N) (by positivity)

end
end KawadaWooley.QuinticFengLiu
end

section
namespace KawadaWooley.QuinticFengLiu
open Finset
open scoped Classical
noncomputable section

def hybridWeight (T : ℝ) (N q m n : ℕ) : ℝ :=
  (if n=m then 2*T else 0) +
    (if n≠m ∧ n ≡ m [MOD q] then 2*N*((Nat.dist n m:ℕ):ℝ)⁻¹ else 0)

theorem hybridWeight_nonneg {T : ℝ} (hT : 0≤T) (N q m n : ℕ) :
    0≤hybridWeight T N q m n := by
  unfold hybridWeight
  split_ifs <;> positivity

theorem hybridWeight_symm (T : ℝ) (N q m n : ℕ) :
    hybridWeight T N q m n=hybridWeight T N q n m := by
  simp only [hybridWeight,(eq_comm : n=m ↔ m=n),(ne_comm : n≠m ↔ m≠n),
    Nat.ModEq.comm (a:=n) (b:=m),Nat.dist_comm n m]

theorem hybridWeight_rows {T : ℝ} (hT : 0≤T) {N q : ℕ} (hq : 0<q) (S : Finset ℕ)
    (hS : S ⊆ Icc 1 N) {m : ℕ} (hm : m∈S) :
    (∑ n∈S,hybridWeight T N q m n) ≤ 2*T+(2*N)*((2/(q:ℝ))*(1+Real.log N)) := by
  have h₁ := hS hm
  apply (sum_le_sum_of_subset_of_nonneg hS (fun n _ _ => hybridWeight_nonneg hT N q m n)).trans
  have hrow := reciprocal_row hq (mem_Icc.mp h₁).2
  unfold hybridWeight
  rw [sum_add_distrib]
  simp only [sum_ite_eq',h₁,ite_true]
  apply add_le_add le_rfl
  rw [←sum_filter]
  simpa only [mul_sum] using mul_le_mul_of_nonneg_left hrow (show 0≤2*(N:ℝ) by positivity)

private theorem abs_log_separation {m n N : ℕ} (hm : 0 < m) (hn : 0 < n)
    (hmN : m≤N) (hnN : n≤N) (hne : m≠n) :
    (Nat.dist m n:ℝ) ≤ N*|Real.log m-Real.log n| := by
  rcases lt_or_gt_of_ne hne with h|h
  · have hl : (m:ℝ)<n := by exact_mod_cast h
    have hmp : 0<(m:ℝ) := by exact_mod_cast hm
    rw [Nat.dist_eq_sub_of_le h.le,Nat.cast_sub h.le,abs_sub_comm,
      abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log hmp hl.le))]
    exact log_separation hmp hl (by exact_mod_cast hnN)
  · have hl : (n:ℝ) < m := by exact_mod_cast h
    have hnp : 0<(n:ℝ) := by exact_mod_cast hn
    rw [Nat.dist_eq_sub_of_le_right h.le,Nat.cast_sub h.le,
      abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log hnp hl.le))]
    exact log_separation hnp hl (by exact_mod_cast hmN)

theorem hybridKernel_le_weight {T : ℝ} (hT : 0≤T) {N q m n : ℕ}
    (hm : m∈Icc 1 N) (hn : n∈Icc 1 N) (hmod : n ≡ m [MOD q]) :
    ‖hybridKernel T (Real.log m-Real.log n)‖ ≤ hybridWeight T N q m n := by
  by_cases h : n=m
  · subst n
    simp [hybridWeight,hybridKernel]
    rw [←Complex.ofReal_add,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (add_nonneg hT hT)]
    linarith
  have hmp : 0<(m:ℝ) := by exact_mod_cast (mem_Icc.mp hm).1
  have hnp : 0<(n:ℝ) := by exact_mod_cast (mem_Icc.mp hn).1
  have hlog : Real.log m-Real.log n≠0 := sub_ne_zero.mpr (fun he => h (by
    exact_mod_cast ((Real.log_injOn_pos hmp hnp he).symm)))
  have hd : (0:ℝ)<Nat.dist n m := by
    exact_mod_cast Nat.pos_of_ne_zero (fun he => h (Nat.eq_of_dist_eq_zero he))
  have hsep := abs_log_separation (mem_Icc.mp hm).1 (mem_Icc.mp hn).1
    (mem_Icc.mp hm).2 (mem_Icc.mp hn).2 (Ne.symm h)
  rw [Nat.dist_comm m n] at hsep
  simp only [hybridWeight,h,hmod,ne_eq,not_false_eq_true,and_self,ite_true,ite_false,zero_add]
  apply (hybridKernel_norm hlog).trans
  rw [←div_eq_mul_inv]
  apply (div_le_div_iff₀ (abs_pos.mpr hlog) hd).mpr
  linarith only [hsep]

/-- The elementary Schur bound for a finite symmetric nonnegative kernel. -/
theorem symmetric_schur (S : Finset ℕ) (x : ℕ → ℝ) (K : ℕ → ℕ → ℝ) (R : ℝ)
    (hk : ∀ i j,0≤K i j) (hs : ∀ i j,K i j=K j i)
    (hr : ∀ i∈S,(∑ j∈S,K i j)≤R) :
    (∑ i∈S,∑ j∈S,x i*x j*K i j) ≤ R*∑ i∈S,(x i)^2 := by
  have hswap : (∑ i∈S,∑ j∈S,x j^2*K i j) = ∑ i∈S,∑ j∈S,x i^2*K i j := by
    rw [sum_comm]
    exact sum_congr rfl (fun i _ => sum_congr rfl (fun j _ => by rw [hs j i]))
  have hsq : (∑ i∈S,∑ j∈S,x i^2*K i j) ≤ R*(∑ i∈S,x i^2) := by
    rw [mul_sum]
    apply sum_le_sum
    intro i hi
    rw [←mul_sum,mul_comm R]
    exact mul_le_mul_of_nonneg_left (hr i hi) (sq_nonneg _)
  have htwo : 2*(∑ i∈S,∑ j∈S,x i*x j*K i j) ≤
      (∑ i∈S,∑ j∈S,x i^2*K i j)+(∑ i∈S,∑ j∈S,x j^2*K i j) := by
    simp only [mul_sum,←sum_add_distrib]
    apply sum_le_sum
    intro i _
    apply sum_le_sum
    intro j _
    nlinarith only [mul_nonneg (sq_nonneg (x i-x j)) (hk i j)]
  rw [hswap] at htwo
  linarith only [htwo,hsq]

end
end KawadaWooley.QuinticFengLiu
end

section
namespace KawadaWooley.QuinticFengLiu
open Finset MeasureTheory
open scoped Classical
noncomputable section

/-- An unweighted fixed-modulus hybrid large sieve. It applies to every
finite coefficient sequence supported on units in the stated interval. -/
theorem fixed_modulus_mean {q : ℕ} [NeZero q] {N : ℕ} {T : ℝ} (hT : 0≤T)
    (S : Finset ℕ) (hS : S⊆Icc 1 N) (hcop : ∀ n∈S,Nat.Coprime n q) (a : ℕ → ℂ) :
    (∑ χ : DirichletCharacter ℂ q, ∫ t in (-T)..T,
      ‖∑ n ∈ S,(a n*χ (n:ZMod q))*dirichletWave n t‖^2) ≤
      (2*q*T+4*N*(1+Real.log N))*∑ n ∈ S,‖a n‖^2 := by
  let W := hybridWeight T N q
  let R := 2*T+(2*N)*((2/(q:ℝ))*(1+Real.log N))
  let V : ℝ := ∑ χ : DirichletCharacter ℂ q, ∫ t in (-T)..T,
    ‖∑ n ∈ S,(a n*χ (n:ZMod q))*dirichletWave n t‖^2
  have hV : 0 ≤ V := sum_nonneg (fun _ _ => intervalIntegral.integral_nonneg
    (by linarith : -T≤T) (fun _ _ => sq_nonneg _))
  have hq : 0<q := NeZero.pos q
  have hqr : (0:ℝ)<q := Nat.cast_pos.mpr hq
  have hsch := symmetric_schur S (fun n => ‖a n‖) W R (hybridWeight_nonneg hT N q)
    (hybridWeight_symm T N q) (fun _ hm => hybridWeight_rows hT hq S hS hm)
  have htot : (q.totient:ℝ)*R ≤ 2*q*T+4*N*(1+Real.log N) := by
    have ht : (q.totient:ℝ) ≤ q := by exact_mod_cast Nat.totient_le q
    calc (q.totient:ℝ)*R ≤ q*R := mul_le_mul_of_nonneg_right ht (by dsimp [R]; positivity)
         _ = _ := by dsimp [R];field_simp;ring
  calc V = ‖(V:ℂ)‖ := by simp only [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hV]
       _ ≤ ∑ m ∈ S, ∑ n ∈ S,(q.totient:ℝ)*(‖a m‖*‖a n‖*W m n) := by
         rw [show (V:ℂ)=_ from hybrid_gram S a T hcop]
         apply (norm_sum_le _ _).trans
         apply sum_le_sum
         intro m hm
         apply (norm_sum_le _ _).trans
         apply sum_le_sum
         intro n hn
         by_cases he : n ≡ m [MOD q]
         · simp only [if_pos he,norm_mul,norm_star,Complex.norm_natCast]
           rw [mul_assoc]
           exact mul_le_mul_of_nonneg_left
             (mul_le_mul_of_nonneg_left (hybridKernel_le_weight hT (hS hm) (hS hn) he)
               (by positivity)) (Nat.cast_nonneg _)
         · simp only [if_neg he,norm_zero]
           exact mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (by positivity) (hybridWeight_nonneg hT N q m n))
       _ = (q.totient:ℝ)*(∑ m ∈ S,∑ n ∈ S,‖a m‖*‖a n‖*W m n) := by simp only [mul_sum]
       _ ≤ (q.totient:ℝ)*(R*∑ n ∈ S,‖a n‖^2) := mul_le_mul_of_nonneg_left hsch (Nat.cast_nonneg _)
       _ ≤ _ := by rw [←mul_assoc];exact mul_le_mul_of_nonneg_right htot (sum_nonneg fun _ _ => sq_nonneg _)

end
end KawadaWooley.QuinticFengLiu
end

section
noncomputable section
namespace KawadaWooley.QuinticFengLiu
open Finset MeasureTheory Set
open scoped Classical

private theorem mixed_cauchy {ι : Type*} (s : Finset ι) {l r U V : ℝ} (hl : l ≤ r)
    (F G : ι → ℝ → ℝ) (hF : ∀ i,Continuous (F i)) (hG : ∀ i,Continuous (G i))
    (h₁ : (∑ i∈s,∫ x in l..r,(F i x)^2) ≤ U)
    (h₂ : (∑ i∈s,∫ x in l..r,(G i x)^2) ≤ V) :
    (∑ i∈s,∫ x in l..r,F i x*G i x) ≤ Real.sqrt (U*V) := by
  let S := ∑ i∈s,∫ x in l..r,F i x*G i x
  have hquad (z : ℝ) : 0 ≤ U*(z*z)+(-2*S)*z+V := by
    have hpoint (i : ι) : 0 ≤ (z*z)*(∫ x in l..r,(F i x)^2) +
        (-2*z)*(∫ x in l..r,F i x*G i x)+(∫ x in l..r,(G i x)^2) := by
      have hp : 0 ≤ ∫ x in l..r,(z*F i x-G i x)^2 :=
        intervalIntegral.integral_nonneg hl (fun _ _ => sq_nonneg _)
      have hrewrite (x : ℝ) : (z*F i x-G i x)^2 =
          (z*z)*(F i x)^2+(-2*z)*(F i x*G i x)+(G i x)^2 := by ring
      simp_rw [hrewrite] at hp
      have hf : Continuous (fun x => (z*z)*(F i x)^2) := continuous_const.mul ((hF i).pow 2)
      have hg : Continuous (fun x => (-2*z)*(F i x*G i x)) := continuous_const.mul ((hF i).mul (hG i))
      have hi₁ : IntervalIntegrable (fun x => (z*z)*(F i x)^2+(-2*z)*(F i x*G i x)) volume l r :=
        (hf.add hg).intervalIntegrable ..
      have hi₂ : IntervalIntegrable (fun x => (G i x)^2) volume l r := ((hG i).pow 2).intervalIntegrable ..
      rw [intervalIntegral.integral_add hi₁ hi₂,
        intervalIntegral.integral_add (hf.intervalIntegrable ..) (hg.intervalIntegrable ..),
        intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul] at hp
      exact hp
    have hp := sum_nonneg (s:=s) (fun i _ => hpoint i)
    rw [sum_add_distrib,sum_add_distrib,←mul_sum,←mul_sum] at hp
    have he := mul_le_mul_of_nonneg_left h₁ (mul_self_nonneg z)
    dsimp [S]
    linarith only [hp,he,h₂]
  have hd := discrim_le_zero hquad
  have hs : S^2 ≤ U*V := by unfold discrim at hd;nlinarith only [hd]
  exact (le_abs_self S).trans ((Real.sqrt_sq_eq_abs S) ▸ Real.sqrt_le_sqrt hs)

def characterPolynomial {q : ℕ} (χ : DirichletCharacter ℂ q) (s : Finset ℕ)
    (a : ℕ → ℂ) (t : ℝ) := ∑ n∈s,(a n*χ (n:ZMod q))*dirichletWave n t

theorem characterPolynomial_continuous {q : ℕ} (χ : DirichletCharacter ℂ q) (s : Finset ℕ)
    (a : ℕ → ℂ) : Continuous (characterPolynomial χ s a) := by
  unfold characterPolynomial dirichletWave
  fun_prop

theorem hybrid_bilinear {q M N : ℕ} [NeZero q] {T : ℝ} (hT : 0 ≤ T)
    (s u : Finset ℕ) (hs : s⊆Finset.Icc 1 M) (hu : u⊆Finset.Icc 1 N)
    (hsm : ∀ n∈s,Nat.Coprime n q) (hum : ∀ n∈u,Nat.Coprime n q) (a b : ℕ → ℂ) :
    (∑ χ : DirichletCharacter ℂ q, ∫ t in (-T)..T,
      ‖characterPolynomial χ s a t‖ * ‖characterPolynomial χ u b t‖) ≤
        Real.sqrt (((2*q*T+4*M*(1+Real.log M))*∑ m∈s,‖a m‖^2) *
          ((2*q*T+4*N*(1+Real.log N))*∑ n∈u,‖b n‖^2)) := by
  apply mixed_cauchy univ (by linarith : -T ≤ T)
    (fun χ t => ‖characterPolynomial χ s a t‖) (fun χ t => ‖characterPolynomial χ u b t‖)
    (fun χ => (characterPolynomial_continuous χ s a).norm)
    (fun χ => (characterPolynomial_continuous χ u b).norm)
  · exact fixed_modulus_mean hT s hs hsm a
  · exact fixed_modulus_mean hT u hu hum b

end KawadaWooley.QuinticFengLiu
end
end

section
noncomputable section
namespace KawadaWooley.QuinticFengLiu
open MeasureTheory Finset
open scoped Classical

def characterRow (q N : ℕ) (S : ℝ) := 2*q*(2*Real.pi*S)+4*N*(1+Real.log N)

theorem characterRow_nonneg (q N : ℕ) {S : ℝ} (hS : 0 ≤ S) : 0 ≤ characterRow q N S := by
  unfold characterRow
  positivity

theorem characterRow_grow (q N : ℕ) {S R : ℝ} (hS : 0 < S) (hR : S ≤ R) :
    characterRow q N R ≤ (R/S)*characterRow q N S := by
  have hc : 1 ≤ R/S := (one_le_div hS).mpr hR
  have hp : 0 ≤ 4*(N:ℝ)*(1+Real.log N) := by positivity
  have h := mul_le_mul_of_nonneg_right hc hp
  unfold characterRow
  calc 2*q*(2*Real.pi*R)+4*N*(1+Real.log N) ≤
         2*q*(2*Real.pi*R)+(R/S)*(4*N*(1+Real.log N)) := by simpa only [one_mul] using add_le_add le_rfl h
       _ = _ := by field_simp [hS.ne']

def characterProduct {q : ℕ} [NeZero q] (s u : Finset ℕ) (a b : ℕ → ℂ) (t : ℝ) : ℝ :=
  ∑ χ : DirichletCharacter ℂ q, ‖characterPolynomial χ s a t‖*‖characterPolynomial χ u b t‖

theorem characterProduct_continuous {q : ℕ} [NeZero q] (s u : Finset ℕ) (a b : ℕ → ℂ) :
    Continuous (characterProduct (q:=q) s u a b) :=
  continuous_finsetSum _ (fun χ _ => (characterPolynomial_continuous χ s a).norm.mul
    (characterPolynomial_continuous χ u b).norm)

def hybridTotal (q M N : ℕ) (S A B : ℝ) :=
  Real.sqrt ((characterRow q M S*A)*(characterRow q N S*B))

/-- Growth of the character first moment at the Fourier frequency 2πt.
The coefficient energy only enters at the reference radius S. -/
theorem characterProduct_growth {q M N : ℕ} [NeZero q] {S R : ℝ} (hS : 0 < S) (hR : S ≤ R)
    (s u : Finset ℕ) (hs : s⊆Icc 1 M) (hu : u⊆Icc 1 N)
    (hsm : ∀ n∈s,Nat.Coprime n q) (hum : ∀ n∈u,Nat.Coprime n q) (a b : ℕ → ℂ) :
    (∫ t in (-R)..R,characterProduct (q:=q) s u a b (2*Real.pi*t)) ≤
      hybridTotal q M N S (∑ n∈s,‖a n‖^2) (∑ n∈u,‖b n‖^2) * (R/S) := by
  let c := 2*Real.pi
  let A := ∑ n∈s,‖a n‖^2
  let B := ∑ n∈u,‖b n‖^2
  have ha : 0 ≤ A := sum_nonneg fun _ _ => sq_nonneg _
  have hb : 0 ≤ B := sum_nonneg fun _ _ => sq_nonneg _
  have hc : 1 ≤ c := by dsimp [c];linarith [Real.pi_gt_three]
  have hc' := zero_lt_one.trans_le hc
  have hR' := hS.trans_le hR
  have hmn := hybrid_bilinear (q:=q) (T:=c*R) (by positivity) s u hs hu hsm hum a b
  have hraw : (∫ t in (-(c*R))..(c*R),characterProduct (q:=q) s u a b t) ≤ hybridTotal q M N R A B := by
    unfold characterProduct
    rw [intervalIntegral.integral_finsetSum]
    · exact hmn
    · intro χ _
      exact (((characterPolynomial_continuous χ s a).norm).mul
        (characterPolynomial_continuous χ u b).norm).intervalIntegrable ..
  have hg : hybridTotal q M N R A B ≤ (R/S)*hybridTotal q M N S A B := by
    let z := R/S
    have hz : 0 ≤ z := div_nonneg hR'.le hS.le
    have h₁ := mul_le_mul_of_nonneg_right (characterRow_grow q M hS hR) ha
    have h₂ := mul_le_mul_of_nonneg_right (characterRow_grow q N hS hR) hb
    have hprod := mul_le_mul h₁ h₂ (mul_nonneg (characterRow_nonneg q N hR'.le) hb)
      (mul_nonneg (mul_nonneg hz (characterRow_nonneg q M hS.le)) ha)
    have he : (z*characterRow q M S*A)*(z*characterRow q N S*B) =
        z^2*((characterRow q M S*A)*(characterRow q N S*B)) := by ring
    unfold hybridTotal
    apply (Real.sqrt_le_sqrt hprod).trans_eq
    rw [he,Real.sqrt_mul (sq_nonneg z),Real.sqrt_sq hz]
  change (∫ t in (-R)..R,characterProduct (q:=q) s u a b (c*t)) ≤ _
  rw [intervalIntegral.integral_comp_mul_left _ hc'.ne',mul_neg,smul_eq_mul]
  apply (mul_le_mul_of_nonneg_left (hraw.trans hg) (inv_nonneg.mpr hc'.le)).trans
  have hw : 0 ≤ (R/S)*hybridTotal q M N S A B := mul_nonneg (div_nonneg hR'.le hS.le) (Real.sqrt_nonneg _)
  exact ((mul_le_mul_of_nonneg_right ((inv_le_one₀ hc').mpr hc) hw).trans_eq (one_mul _)).trans_eq (mul_comm ..)

end KawadaWooley.QuinticFengLiu
end
end

section
noncomputable section
namespace KawadaWooley.QuinticFengLiu
open MeasureTheory Set Filter

/-- Integrate a bounded multiple of a nonnegative function over a smaller
interval using the total mass on a containing interval. -/
theorem frequency_interval_majorant {a b c d L : ℝ} {F G : ℝ → ℝ}
    (hca : c ≤ a) (hab : a ≤ b) (hbd : b ≤ d) (hL : 0 ≤ L)
    (hf : Continuous F) (hg : Continuous G) (hpos : ∀ t,0 ≤ G t)
    (hpoint : ∀ t∈Icc a b,F t ≤ L*G t) :
    (∫ t in a..b,F t) ≤ L*(∫ t in c..d,G t) := by
  have hsmall := intervalIntegral.integral_mono_on (μ:=volume) hab (hf.intervalIntegrable ..)
    ((continuous_const.mul hg).intervalIntegrable ..) hpoint
  change (∫ t in a..b,F t) ≤ ∫ t in a..b,L*G t at hsmall
  rw [intervalIntegral.integral_const_mul] at hsmall
  apply hsmall.trans
  exact mul_le_mul_of_nonneg_left (intervalIntegral.integral_mono_interval hca hab hbd
    (Eventually.of_forall hpos) (hg.intervalIntegrable ..)) hL

/-- A linearly growing frequency mean loses one constant per dyadic annulus
after multiplication by the reciprocal-frequency kernel. -/
theorem frequency_bands {S H A D : ℝ} (hS : 0 < S) (hA : 0 ≤ A) (hD : 0 ≤ D)
    (F G : ℝ → ℝ) (hf : Continuous F) (hg : Continuous G) (hpos : ∀ t,0 ≤ G t)
    (hmean : ∀ R,S ≤ R → (∫ t in (-R)..R,G t) ≤ H*(R/S))
    (hcore : ∀ t∈Icc (-S) S,F t ≤ A*G t)
    (htail : ∀ t,S ≤ |t| → F t ≤ D/|t| * G t) (k : ℕ) :
    (∫ t in (-(2^k*S))..(2^k*S),F t) ≤ A*H+k*(4*D*H/S) := by
  have hH : 0 ≤ H := by
    have hh := hmean S le_rfl
    rw [div_self hS.ne',mul_one] at hh
    exact (intervalIntegral.integral_nonneg (neg_le_self hS.le) (fun t _ => hpos t)).trans hh
  induction k with
  | zero =>
    simp only [pow_zero,one_mul,Nat.cast_zero,zero_mul,add_zero]
    have hh := hmean S le_rfl
    rw [div_self hS.ne',mul_one] at hh
    exact (frequency_interval_majorant le_rfl (neg_le_self hS.le) le_rfl hA hf hg hpos hcore).trans
      (mul_le_mul_of_nonneg_left hh hA)
  | succ k ih =>
    let R := (2:ℝ)^k*S
    have hr : 0 < R := by dsimp [R];positivity
    have hsr : S ≤ R := le_mul_of_one_le_left hS.le (one_le_pow₀ (by norm_num))
    have he : (2:ℝ)^(k+1)*S = 2*R := by dsimp [R];rw [pow_succ];ring
    have bound (a b : ℝ) (ha : -(2*R) ≤ a) (hab : a ≤ b) (hb : b ≤ 2*R)
        (hout : ∀ t∈Icc a b,R ≤ |t|) : (∫ t in a..b,F t) ≤ 2*D*H/S := by
      have hh := frequency_interval_majorant ha hab hb (div_nonneg hD hr.le) hf hg hpos (fun t ht =>
        (htail t (hsr.trans (hout t ht))).trans
          (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left hD hr (hout t ht)) (hpos t)))
      apply (hh.trans (mul_le_mul_of_nonneg_left (hmean _ (by linarith)) (div_nonneg hD hr.le))).trans_eq
      field_simp [hr.ne',hS.ne']
      <;> ring
    have left := bound (-(2*R)) (-R) le_rfl (by linarith) (by linarith) (fun t ht =>
      (show R ≤ -t by linarith only [ht.2]).trans (neg_le_abs t))
    have right := bound R (2*R) (by linarith) (by linarith) le_rfl (fun t ht =>
      ht.1.trans (le_abs_self t))
    rw [he,←intervalIntegral.integral_add_adjacent_intervals (b:=R) (hf.intervalIntegrable ..)
      (hf.intervalIntegrable ..),←intervalIntegral.integral_add_adjacent_intervals (b:=-R)
        (a:=-(2*R)) (hf.intervalIntegrable ..) (hf.intervalIntegrable ..),Nat.cast_succ]
    change (∫ t in -R..R,F t) ≤ _ at ih
    exact (add_le_add (add_le_add left ih) right).trans_eq (by ring)

end KawadaWooley.QuinticFengLiu
end
end

section
noncomputable section
namespace KawadaWooley.QuinticFengLiu
open MeasureTheory Set Filter
open scoped Topology

/-- Quadratic decay of the kernel on the remaining dyadic annuli, against
a measure whose mass on a symmetric interval grows at most linearly. -/
theorem frequency_tail {R J D U : ℝ} (hR : 0 < R) (hJ : 0 ≤ J) (hD : 0 ≤ D)
    (F G : ℝ → ℝ) (hf : Continuous F) (hg : Continuous G) (hi : Integrable F)
    (hpos : ∀ t,0 ≤ G t) (hmean : ∀ r,R ≤ r → (∫ t in (-r)..r,G t) ≤ J*r)
    (hcore : (∫ t in (-R)..R,F t) ≤ U)
    (htail : ∀ t,R ≤ |t| → F t ≤ D/|t|^2 * G t) :
    (∫ t,F t) ≤ U+8*D*J/R := by
  let A (r : ℝ) := ∫ t in (-r)..r,F t
  have shell (r : ℝ) (hr : R ≤ r) : A (2*r) ≤ A r+4*D*J/r := by
    have hp := hR.trans_le hr
    have bound (a b : ℝ) (ha : -(2*r) ≤ a) (hab : a ≤ b) (hb : b ≤ 2*r)
        (hout : ∀ t∈Icc a b,r ≤ |t|) : (∫ t in a..b,F t) ≤ 2*D*J/r := by
      have hh := frequency_interval_majorant ha hab hb (div_nonneg hD (sq_nonneg r)) hf hg hpos
        (fun t ht => (htail t (hr.trans (hout t ht))).trans (mul_le_mul_of_nonneg_right
          (div_le_div_of_nonneg_left hD (sq_pos_of_pos hp)
            (pow_le_pow_left₀ hp.le (hout t ht) 2)) (hpos t)))
      apply (hh.trans (mul_le_mul_of_nonneg_left (hmean _ (by linarith)) (by positivity))).trans_eq
      field_simp [hp.ne']
      <;> ring
    have left := bound (-(2*r)) (-r) le_rfl (by linarith) (by linarith) (fun t ht =>
      (show r ≤ -t by linarith only [ht.2]).trans (neg_le_abs t))
    have right := bound r (2*r) (by linarith) (by linarith) le_rfl (fun t ht =>
      ht.1.trans (le_abs_self t))
    dsimp [A]
    rw [←intervalIntegral.integral_add_adjacent_intervals (a:=-(2*r)) (b:=r)
      (hf.intervalIntegrable ..) (hf.intervalIntegrable ..),
      ←intervalIntegral.integral_add_adjacent_intervals (a:=-(2*r)) (b:=-r)
      (hf.intervalIntegrable ..) (hf.intervalIntegrable ..)]
    exact (add_le_add (add_le_add left le_rfl) right).trans_eq (by ring)
  have bound (n : ℕ) : A (2^n*R)+8*D*J/(2^n*R) ≤ U+8*D*J/R := by
    induction n with
    | zero => simpa only [pow_zero,one_mul] using add_le_add hcore (le_refl (8*D*J/R))
    | succ n ih =>
      let r := (2:ℝ)^n*R
      have hr : R ≤ r := le_mul_of_one_le_left hR.le (one_le_pow₀ (by norm_num))
      have he : (2:ℝ)^(n+1)*R = 2*r := by dsimp [r]; rw [pow_succ];ring
      rw [he]
      calc A (2*r)+8*D*J/(2*r) ≤ (A r+4*D*J/r)+8*D*J/(2*r) := add_le_add (shell r hr) le_rfl
           _ = A r+8*D*J/r := by ring
           _ ≤ _ := ih
  have ht : Tendsto (fun n : ℕ => (2:ℝ)^n*R) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ)<2)).atTop_mul_const hR
  have hn : Tendsto (fun n : ℕ => -((2:ℝ)^n*R)) atTop atBot := tendsto_neg_atTop_atBot.comp ht
  have hlim := intervalIntegral_tendsto_integral hi hn ht
  apply le_of_tendsto hlim
  exact Eventually.of_forall fun n => (le_add_of_nonneg_right
    (show 0 ≤ 8*D*J/((2:ℝ)^n*R) by positivity)).trans (bound n)

end KawadaWooley.QuinticFengLiu
end
end

section
noncomputable section
namespace KawadaWooley.QuinticFengLiu
open Set MeasureTheory FourierTransform

/-- A radius containing all stationary angular frequencies of the truncated phase. -/
def mellinRadius (B : ℝ) := 1+10*Real.exp 20*|B|

def boxMultiplier (a b B δ t : ℝ) := mellinKernel a b B (2*Real.pi*t) * 𝓕 (mellinBox δ) t

theorem boxMultiplier_continuous {a b δ B : ℝ} (hab : a ≤ b) : Continuous (boxMultiplier a b B δ) := by
  have hi := (truncatedPhase_integrable a b B).integrable_convolution (ContinuousLinearMap.mul ℂ ℂ)
    (mellinBox_integrable δ)
  have hc := VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
    (innerSL ℝ).continuous₂ hi
  change Continuous (𝓕 (boxMean δ (truncatedPhase a b B))) at hc
  exact hc.congr (smoothed_fourier hab δ B)

/-- The absolute weighted frequency integral costs one logarithmic factor
against a linearly growing hybrid mean, uniformly for both signs of B. -/
theorem weighted_frequency {a b δ B E : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 4)
    (hd : 0 < δ) (hE : 0 ≤ E) (k : ℕ) (hk : δ⁻¹ ≤ (2:ℝ)^k*mellinRadius B)
    (G : ℝ → ℝ) (hg : Continuous G) (hp : ∀ t,0 ≤ G t) {K : ℝ} (hK : ∀ t,G t ≤ K)
    (hme : ∀ r,mellinRadius B ≤ r → (∫ t in (-r)..r,G t) ≤ E*(r/mellinRadius B)) :
    (∫ t,‖boxMultiplier a b B δ t‖*G t) ≤ (84+32*k)*E/Real.sqrt (1+|B|) := by
  let S := mellinRadius B
  let R := (2:ℝ)^k*S
  let Z := Real.sqrt (1+|B|)
  let W := boxMultiplier a b B δ
  let F (t : ℝ) := ‖W t‖*G t
  have hS : 0 < S := by dsimp [S,mellinRadius];positivity
  have hR : 0 < R := by dsimp [R];positivity
  have hZ : 0 < Z := Real.sqrt_pos.mpr (by positivity)
  have hZS : Z ≤ S := by
    have hex : 1 ≤ Real.exp 20 := Real.one_le_exp (by norm_num)
    have h₁ : 1+|B| ≤ S := by
      dsimp [S,mellinRadius]
      nlinarith only [mul_le_mul_of_nonneg_right hex (abs_nonneg B),abs_nonneg B]
    apply le_trans _ h₁
    exact Real.sqrt_le_self_iff.mpr (Or.inr (le_add_of_nonneg_right (abs_nonneg _)))
  have hSR : S ≤ R := le_mul_of_one_le_left hS.le (one_le_pow₀ (by norm_num))
  have hc : Continuous F := (boxMultiplier_continuous hab).norm.mul hg
  have hi : Integrable F := (mellinMultiplier_integrable ha hab hb hd B).norm.mul_bdd
    hg.aestronglyMeasurable (Filter.Eventually.of_forall
      (fun t => by simpa only [Real.norm_eq_abs,abs_of_nonneg (hp t)] using hK t))
  have hcore (t : ℝ) (_ : t∈Icc (-S) S) : F t ≤ (20/Z)*G t := by
    apply mul_le_mul_of_nonneg_right _ (hp t)
    unfold W boxMultiplier
    rw [norm_mul]
    exact (mul_le_mul (mellinKernel_uniform ha hab hb ..) (mellinBox_norm hd t)
      (norm_nonneg _) (by positivity)).trans_eq (mul_one _)
  have hfreq (t : ℝ) : |t| ≤ |2*Real.pi*t| := by
    rw [abs_mul,abs_of_pos (by positivity : 0 < 2*Real.pi)]
    exact le_mul_of_one_le_left (abs_nonneg _) (by linarith [Real.pi_gt_three])
  have hker (t : ℝ) (ht : S ≤ |t|) : ‖mellinKernel a b B (2*Real.pi*t)‖ ≤ 8/|t| := by
    have hu := hS.trans_le ht
    apply (mellinKernel_tail hab hb (hu.trans_le (hfreq t)) _).trans
    · exact div_le_div_of_nonneg_left (by norm_num) hu (hfreq t)
    · exact (show 10*Real.exp 20*|B| ≤ S by dsimp [S,mellinRadius];linarith).trans (ht.trans (hfreq t))
  have hbnd (t : ℝ) (ht : S ≤ |t|) : F t ≤ 8/|t| * G t := by
    apply mul_le_mul_of_nonneg_right _ (hp t)
    unfold W boxMultiplier
    rw [norm_mul]
    exact (mul_le_mul (hker t ht) (mellinBox_norm hd t) (norm_nonneg _) (by positivity)).trans_eq (mul_one _)
  have hband := frequency_bands hS (hA:=show 0 ≤ 20/Z by positivity) (hD:=show (0:ℝ) ≤ 8 by norm_num)
    F G hc hg hp hme hcore hbnd k
  have hsquare (t : ℝ) (ht : R ≤ |t|) : F t ≤ (8/δ)/|t|^2 * G t := by
    apply mul_le_mul_of_nonneg_right _ (hp t)
    have hut := hR.trans_le ht
    have hbox := mellinBox_decay hd (abs_pos.mp hut)
    have hden := mul_le_mul_of_nonneg_left (hfreq t) hd.le
    unfold W boxMultiplier
    rw [norm_mul]
    apply (mul_le_mul (hker t (hSR.trans ht)) (hbox.trans (inv_anti₀ (mul_pos hd hut) hden))
      (norm_nonneg _) (by positivity)).trans_eq
    ring
  have hout := frequency_tail hR (div_nonneg hE hS.le) (show 0 ≤ 8/δ by positivity)
    F G hc hg hi hp (fun r hr => (hme r (hSR.trans hr)).trans_eq (by ring)) hband hsquare
  have hlast : 8*(8/δ)*(E/S)/R ≤ 64*E/S := by
    apply (div_le_iff₀ hR).mpr
    calc _ = (64*E/S)*δ⁻¹ := by ring
         _ ≤ _ := mul_le_mul_of_nonneg_left hk (by positivity)
  have hsum : (20/Z)*E+(k:ℝ)*(4*8*E/S)+64*E/S ≤ (84+32*k)*E/Z := by
    have hc₁ := div_le_div_of_nonneg_left hE hZ hZS
    have hc₂ := mul_le_mul_of_nonneg_left hc₁ (show 0 ≤ (32:ℝ)*k+64 by positivity)
    calc _ = (20/Z)*E + (32*(k:ℝ)+64)*(E/S) := by ring
         _ ≤ (20/Z)*E + (32*(k:ℝ)+64)*(E/Z) := add_le_add le_rfl hc₂
         _ = _ := by ring
  exact hout.trans ((add_le_add le_rfl hlast).trans hsum)

end KawadaWooley.QuinticFengLiu
end
end

section
namespace KawadaWooley.QuinticFengLiu
open Set
noncomputable section

def sampleLog (P s : ℝ) : ℝ := Real.log (s/(P/2))
def sampleCut (P : ℝ) (C : ℕ) : ℝ := sampleLog P ((C:ℝ)+1/2)
def sampleWidth (P : ℝ) : ℝ := 1/P^10

/-- Both sharp endpoints lie in the fixed logarithmic integration interval. -/
theorem sampleCut_range {P : ℝ} {B : ℕ} (hP : 32≤P) (hFB : ⌊P⌋₊≤B) (hB : (B:ℝ)≤2*P) :
    0≤ sampleCut P ⌊P⌋₊ ∧ sampleCut P ⌊P⌋₊≤ sampleCut P B ∧ sampleCut P B≤4 := by
  have hp : 0<P/2 := by linarith
  have hf := Nat.lt_floor_add_one P
  have hle : 1≤((⌊P⌋₊:ℝ)+1/2)/(P/2) := (one_le_div hp).mpr (by linarith)
  have hfb := Nat.cast_le (α:=ℝ).mpr hFB
  have hbr : 0<((B:ℝ)+1/2)/(P/2) := div_pos (by positivity) hp
  have hu : ((B:ℝ)+1/2)/(P/2)≤5 := (div_le_iff₀ hp).mpr (by linarith)
  exact ⟨Real.log_nonneg hle, Real.log_le_log (zero_lt_one.trans_le hle)
    (div_le_div_of_nonneg_right (by linarith) hp.le),
    (Real.log_le_sub_one_of_pos hbr).trans (by linarith)⟩

theorem sampleWidth_pos {P : ℝ} (hP : 0<P) : 0<sampleWidth P := by
  dsimp [sampleWidth]; positivity

private theorem sampleWidth_gap {P : ℝ} (hP : 32≤P) : 8*P*sampleWidth P<1/2 := by
  have hp : 1≤P := by linarith
  have hbig : P^2≤P^10 := pow_le_pow_right₀ hp (by decide)
  have hpos : 0<P^10 := by positivity
  unfold sampleWidth
  rw [mul_one_div,div_lt_iff₀ hpos]
  nlinarith only [hbig,mul_nonneg (sub_nonneg.mpr hP) (zero_le_one.trans hp),hP]

/-- Every point within the smoothing width lies on the same side of the
half-integer boundary as the original integer product. -/
theorem sampleCut_side {P : ℝ} {C k : ℕ} (hP : 32≤P) (hC : (C:ℝ)≤2*P)
    (hk : 0<k) (hkp : (k:ℝ)≤8*P) {y : ℝ}
    (hy : y∈Icc (sampleLog P k-sampleWidth P) (sampleLog P k+sampleWidth P)) :
    sampleCut P C<y ↔ C<k := by
  have hp : 0<P := by linarith
  have hc : 0<(C:ℝ)+1/2 := by positivity
  have hk' := Nat.cast_pos (α:=ℝ).mpr hk
  have hs := sampleWidth_gap hP
  have he (s : ℝ) (h : 0<s) : sampleLog P s=Real.log s-Real.log (P/2) :=
    Real.log_div h.ne' (by positivity)
  have hec : sampleCut P C=Real.log ((C:ℝ)+1/2)-Real.log (P/2) := he _ hc
  rw [hec]
  have hlo := hy.1
  have hhi := hy.2
  rw [he _ hk'] at hlo hhi
  by_cases h : C<k
  · have hh : (C:ℝ)+1≤k := by exact_mod_cast h
    have hgap := log_separation hc (show (C:ℝ)+1/2<k by linarith) hkp
    have hd : sampleWidth P<Real.log k-Real.log ((C:ℝ)+1/2) := by
      apply lt_of_mul_lt_mul_left (a:=8*P) _ (by positivity)
      linarith only [hs,hgap,hh]
    exact ⟨fun _ => h,fun _ => by linarith only [hlo,hd]⟩
  · have hh := Nat.cast_le (α:=ℝ).mpr (le_of_not_gt h)
    have hgap := log_separation hk' (show (k:ℝ)<(C:ℝ)+1/2 by linarith)
      (show (C:ℝ)+1/2≤8*P by linarith)
    have hd : sampleWidth P<Real.log ((C:ℝ)+1/2)-Real.log k := by
      apply lt_of_mul_lt_mul_left (a:=8*P) _ (by positivity)
      linarith only [hs,hgap,hh]
    exact ⟨fun hh' => (by linarith only [hhi,hd,hh'] : False).elim,fun hh' => (h hh').elim⟩

theorem sampleCut_window {P : ℝ} {B k : ℕ} (hP : 32≤P) (hB : (B:ℝ)≤2*P)
    (hk : 0<k) (hkp : (k:ℝ)≤8*P) {y : ℝ}
    (hy : y∈Icc (sampleLog P k-sampleWidth P) (sampleLog P k+sampleWidth P)) :
    y∈Ioc (sampleCut P ⌊P⌋₊) (sampleCut P B) ↔ ⌊P⌋₊<k ∧ k≤B := by
  have hF : (⌊P⌋₊:ℝ)≤2*P := (Nat.floor_le (by linarith : 0≤P)).trans (by linarith)
  have hl := sampleCut_side hP hF hk hkp hy
  have hr := sampleCut_side hP hB hk hkp hy
  rw [mem_Ioc,hl,←not_lt,hr,not_lt]

end
end KawadaWooley.QuinticFengLiu
end

section
noncomputable section
namespace KawadaWooley.QuinticFengLiu
open Set MeasureTheory

theorem truncatedPhase_lipschitz {x y : ℝ} (hx : x ≤ 4) (hy : y ≤ 4) (B : ℝ) :
    ‖mellinWave B 0 y-mellinWave B 0 x‖ ≤ (5*|B| * Real.exp 20)*|y-x| := by
  have hd (s : ℝ) (_ : s∈Iic (4:ℝ)) := (mellinWave_deriv B 0 s).hasDerivWithinAt (s:=Iic (4:ℝ))
  have hb (s : ℝ) (hs : s∈Iic (4:ℝ)) :
      ‖(mellinSpeed B 0 s:ℂ)*Complex.I*mellinWave B 0 s‖ ≤ 5*|B| * Real.exp 20 := by
    simp only [norm_mul,mellinWave_norm,mul_one,Complex.norm_I,Complex.norm_real,Real.norm_eq_abs,
      mellinSpeed,sub_zero,abs_mul,abs_of_pos (Real.exp_pos _),abs_of_pos (by norm_num : (0:ℝ)<5)]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact Real.exp_le_exp.mpr (by change s≤4 at hs;linarith)
  exact Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hd hb (convex_Iic _) hx hy

/-- The error in smoothing a sampled sharp interval is proportional to its
width when the sample is farther than that width from either boundary. -/
theorem boxMean_sample {a b δ x : ℝ} (hd : 0 < δ) (hb : b ≤ 4) (B : ℝ)
    (hstable : ∀ y∈Icc (x-δ) (x+δ), y∈Ioc a b ↔ x∈Ioc a b) :
    ‖boxMean δ (truncatedPhase a b B) x - truncatedPhase a b B x‖ ≤ 5*|B| * Real.exp 20*δ := by
  let f := truncatedPhase a b B
  let L := 5*|B| * Real.exp 20
  have hL : 0≤L := by dsimp [L];positivity
  have he : x-δ ≤ x+δ := by linarith
  have hpoint (y : ℝ) (hy : y∈Icc (x-δ) (x+δ)) : ‖f y-f x‖ ≤ L*δ := by
    by_cases hx : x∈Ioc a b
    · have hy' := (hstable y hy).mpr hx
      simp only [f,truncatedPhase,indicator_of_mem hy',indicator_of_mem hx]
      apply (truncatedPhase_lipschitz (hx.2.trans hb) (hy'.2.trans hb) B).trans
      apply mul_le_mul_of_nonneg_left _ hL
      exact abs_le.mpr ⟨by linarith [hy.1],by linarith [hy.2]⟩
    · have hy' := (hstable y hy).not.mpr hx
      simp only [f,truncatedPhase,indicator_of_notMem hx,indicator_of_notMem hy',sub_self,norm_zero]
      exact mul_nonneg hL hd.le
  have hi : IntervalIntegrable f volume (x-δ) (x+δ) := (truncatedPhase_integrable ..).intervalIntegrable
  have hn : ((2*δ:ℝ):ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  have hid : boxMean δ f x-f x = ((2*δ:ℝ):ℂ)⁻¹*(∫ y in (x-δ)..(x+δ),f y-f x) := by
    rw [boxMean_eq hd,intervalIntegral.integral_sub hi intervalIntegrable_const,intervalIntegral.integral_const]
    rw [show x+δ-(x-δ)=2*δ by ring,Complex.real_smul]
    field_simp
  change ‖boxMean δ f x-f x‖ ≤ L*δ
  rw [hid,norm_mul,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by positivity)]
  have hh := intervalIntegral.norm_integral_le_of_norm_le_const (f:=fun y => f y-f x) (C:=L*δ)
    (a:=x-δ) (b:=x+δ) (fun y hy => hpoint y (uIcc_of_le he ▸ uIoc_subset_uIcc hy))
  apply (mul_le_mul_of_nonneg_left hh (by positivity)).trans_eq
  rw [show x+δ-(x-δ)=2*δ by ring,abs_of_pos (by positivity)]
  field_simp

end KawadaWooley.QuinticFengLiu
end
end

section
namespace KawadaWooley.QuinticFengLiu
open Set MeasureTheory FourierTransform
noncomputable section

def sampleAngle (P β : ℝ) := 2*Real.pi*β*(P/2)^5
def sampleOrigin (P t : ℝ) : ℂ :=
  Complex.exp (((-(2*Real.pi*t)*Real.log (P/2):ℝ):ℂ)*Complex.I)

theorem sampleOrigin_norm (P t : ℝ) : ‖sampleOrigin P t‖=1 :=
  Complex.norm_exp_ofReal_mul_I _

theorem sample_phase {P : ℝ} {k : ℕ} (hp : 0<P) (hk : 0<k) (β : ℝ) :
    mellinWave (sampleAngle P β) 0 (sampleLog P k) =
      AnalyticNumberTheory.ExponentialSums.e (β*(k:ℝ)^5) := by
  have hk' := Nat.cast_pos (α:=ℝ).mpr hk
  have hv : 0<(k:ℝ)/(P/2) := by positivity
  have he : Real.exp (5*sampleLog P k)=((k:ℝ)/(P/2))^5 := by
    simpa only [sampleLog,Nat.cast_ofNat,Real.exp_log hv] using Real.exp_nat_mul (sampleLog P k) 5
  rw [mellinWave,zero_mul,sub_zero,he]
  have heq : sampleAngle P β*((k:ℝ)/(P/2))^5=2*Real.pi*(β*(k:ℝ)^5) := by
    unfold sampleAngle
    field_simp
  rw [heq,AnalyticNumberTheory.ExponentialSums.e]
  push_cast
  ring_nf

/-- The Fourier character at a sampled product separates the two Dirichlet
polynomials and a common scalar of norm one. -/
theorem sample_character {P : ℝ} {m n : ℕ} (hp : 0<P) (hm : 0 < m) (hn : 0<n) (t : ℝ) :
    Complex.exp (((2*Real.pi*(t*sampleLog P (m*n:ℕ)):ℝ):ℂ)*Complex.I) =
      sampleOrigin P t * dirichletWave m (2*Real.pi*t) * dirichletWave n (2*Real.pi*t) := by
  have hm' := Nat.cast_pos (α:=ℝ).mpr hm
  have hn' := Nat.cast_pos (α:=ℝ).mpr hn
  rw [sampleLog,Nat.cast_mul,Real.log_div (mul_pos hm' hn').ne' (by positivity),Real.log_mul hm'.ne' hn'.ne',
    sampleOrigin,dirichletWave,dirichletWave,←Complex.exp_add,←Complex.exp_add]
  congr 1
  push_cast
  ring

/-- Smoothing the exact product cutoff, pointwise on its positive integer samples. -/
theorem product_box_sample {P β : ℝ} {B k : ℕ} (hP : 32≤P) (hFB : ⌊P⌋₊≤B)
    (hB : (B:ℝ)≤2*P) (hk : 0<k) (hkp : (k:ℝ)≤8*P) :
    ‖(if ⌊P⌋₊<k ∧ k≤B then AnalyticNumberTheory.ExponentialSums.e (β*(k:ℝ)^5) else 0) -
      boxMean (sampleWidth P)
        (truncatedPhase (sampleCut P ⌊P⌋₊) (sampleCut P B) (sampleAngle P β)) (sampleLog P k)‖ ≤
        5*|sampleAngle P β| *Real.exp 20*sampleWidth P := by
  have hp : 0<P := by linarith
  have hd := sampleWidth_pos hp
  have hc := sampleCut_range hP hFB hB
  have hx : sampleLog P k∈Icc (sampleLog P k-sampleWidth P) (sampleLog P k+sampleWidth P) :=
    ⟨by linarith,by linarith⟩
  have hwindow := sampleCut_window hP hB hk hkp hx
  have hw := boxMean_sample hd hc.2.2 (sampleAngle P β) (fun y hy =>
    (sampleCut_window hP hB hk hkp hy).trans hwindow.symm)
  rw [norm_sub_rev]
  apply le_trans (le_of_eq ?_) hw
  unfold truncatedPhase
  rw [Set.indicator_apply]
  by_cases h : ⌊P⌋₊<k ∧ k≤B
  · rw [if_pos h,if_pos (hwindow.mpr h),sample_phase hp hk]
  · rw [if_neg h,if_neg (fun hc => h (hwindow.mp hc))]

end
end KawadaWooley.QuinticFengLiu
end

section
namespace KawadaWooley.QuinticFengLiu
open MeasureTheory FourierTransform
noncomputable section

def rectangleMultiplier (P : ℝ) (B : ℕ) (β t : ℝ) : ℂ :=
  mellinKernel (sampleCut P ⌊P⌋₊) (sampleCut P B) (sampleAngle P β) (2*Real.pi*t) *
    𝓕 (mellinBox (sampleWidth P)) t

def sampledPolynomial (S : Finset ℕ) (a : ℕ → ℂ) (t : ℝ) : ℂ :=
  ∑ m ∈ S, a m * dirichletWave m (2*Real.pi*t)

private def productCharacter (P : ℝ) (k : ℕ) (t : ℝ) : ℂ :=
  Complex.exp (((2*Real.pi*(t*sampleLog P k):ℝ):ℂ)*Complex.I)

private theorem character_integrable {K : ℝ → ℂ} (hK : Integrable K) (P : ℝ) (k : ℕ) :
    Integrable (fun t => productCharacter P k t*K t) := by
  apply hK.norm.mono'
  · exact (show Continuous (productCharacter P k) by unfold productCharacter; fun_prop).aestronglyMeasurable.mul hK.aestronglyMeasurable
  · exact Filter.Eventually.of_forall fun t => by
      rw [norm_mul,productCharacter,Complex.norm_exp_ofReal_mul_I,one_mul]

private theorem smoothed_rectangle {P β : ℝ} {B X Y U V : ℕ} (hP : 32≤P)
    (hFB : ⌊P⌋₊≤B) (hB : (B:ℝ)≤2*P) (a b : ℕ → ℂ) :
    (∑ m ∈ Finset.Ioc X Y, ∑ n ∈ Finset.Ioc U V, (a m*b n)*
      boxMean (sampleWidth P) (truncatedPhase (sampleCut P ⌊P⌋₊) (sampleCut P B) (sampleAngle P β))
        (sampleLog P (m*n:ℕ))) =
    ∫ t : ℝ, (sampleOrigin P t*rectangleMultiplier P B β t) *
      (sampledPolynomial (Finset.Ioc X Y) a t*sampledPolynomial (Finset.Ioc U V) b t) := by
  have hp : 0<P := by linarith
  have hd := sampleWidth_pos hp
  obtain ⟨h₀,h₁,h₂⟩ := sampleCut_range hP hFB hB
  let K := rectangleMultiplier P B β
  let F := fun m n : ℕ => fun t : ℝ => (a m*b n)*(productCharacter P (m*n) t*K t)
  have hK : Integrable K := mellinMultiplier_integrable h₀ h₁ h₂ hd _
  have hi (m n : ℕ) : Integrable (F m n) := (character_integrable hK P (m*n)).const_mul _
  calc _ = ∑ m ∈ Finset.Ioc X Y, ∑ n ∈ Finset.Ioc U V, ∫ t, F m n t := by
            refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun n _ => ?_
            rw [smoothed_inversion h₀ h₁ h₂ hd]
            exact (integral_const_mul ..).symm
       _ = ∫ t : ℝ, ∑ m ∈ Finset.Ioc X Y, ∑ n ∈ Finset.Ioc U V, F m n t := by
            rw [integral_finsetSum _ (fun m _ => integrable_finsetSum _ (fun n _ => hi m n))]
            exact Finset.sum_congr rfl fun m _ => (integral_finsetSum _ (fun n _ => hi m n)).symm
       _ = _ := by
            apply integral_congr_ae
            apply Filter.Eventually.of_forall
            intro t
            simp only [sampledPolynomial,Finset.sum_mul,Finset.mul_sum]
            conv_rhs => rw [Finset.sum_comm]
            apply Finset.sum_congr rfl fun m hm => Finset.sum_congr rfl fun n hn => ?_
            have hm' : 0 < m := (Nat.zero_le X).trans_lt (Finset.mem_Ioc.mp hm).1
            have hn' : 0<n := (Nat.zero_le U).trans_lt (Finset.mem_Ioc.mp hn).1
            dsimp only [F,K,productCharacter]
            rw [sample_character hp hm' hn']
            ring

/-- The balanced quintic rectangle as a product of two ordinary Dirichlet
polynomials integrated against a single Mellin multiplier, with an explicit
error from smoothing the two product endpoints. -/
theorem product_rectangle_mellin {P β : ℝ} {B X Y U V : ℕ} (hP : 32≤P)
    (hFB : ⌊P⌋₊≤B) (hB : (B:ℝ)≤2*P)
    (hsize : ∀ m ∈ Finset.Ioc X Y, ∀ n ∈ Finset.Ioc U V, ((m*n:ℕ):ℝ)≤8*P)
    (a b : ℕ → ℂ) :
    ‖QuinticBilinear.rectangle ⌊P⌋₊ B X Y U V β a b -
      ∫ t : ℝ, (sampleOrigin P t*rectangleMultiplier P B β t) *
        (sampledPolynomial (Finset.Ioc X Y) a t*sampledPolynomial (Finset.Ioc U V) b t)‖ ≤
      (5*|sampleAngle P β| *Real.exp 20*sampleWidth P) *
        (∑ m ∈ Finset.Ioc X Y, ‖a m‖)*(∑ n ∈ Finset.Ioc U V, ‖b n‖) := by
  rw [←smoothed_rectangle hP hFB hB]
  let T := 5*|sampleAngle P β| *Real.exp 20*sampleWidth P
  let sm := fun k : ℕ => boxMean (sampleWidth P)
    (truncatedPhase (sampleCut P ⌊P⌋₊) (sampleCut P B) (sampleAngle P β)) (sampleLog P k)
  let raw := fun k : ℕ => if ⌊P⌋₊<k ∧ k≤B then AnalyticNumberTheory.ExponentialSums.e (β*(k:ℝ)^5) else 0
  have he : QuinticBilinear.rectangle ⌊P⌋₊ B X Y U V β a b =
      ∑ m ∈ Finset.Ioc X Y, ∑ n ∈ Finset.Ioc U V, (a m*b n)*raw (m*n) := by
    unfold QuinticBilinear.rectangle
    refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun n _ => ?_
    dsimp only [raw]
    split_ifs <;> simp [Nat.cast_mul]
  rw [he,←Finset.sum_sub_distrib]
  apply (norm_sum_le _ _).trans
  calc _ ≤ ∑ m ∈ Finset.Ioc X Y, ∑ n ∈ Finset.Ioc U V, T*‖a m‖*‖b n‖ := by
            refine Finset.sum_le_sum fun m hm => ?_
            rw [←Finset.sum_sub_distrib]
            apply (norm_sum_le _ _).trans
            refine Finset.sum_le_sum fun n hn => ?_
            have h := product_box_sample (β:=β) hP hFB hB (Nat.mul_pos
              ((Nat.zero_le X).trans_lt (Finset.mem_Ioc.mp hm).1)
              ((Nat.zero_le U).trans_lt (Finset.mem_Ioc.mp hn).1)) (hsize m hm n hn)
            change ‖a m*b n*raw _-a m*b n*sm _‖≤T*‖a m‖*‖b n‖
            rw [←mul_sub,norm_mul,norm_mul]
            apply (mul_le_mul_of_nonneg_left h (mul_nonneg (norm_nonneg _) (norm_nonneg _))).trans_eq
            ring
       _ = _ := by simp only [Finset.sum_mul,Finset.mul_sum]; exact Finset.sum_comm

end
end KawadaWooley.QuinticFengLiu
end

section
namespace KawadaWooley.QuinticFengLiu
open Finset MeasureTheory
noncomputable section

private theorem row_l1 {M Y : ℕ} {H : ℝ} (hY : Y≤2*M) (hH : 1≤H) (a : ℕ → ℂ)
    (ha : (∑ m ∈ Ioc M Y, ‖a m‖^2)≤2*(M:ℝ)*H^3) :
    (∑ m ∈ Ioc M Y, ‖a m‖)≤2*(M:ℝ)*H^2 := by
  have hcard : ((Ioc M Y).card:ℝ)≤M := by
    apply Nat.cast_le.mpr
    simp only [Nat.card_Ioc]
    omega
  have hM : 0≤(M:ℝ) := Nat.cast_nonneg _
  have hh := sq_sum_le_card_mul_sum_sq (s:=Ioc M Y) (f:=fun m => ‖a m‖)
  have hu := mul_le_mul hcard ha (sum_nonneg (fun i _ => sq_nonneg ‖a i‖)) hM
  have hpow := pow_le_pow_right₀ hH (by decide : 3≤4)
  have hp := mul_le_mul_of_nonneg_left hpow (show 0≤2*(M:ℝ)^2 by positivity)
  have hresult : (M:ℝ)*(2*(M:ℝ)*H^3)≤(2*(M:ℝ)*H^2)^2 := by
    nlinarith only [hp,mul_nonneg (sq_nonneg (M:ℝ)) (pow_nonneg (zero_le_one.trans hH) 4)]
  exact (sq_le_sq₀ (sum_nonneg (fun m _ => norm_nonneg _)) (by positivity)).mp (hh.trans (hu.trans hresult))

/-- Under the balanced Vaughan coefficient energies, smoothing costs a constant
uniformly in the widths, coefficients and frequency residue. -/
theorem balanced_rectangle_mellin {P β : ℝ} {B M Y N V : ℕ} (hP : 32≤P)
    (hFB : ⌊P⌋₊≤B) (hB : (B:ℝ)≤2*P) (hY : Y≤2*M) (hV : V≤2*N)
    (hMN : (M:ℝ)*N≤2*P) (hβ : |β|≤1) (a b : ℕ → ℂ)
    (ha : (∑ m ∈ Ioc M Y, ‖a m‖^2) ≤ 2*(M:ℝ)*(1+Real.log (2*P))^3)
    (hb : (∑ n ∈ Ioc N V, ‖b n‖^2) ≤ 2*(N:ℝ)*(1+Real.log (2*P))^3) :
    ‖QuinticBilinear.rectangle ⌊P⌋₊ B M Y N V β a b -
      ∫ t : ℝ, (sampleOrigin P t*rectangleMultiplier P B β t) *
        (sampledPolynomial (Ioc M Y) a t*sampledPolynomial (Ioc N V) b t)‖ ≤
      1280*Real.pi*Real.exp 20 := by
  let H := 1+Real.log (2*P)
  have hp : 0<P := by linarith
  have hH : 1≤H := by dsimp [H]; linarith only [Real.log_nonneg (show 1≤2*P by linarith)]
  have hH' : H≤2*P := by dsimp [H]; linarith only [Real.log_le_sub_one_of_pos (show 0<2*P by positivity)]
  have hsize (m : ℕ) (hm : m∈Ioc M Y) (n : ℕ) (hn : n∈Ioc N V) : ((m*n:ℕ):ℝ)≤8*P := by
    have h := Nat.cast_le (α:=ℝ).mpr (Nat.mul_le_mul ((mem_Ioc.mp hm).2.trans hY) ((mem_Ioc.mp hn).2.trans hV))
    push_cast at h ⊢
    nlinarith only [h,hMN]
  have hangle : |sampleAngle P β|≤2*Real.pi*P^5 := by
    dsimp [sampleAngle]
    rw [abs_mul,abs_mul,abs_of_pos (show 0<2*Real.pi by positivity),abs_of_nonneg (by positivity : 0≤(P/2)^5)]
    apply (mul_le_mul (mul_le_mul_of_nonneg_left hβ (by positivity)) (pow_le_pow_left₀ (by positivity)
      (show P/2≤P by linarith) 5) (by positivity) (by positivity)).trans_eq
    ring
  have hT := product_rectangle_mellin (β:=β) hP hFB hB hsize a b
  have hL := mul_le_mul (row_l1 hY hH a ha) (row_l1 hV hH b hb)
    (sum_nonneg (fun m _ => norm_nonneg _)) (by positivity)
  have hprod : (2*(M:ℝ)*H^2)*(2*(N:ℝ)*H^2)≤8*P*(2*P)^4 := by
    calc _ = 4*((M:ℝ)*N)*H^4 := by ring
         _ ≤ 4*(2*P)*(2*P)^4 := mul_le_mul (mul_le_mul_of_nonneg_left hMN (by norm_num))
               (pow_le_pow_left₀ (zero_le_one.trans hH) hH' 4) (by positivity) (by positivity)
         _ = _ := by ring
  have hF : 5*|sampleAngle P β| *Real.exp 20*sampleWidth P ≤
      5*(2*Real.pi*P^5)*Real.exp 20*sampleWidth P := by
    apply mul_le_mul_of_nonneg_right _ (sampleWidth_pos hp).le
    apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
    exact mul_le_mul_of_nonneg_left hangle (by norm_num)
  apply hT.trans
  rw [mul_assoc]
  apply (mul_le_mul hF (hL.trans hprod) (by positivity) (by positivity [le_of_lt (sampleWidth_pos hp)])).trans_eq
  dsimp [sampleWidth]
  field_simp <;> ring

end
end KawadaWooley.QuinticFengLiu
end

section
namespace KawadaWooley.QuinticFengLiu
open Finset AnalyticNumberTheory.ExponentialSums
open scoped Classical
noncomputable section

def twistedRow {q : ℕ} (χ : DirichletCharacter ℂ q) (a : ℕ → ℂ) (n : ℕ) : ℂ :=
  a n*χ (n:ZMod q)

private def unitRepresentative (q n : ℕ) : (ZMod q)ˣ :=
  if h : n.Coprime q then ZMod.unitOfCoprime n h else 1

private theorem rational_phase {q : ℕ} [NeZero q] (a n : ℕ) :
    ZMod.stdAddChar ((a:ZMod q)*(n:ZMod q)^5)=e ((a:ℝ)/q*(n:ℝ)^5) := by
  rw [show (a:ZMod q)*(n:ZMod q)^5=(((a:ℤ)*(n:ℤ)^5:ℤ):ZMod q) by simp,ZMod.stdAddChar_coe]
  unfold e
  push_cast
  congr 1
  ring

/-- On a unit-supported rectangle its rational additive phase is the first
moment of ordinary multiplicative character twists of the residual phase. -/
theorem rectangle_character_transfer {q : ℕ} [NeZero q] (α : ℝ) (r : ℕ) (hr : r.Coprime q)
    (F B M U N V : ℕ) (a b : ℕ → ℂ)
    (ha : ∀ m∈Ioc M U,¬m.Coprime q → a m=0) (hb : ∀ n∈Ioc N V,¬n.Coprime q → b n=0) :
    ‖QuinticBilinear.rectangle F B M U N V α a b‖ ≤
      (q.divisors.card:ℝ)^6/Real.sqrt q * ∑ χ : DirichletCharacter ℂ q,
        ‖QuinticBilinear.rectangle F B M U N V (α-(r:ℝ)/q) (twistedRow χ a) (twistedRow χ b)‖ := by
  let β := α-(r:ℝ)/q
  let S := Ioc M U ×ˢ Ioc N V
  let c := fun p : ℕ × ℕ => if F<p.1*p.2 ∧ p.1*p.2≤B then
    a p.1*b p.2*e (β*((p.1:ℝ)*p.2)^5) else 0
  let u := fun p : ℕ × ℕ => unitRepresentative q (p.1*p.2)
  have collapse (z : ZMod q → ℂ) :
      (∑ p∈S,c p*z (u p:ZMod q)) = ∑ m∈Ioc M U,∑ n∈Ioc N V,c (m,n)*z (m*n:ℕ) := by
    rw [show S=Ioc M U ×ˢ Ioc N V from rfl,sum_product]
    refine sum_congr rfl fun m hm => sum_congr rfl fun n hn => ?_
    by_cases h₁ : m.Coprime q
    · by_cases h₂ : n.Coprime q
      · simp only [u,unitRepresentative,dif_pos (h₁.mul_left h₂),ZMod.coe_unitOfCoprime]
      · simp [c,hb n hn h₂]
    · simp [c,ha m hm h₁]
  have hrat := collapse (fun z => ZMod.stdAddChar ((r:ZMod q)*z^5))
  have he : (∑ p∈S,c p*ZMod.stdAddChar (((ZMod.unitOfCoprime r hr:(ZMod q)ˣ):ZMod q)*(u p:ZMod q)^5)) =
      QuinticBilinear.rectangle F B M U N V α a b := by
    rw [ZMod.coe_unitOfCoprime,hrat]
    apply sum_congr rfl fun m _ => sum_congr rfl fun n _ => ?_
    dsimp [c]
    split_ifs
    · rw [rational_phase,Nat.cast_mul,mul_assoc (a m*b n),←e_add]
      congr 2
      dsimp [β]; ring
    · simp
  have ht (χ : DirichletCharacter ℂ q) : (∑ p∈S,c p*χ (u p:ZMod q)) =
      QuinticBilinear.rectangle F B M U N V β (twistedRow χ a) (twistedRow χ b) := by
    rw [collapse (fun z => χ z)]
    apply sum_congr rfl fun m _ => sum_congr rfl fun n _ => ?_
    dsimp [c,twistedRow]
    split_ifs <;> simp [Nat.cast_mul,map_mul] <;> ring
  have h := quintic_character_transfer (ZMod.unitOfCoprime r hr) S c u
  rw [he] at h
  simp_rw [ht] at h
  have hφ : 0<(q.totient:ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne q)))
  let T := ∑ χ : DirichletCharacter ℂ q, ‖QuinticBilinear.rectangle F B M U N V β (twistedRow χ a) (twistedRow χ b)‖
  have hr' : ‖QuinticBilinear.rectangle F B M U N V α a b‖≤
      ((q.divisors.card:ℝ)^5*Real.sqrt q)/(q.totient:ℝ)*T := by
    rw [div_mul_eq_mul_div,le_div_iff₀ hφ]
    simpa only [mul_comm (q.totient:ℝ)] using h
  exact hr'.trans (mul_le_mul_of_nonneg_right character_normalization (sum_nonneg fun _ _ => norm_nonneg _))

end
end KawadaWooley.QuinticFengLiu
end

section
noncomputable section
namespace KawadaWooley.QuinticFengLiu
open Finset MeasureTheory
open scoped Classical

theorem dirichletWave_norm (n : ℕ) (t : ℝ) : ‖dirichletWave n t‖ = 1 := by
  unfold dirichletWave
  rw [show ((Real.log (n:ℝ):ℂ)*Complex.I)*(t:ℂ) =
      ((Real.log n*t:ℝ):ℂ)*Complex.I by push_cast;ring]
  exact Complex.norm_exp_ofReal_mul_I _

theorem characterProduct_bounded {q : ℕ} [NeZero q] (s u : Finset ℕ) (a b : ℕ → ℂ) :
    ∃ K : ℝ, ∀ t,characterProduct (q:=q) s u a b t ≤ K := by
  let L (χ : DirichletCharacter ℂ q) (v : Finset ℕ) (c : ℕ → ℂ) := ∑ n∈v,‖c n*χ (n:ZMod q)‖
  have hL (χ : DirichletCharacter ℂ q) (v : Finset ℕ) (c : ℕ → ℂ) (t : ℝ) :
      ‖characterPolynomial χ v c t‖ ≤ L χ v c := by
    apply (norm_sum_le ..).trans_eq
    apply sum_congr rfl
    intro n _
    rw [norm_mul,dirichletWave_norm,mul_one]
  refine ⟨∑ χ : DirichletCharacter ℂ q,L χ s a*L χ u b,?_⟩
  intro t
  apply sum_le_sum
  intro χ _
  exact mul_le_mul (hL χ s a t) (hL χ u b t) (norm_nonneg _) (sum_nonneg fun _ _ => norm_nonneg _)

/-- The weighted fixed-modulus bilinear estimate for the actual transformed
Dirichlet polynomials in a balanced dyadic block. -/
theorem weighted_characters {q M N : ℕ} [NeZero q] {a b δ B : ℝ} (ha : 0 ≤ a)
    (hab : a ≤ b) (hb : b ≤ 4) (hd : 0 < δ) (k : ℕ) (hk : δ⁻¹ ≤ (2:ℝ)^k*mellinRadius B)
    (s u : Finset ℕ) (hs : s⊆Icc 1 M) (hu : u⊆Icc 1 N)
    (hsm : ∀ n∈s,Nat.Coprime n q) (hum : ∀ n∈u,Nat.Coprime n q) (c d : ℕ → ℂ) :
    (∫ t,‖boxMultiplier a b B δ t‖ * characterProduct (q:=q) s u c d (2*Real.pi*t)) ≤
      (84+32*k)*hybridTotal q M N (mellinRadius B) (∑ n∈s,‖c n‖^2)
        (∑ n∈u,‖d n‖^2)/Real.sqrt (1+|B|) := by
  obtain ⟨K,hK⟩ := characterProduct_bounded (q:=q) s u c d
  have hS : 0 < mellinRadius B := by unfold mellinRadius;positivity
  apply weighted_frequency ha hab hb hd (Real.sqrt_nonneg _) k hk
    (fun t => characterProduct (q:=q) s u c d (2*Real.pi*t))
    ((characterProduct_continuous ..).comp (continuous_const.mul continuous_id))
    (fun t => sum_nonneg (fun χ _ => mul_nonneg (norm_nonneg _) (norm_nonneg _))) (fun t => hK _)
  exact fun _ hR => characterProduct_growth hS hR s u hs hu hsm hum c d

end KawadaWooley.QuinticFengLiu
end
end

section
namespace KawadaWooley.QuinticFengLiu
open Finset MeasureTheory
open scoped Classical
noncomputable section

private def unitRows (q M U : ℕ) := (Ioc M U).filter (fun m => m.Coprime q)

private theorem unitRows_support {q M U : ℕ} : unitRows q M U⊆Icc 1 U := by
  intro m hm
  have h := mem_Ioc.mp (mem_filter.mp hm).1
  exact mem_Icc.mpr ⟨(Nat.zero_le M).trans_lt h.1,h.2⟩

private theorem unitRows_energy {q M U : ℕ} (a : ℕ → ℂ) (ha : ∀ m∈Ioc M U,¬m.Coprime q → a m=0) :
    (∑ m∈unitRows q M U, ‖a m‖^2) = ∑ m∈Ioc M U, ‖a m‖^2 := by
  rw [unitRows,sum_filter]
  exact sum_congr rfl fun m hm => by by_cases h : m.Coprime q <;> simp [h,ha m hm]

private theorem twisted_energy {q : ℕ} (χ : DirichletCharacter ℂ q) (s : Finset ℕ) (a : ℕ → ℂ) :
    (∑ m∈s, ‖twistedRow χ a m‖^2) ≤ ∑ m∈s, ‖a m‖^2 := by
  apply sum_le_sum fun m _ => ?_
  apply pow_le_pow_left₀ (norm_nonneg _) _ 2
  rw [twistedRow,norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) (χ.norm_le_one _)

private theorem sampled_character {q M U : ℕ} (χ : DirichletCharacter ℂ q) (a : ℕ → ℂ)
    (ha : ∀ m∈Ioc M U,¬m.Coprime q → a m=0) (t : ℝ) :
    sampledPolynomial (Ioc M U) (twistedRow χ a) t =
      characterPolynomial χ (unitRows q M U) a (2*Real.pi*t) := by
  unfold sampledPolynomial characterPolynomial unitRows twistedRow
  rw [sum_filter]
  exact sum_congr rfl fun m hm => by by_cases h : m.Coprime q <;> simp [h,ha m hm]

private theorem norm_mellin_sum {q : ℕ} [NeZero q] (S T : Finset ℕ) (a b : ℕ → ℂ)
    {K : ℝ → ℂ} (hK : Integrable K) (O : ℝ → ℂ) (hO : ∀ t, ‖O t‖=1) :
    (∑ χ : DirichletCharacter ℂ q, ‖∫ t : ℝ, (O t*K t)*
      (characterPolynomial χ S a (2*Real.pi*t)*characterPolynomial χ T b (2*Real.pi*t))‖) ≤
        ∫ t : ℝ, ‖K t‖*characterProduct (q:=q) S T a b (2*Real.pi*t) := by
  let G := fun (χ : DirichletCharacter ℂ q) (t : ℝ) =>
    ‖characterPolynomial χ S a (2*Real.pi*t)‖ * ‖characterPolynomial χ T b (2*Real.pi*t)‖
  have hn (χ : DirichletCharacter ℂ q) (t : ℝ) : 0≤G χ t := by dsimp [G]; positivity
  obtain ⟨L,hL⟩ := characterProduct_bounded (q:=q) S T a b
  have hb (χ : DirichletCharacter ℂ q) (t : ℝ) : G χ t ≤ L :=
    (single_le_sum (fun z _ => hn z t) (mem_univ χ)).trans (hL (2*Real.pi*t))
  have hi (χ : DirichletCharacter ℂ q) : Integrable (fun t => ‖K t‖*G χ t) := by
    apply (hK.norm.mul_const L).mono'
    · have hc : Continuous (G χ) :=
        ((characterPolynomial_continuous χ S a).comp (continuous_const.mul continuous_id)).norm.mul
          ((characterPolynomial_continuous χ T b).comp (continuous_const.mul continuous_id)).norm
      exact hK.aestronglyMeasurable.norm.mul hc.aestronglyMeasurable
    · exact Filter.Eventually.of_forall fun t => by
        rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (norm_nonneg _) (hn χ t))]
        exact mul_le_mul_of_nonneg_left (hb χ t) (norm_nonneg _)
  calc _ ≤ ∑ χ : DirichletCharacter ℂ q, ∫ t : ℝ, ‖K t‖*G χ t := by
            apply sum_le_sum fun χ _ => ?_
            apply (norm_integral_le_integral_norm _).trans_eq
            apply integral_congr_ae
            exact Filter.Eventually.of_forall fun t => by simp [G,norm_mul,hO]
       _ = ∫ t : ℝ, ∑ χ : DirichletCharacter ℂ q, ‖K t‖*G χ t :=
             (integral_finsetSum _ (fun χ _ => hi χ)).symm
       _ = _ := by
            apply integral_congr_ae
            exact Filter.Eventually.of_forall fun t => (mul_sum ..).symm

/-- Sum of all character-twisted rectangle norms after sharp-cutoff sampling.
The smoothing error is counted once for each of the φ(q) characters. -/
theorem twisted_rectangles_bound {P β : ℝ} {B M U N V q : ℕ} [NeZero q] (hP : 32≤P)
    (hFB : ⌊P⌋₊≤B) (hB : (B:ℝ)≤2*P) (hU : U≤2*M) (hV : V≤2*N)
    (hMN : (M:ℝ)*N≤2*P) (hβ : |β|≤1) (k : ℕ)
    (hk : (sampleWidth P)⁻¹≤(2:ℝ)^k*mellinRadius (sampleAngle P β)) (a b : ℕ → ℂ)
    (haz : ∀ m∈Ioc M U,¬m.Coprime q → a m=0) (hbz : ∀ n∈Ioc N V,¬n.Coprime q → b n=0)
    (ha : (∑ m∈Ioc M U,‖a m‖^2)≤2*(M:ℝ)*(1+Real.log (2*P))^3)
    (hb : (∑ n∈Ioc N V,‖b n‖^2)≤2*(N:ℝ)*(1+Real.log (2*P))^3) :
    (∑ χ : DirichletCharacter ℂ q, ‖QuinticBilinear.rectangle ⌊P⌋₊ B M U N V β
      (twistedRow χ a) (twistedRow χ b)‖) ≤
      (84+32*k)*hybridTotal q U V (mellinRadius (sampleAngle P β)) (∑ m∈Ioc M U,‖a m‖^2)
        (∑ n∈Ioc N V,‖b n‖^2)/Real.sqrt (1+|sampleAngle P β|) +
          (q.totient:ℝ)*(1280*Real.pi*Real.exp 20) := by
  let T := 1280*Real.pi*Real.exp 20
  let S := unitRows q M U
  let Z := unitRows q N V
  let K := rectangleMultiplier P B β
  let I := fun χ : DirichletCharacter ℂ q => ∫ t : ℝ, (sampleOrigin P t*K t)*
    (characterPolynomial χ S a (2*Real.pi*t)*characterPolynomial χ Z b (2*Real.pi*t))
  obtain ⟨h₀,h₁,h₂⟩ := sampleCut_range hP hFB hB
  have hd := sampleWidth_pos (show 0<P by linarith)
  have hK : Integrable K := mellinMultiplier_integrable h₀ h₁ h₂ hd _
  have each (χ : DirichletCharacter ℂ q) :
      ‖QuinticBilinear.rectangle ⌊P⌋₊ B M U N V β (twistedRow χ a) (twistedRow χ b)‖ ≤ ‖I χ‖+T := by
    let R := QuinticBilinear.rectangle ⌊P⌋₊ B M U N V β (twistedRow χ a) (twistedRow χ b)
    have he := balanced_rectangle_mellin hP hFB hB hU hV hMN hβ (twistedRow χ a) (twistedRow χ b)
      ((twisted_energy χ _ a).trans ha) ((twisted_energy χ _ b).trans hb)
    simp_rw [sampled_character χ a haz,sampled_character χ b hbz] at he
    have h' : ‖R-I χ‖≤T := he
    exact (by simpa only [sub_add_cancel] using norm_add_le (R-I χ) (I χ) : ‖R‖≤‖R-I χ‖+‖I χ‖).trans
      (by linarith only [h'])
  have hsum := norm_mellin_sum (q:=q) S Z a b hK (sampleOrigin P) (sampleOrigin_norm P)
  have hw := weighted_characters (q:=q) h₀ h₁ h₂ hd k hk S Z unitRows_support unitRows_support
    (fun _ h => (mem_filter.mp h).2) (fun _ h => (mem_filter.mp h).2) a b
  dsimp only [S,Z] at hw
  rw [unitRows_energy a haz,unitRows_energy b hbz] at hw
  have hcard : Fintype.card (DirichletCharacter ℂ q)=q.totient := by
    rw [←Nat.card_eq_fintype_card,DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity]
  apply (sum_le_sum (fun χ _ => each χ)).trans
  rw [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,hcard]
  exact add_le_add (hsum.trans hw) le_rfl

end
end KawadaWooley.QuinticFengLiu
end

section
noncomputable section
namespace KawadaWooley.QuinticFengLiu

private theorem split_root {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    Real.sqrt (x+y) ≤ Real.sqrt x+Real.sqrt y := by
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity,?_⟩
  nlinarith only [Real.sq_sqrt hx,Real.sq_sqrt hy,mul_nonneg (Real.sqrt_nonneg x) (Real.sqrt_nonneg y)]

/-- Expand the balanced character mean after its square-root normalization
in the rational height. Each mixed term only involves one side length. -/
theorem balanced_root {X Y H : ℝ} (hx : 0 ≤ X) (hy : 0 ≤ Y) (hh : 0 < H) :
    Real.sqrt (X*Y)*Real.sqrt ((H+X)*(H+Y))/Real.sqrt H ≤
      Real.sqrt (X*Y)*Real.sqrt H+Real.sqrt (X*Y)*(Real.sqrt X+Real.sqrt Y)+X*Y/Real.sqrt H := by
  have hk := mul_le_mul (split_root hh.le hx) (split_root hh.le hy)
    (Real.sqrt_nonneg _) (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  rw [Real.sqrt_mul (add_nonneg hh.le hx)]
  apply (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hk (Real.sqrt_nonneg _))
    (Real.sqrt_nonneg H)).trans_eq
  have hp := Real.sqrt_pos.mpr hh
  rw [Real.sqrt_mul hx]
  field_simp [hp.ne']
  nlinarith only [Real.sq_sqrt hx,Real.sq_sqrt hy,
    congrArg (fun t : ℝ => t*Real.sqrt Y^2) (Real.sq_sqrt hx),
    congrArg (fun t : ℝ => X*t) (Real.sq_sqrt hy)]

private theorem middle_scale {X P : ℝ} (hp : 1 ≤ P) (hX : X ≤ 10000*P^(15/16:ℝ)) :
    Real.sqrt P*Real.sqrt X ≤ 100*P^(31/32:ℝ) := by
  have h := Real.sqrt_le_sqrt hX
  rw [Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 10000),
    show Real.sqrt 10000=100 by norm_num,Real.sqrt_eq_rpow (P^(15/16:ℝ)),
    ←Real.rpow_mul (by linarith)] at h
  have hpn : 0 < P := zero_lt_one.trans_le hp
  apply (mul_le_mul_of_nonneg_left h (Real.sqrt_nonneg _)).trans_eq
  rw [Real.sqrt_eq_rpow,mul_left_comm,←Real.rpow_add hpn]
  congr 1
  norm_num

/-- At the two Vaughan length cutoffs the middle terms cost at most P^(31/32). -/
theorem balanced_scale {X Y H P : ℝ} (hp : 1 ≤ P) (hh : 0 < H) (hx : 0 ≤ X) (hy : 0 ≤ Y)
    (hxy : X*Y ≤ 2*P) (hX : X ≤ 10000*P^(15/16:ℝ)) (hY : Y ≤ 10000*P^(15/16:ℝ)) :
    Real.sqrt (X*Y)*Real.sqrt ((H+X)*(H+Y))/Real.sqrt H ≤ 400*weakRen P H := by
  have hP : 0 < P := zero_lt_one.trans_le hp
  have hs : Real.sqrt (X*Y) ≤ 2*Real.sqrt P := by
    apply (Real.sqrt_le_sqrt hxy).trans
    rw [Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2)]
    apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
    exact Real.sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩
  have hmain := mul_le_mul_of_nonneg_right hs (Real.sqrt_nonneg H)
  have hmid := mul_le_mul_of_nonneg_right hs (add_nonneg (Real.sqrt_nonneg X) (Real.sqrt_nonneg Y))
  have hlast := div_le_div_of_nonneg_right hxy (Real.sqrt_nonneg H)
  have hlast' : X*Y/Real.sqrt H ≤ 2*(P/Real.sqrt H) := hlast.trans_eq (by ring)
  have hmiddle : Real.sqrt (X*Y)*(Real.sqrt X+Real.sqrt Y) ≤ 400*P^(31/32:ℝ) := by
    apply hmid.trans
    calc _ = 2*(Real.sqrt P*Real.sqrt X+Real.sqrt P*Real.sqrt Y) := by ring
         _ ≤ 2*(100*P^(31/32:ℝ)+100*P^(31/32:ℝ)) := mul_le_mul_of_nonneg_left
           (add_le_add (middle_scale hp hX) (middle_scale hp hY)) (by norm_num)
         _ = _ := by ring
  apply (balanced_root hx hy hh).trans
  unfold weakRen
  rw [Real.sqrt_mul hP.le]
  linarith only [hmain,hmiddle,hlast',
    mul_nonneg (Real.sqrt_nonneg P) (Real.sqrt_nonneg H),div_nonneg hP.le (Real.sqrt_nonneg H)]

end KawadaWooley.QuinticFengLiu
end
end

section
noncomputable section
namespace KawadaWooley.QuinticFengLiu

/-- The box width P⁻¹⁰ needs logarithmically many frequency bands. -/
theorem band_count {P : ℝ} (hp : 1 ≤ P) (B : ℝ) :
    ∃ k : ℕ, P^10 ≤ (2:ℝ)^k*mellinRadius B ∧
      (k:ℝ) ≤ (10/Real.log 2+1)*(1+Real.log (2*P)) := by
  have hp' := zero_lt_one.trans_le hp
  have hlog := Real.log_nonneg hp
  have h₂ : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let x := 10*Real.log P/Real.log 2
  let k := ⌈x⌉₊
  have hx : 0 ≤ x := div_nonneg (mul_nonneg (by norm_num) hlog) h₂.le
  have hk : x ≤ k := Nat.le_ceil _
  have hk' : (k:ℝ) < x+1 := Nat.ceil_lt_add_one hx
  have he : P^10 ≤ (2:ℝ)^k := by
    have h := (div_le_iff₀ h₂).mp hk
    apply (Real.log_le_log_iff (pow_pos hp' _) (by positivity)).mp
    rw [Real.log_pow,Real.log_pow]
    exact_mod_cast h
  have hs : 1 ≤ mellinRadius B := le_add_of_nonneg_right (by positivity)
  refine ⟨k,he.trans (le_mul_of_one_le_right (by positivity) hs),?_⟩
  apply hk'.le.trans
  have hP := Real.log_le_log hp' (show P ≤ 2*P by linarith)
  have ht := mul_le_mul_of_nonneg_left hP (show 0 ≤ 10/Real.log 2 by positivity)
  have hnon := hlog.trans hP
  dsimp [x]
  calc 10*Real.log P/Real.log 2+1 = (10/Real.log 2)*Real.log P+1 := by ring
       _ ≤ (10/Real.log 2)*Real.log (2*P)+1 := add_le_add ht le_rfl
       _ ≤ _ := by linarith only [hnon,show 0 ≤ 10/Real.log 2 by positivity]

end KawadaWooley.QuinticFengLiu
end
end

section
noncomputable section
namespace KawadaWooley.QuinticFengLiu

def rowConstant : ℝ := 32*(1+10*Real.exp 20)

theorem rowConstant_large : 32 ≤ rowConstant := by
  unfold rowConstant
  linarith only [Real.exp_pos 20]

/-- The real angular parameter is π/16 times the displacement measured at
the full scale P. This compares both square-root normalizations. -/
theorem angle_height {P β : ℝ} (hp : 0 ≤ P) :
    1+|sampleAngle P β| ≤ 1+P^5*|β| ∧ 1+P^5*|β| ≤ 8*(1+|sampleAngle P β|) := by
  have hid : |sampleAngle P β| = (Real.pi/16)*(P^5*|β|) := by
    simp only [sampleAngle,abs_mul,abs_pow,abs_div,abs_of_nonneg hp,
      abs_of_pos Real.pi_pos,abs_of_pos (by norm_num : (0:ℝ)<2)]
    ring
  rw [hid]
  have hu := mul_le_mul_of_nonneg_right (show Real.pi/16 ≤ 1 by linarith [Real.pi_lt_four])
    (show 0 ≤ P^5*|β| by positivity)
  have hl := mul_le_mul_of_nonneg_right (show 1 ≤ 8*(Real.pi/16) by linarith [Real.pi_gt_three])
    (show 0 ≤ P^5*|β| by positivity)
  constructor <;> linarith only [hu,hl]

theorem angle_root {P β : ℝ} {q : ℕ} (hp : 0 ≤ P) :
    Real.sqrt (height P q |β|) ≤ 3*(Real.sqrt q*Real.sqrt (1+|sampleAngle P β|)) := by
  have hs := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (angle_height (β:=β) hp).2
    (Nat.cast_nonneg q : (0:ℝ) ≤ q))
  change Real.sqrt (height P q |β|) ≤ _
  apply hs.trans
  rw [Real.sqrt_mul (Nat.cast_nonneg q),Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 8)]
  have h8 : Real.sqrt 8 ≤ 3 := Real.sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩
  have h := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h8
    (Real.sqrt_nonneg (1+|sampleAngle P β|))) (Real.sqrt_nonneg (q:ℝ))
  exact h.trans_eq (by ring)

/-- Each local character row is bounded using the true dyadic side M and the
common rational height H. -/
theorem height_row {P β : ℝ} {q M U : ℕ} (hp : 1 ≤ P) (hu : 0 < U)
    (h₂ : U ≤ 2*M) (hP : (U:ℝ) ≤ 2*P) :
    characterRow q U (mellinRadius (sampleAngle P β)) ≤
      rowConstant*(1+Real.log (2*P))*(height P q |β|+M) := by
  let H := height P q |β|
  let A := sampleAngle P β
  let L := 1+Real.log (2*P)
  let C := 1+10*Real.exp 20
  have hp' := zero_lt_one.trans_le hp
  have hl : 1 ≤ L := le_add_of_nonneg_right (Real.log_nonneg (by linarith))
  have hc : 1 ≤ C := le_add_of_nonneg_right (by positivity)
  have hh : 0 ≤ H := by dsimp [H,height];positivity
  have hS : mellinRadius A ≤ C*(1+P^5*|β|) := by
    apply le_trans _ (mul_le_mul_of_nonneg_left (angle_height (β:=β) hp'.le).1 (zero_le_one.trans hc))
    dsimp [A,C,mellinRadius]
    nlinarith only [abs_nonneg (sampleAngle P β),Real.exp_pos 20]
  have hqc : (q:ℝ)*mellinRadius A ≤ C*H := by
    exact (mul_le_mul_of_nonneg_left hS (Nat.cast_nonneg q)).trans_eq (by dsimp [H,height];ring)
  have hlog : 1+Real.log U ≤ L := add_le_add le_rfl
    (Real.log_le_log (Nat.cast_pos.mpr hu) hP)
  have hlen : (U:ℝ) ≤ 2*M := by exact_mod_cast h₂
  have hterm : 4*(U:ℝ)*(1+Real.log U) ≤ 8*M*L := by
    apply (mul_le_mul (mul_le_mul_of_nonneg_left hlen (by norm_num : (0:ℝ) ≤ 4)) hlog
      (by positivity) (by positivity)).trans_eq
    ring
  have hz : 4*Real.pi*(q*mellinRadius A) ≤ rowConstant*L*H := by
    calc _ ≤ 32*(C*H) := mul_le_mul (by linarith [Real.pi_lt_four]) hqc (by
           exact mul_nonneg (Nat.cast_nonneg _) (by dsimp [mellinRadius]; positivity)) (by norm_num)
         _ = rowConstant*H := by dsimp [rowConstant,C]; ring
         _ ≤ _ := mul_le_mul_of_nonneg_right (le_mul_of_one_le_right
           (le_trans (by norm_num) rowConstant_large) hl) hh
  have ht : 8*M*L ≤ rowConstant*L*M := by
    apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (show 8 ≤ rowConstant by linarith only [rowConstant_large]) (Nat.cast_nonneg M))
      (zero_le_one.trans hl)).trans_eq
    ring
  unfold characterRow
  change 2*q*(2*Real.pi*mellinRadius A)+4*U*(1+Real.log U) ≤ rowConstant*L*(H+M)
  calc _ = 4*Real.pi*(q*mellinRadius A)+4*U*(1+Real.log U) := by ring
       _ ≤ rowConstant*L*H+rowConstant*L*M := add_le_add hz (hterm.trans ht)
       _ = _ := by ring

end KawadaWooley.QuinticFengLiu
end
end

section
noncomputable section
namespace KawadaWooley.QuinticFengLiu

private theorem row_energy {H L X R A : ℝ} (hH : 0 ≤ H) (hL : 0 ≤ L) (hX : 0 ≤ X)
    (hA : 0 ≤ A) (hr : R ≤ rowConstant*L*(H+X)) (ha : A ≤ 2*X*L^3) :
    R*A ≤ (2*rowConstant*L^4)*(X*(H+X)) := by
  have hC : 0 ≤ rowConstant := (by norm_num : (0:ℝ) ≤ 32).trans rowConstant_large
  exact (mul_le_mul hr ha hA (by positivity)).trans_eq (by ring)

/-- Inserting the two local second moments and taking their geometric mean
introduces four logarithmic factors. -/
theorem hybrid_scale {P β A B : ℝ} {q M U Y V : ℕ} (hp : 1 ≤ P)
    (hu : 0 < U) (hv : 0 < V) (hu₂ : U ≤ 2*M) (hv₂ : V ≤ 2*Y)
    (huP : (U:ℝ) ≤ 2*P) (hvP : (V:ℝ) ≤ 2*P) (ha₀ : 0 ≤ A) (hb₀ : 0 ≤ B)
    (ha : A ≤ 2*M*(1+Real.log (2*P))^3) (hb : B ≤ 2*Y*(1+Real.log (2*P))^3) :
    hybridTotal q U V (mellinRadius (sampleAngle P β)) A B ≤
      (2*rowConstant*(1+Real.log (2*P))^4)*Real.sqrt ((M:ℝ)*Y)*
      Real.sqrt ((height P q |β|+M)*(height P q |β|+Y)) := by
  let H := height P q |β|
  let L := 1+Real.log (2*P)
  let D := 2*rowConstant*L^4
  let S := mellinRadius (sampleAngle P β)
  have hH : 0 ≤ H := by dsimp [H,height]; positivity
  have hl : 0 ≤ L := by dsimp [L]; linarith [Real.log_nonneg (show 1≤2*P by linarith)]
  have hD : 0 ≤ D := by dsimp [D]; exact mul_nonneg (by linarith only [rowConstant_large]) (pow_nonneg hl _)
  have hS : 0 ≤ S := by dsimp [S,mellinRadius]; positivity
  have hx : characterRow q U S*A ≤ D*(M*(H+M)) := row_energy hH hl (Nat.cast_nonneg _) ha₀
    (height_row hp hu hu₂ huP) ha
  have hy : characterRow q V S*B ≤ D*(Y*(H+Y)) := row_energy hH hl (Nat.cast_nonneg _) hb₀
    (height_row hp hv hv₂ hvP) hb
  have hxy := mul_le_mul hx hy (mul_nonneg (characterRow_nonneg q V hS) hb₀)
    (mul_nonneg hD (mul_nonneg (Nat.cast_nonneg _) (add_nonneg hH (Nat.cast_nonneg _))))
  apply (Real.sqrt_le_sqrt hxy).trans_eq
  rw [show D*(M*(H+M))*(D*(Y*(H+Y))) =
    D^2*((M:ℝ)*Y)*((H+M)*(H+Y)) by ring,
    Real.sqrt_mul (mul_nonneg (sq_nonneg D) (mul_nonneg (Nat.cast_nonneg M) (Nat.cast_nonneg Y))),
    Real.sqrt_mul (sq_nonneg D),Real.sqrt_sq hD]

/-- The balanced row bound after the character and angular normalizations. -/
theorem hybrid_normalized {P β A B : ℝ} {q M U Y V : ℕ} (hp : 1 ≤ P) (hq : 0 < q)
    (hu : 0 < U) (hv : 0 < V) (hu₂ : U ≤ 2*M) (hv₂ : V ≤ 2*Y)
    (huP : (U:ℝ) ≤ 2*P) (hvP : (V:ℝ) ≤ 2*P) (ha₀ : 0 ≤ A) (hb₀ : 0 ≤ B)
    (ha : A ≤ 2*M*(1+Real.log (2*P))^3) (hb : B ≤ 2*Y*(1+Real.log (2*P))^3)
    (hmul : (M:ℝ)*Y ≤ 2*P) (hM : (M:ℝ) ≤ 10000*P^(15/16:ℝ)) (hY : (Y:ℝ) ≤ 10000*P^(15/16:ℝ)) :
    hybridTotal q U V (mellinRadius (sampleAngle P β)) A B /
      (Real.sqrt q*Real.sqrt (1+|sampleAngle P β|)) ≤
        (2400*rowConstant)*(1+Real.log (2*P))^4*weakRen P (height P q |β|) := by
  let H := height P q |β|
  let Z := 1+|sampleAngle P β|
  let L := 1+Real.log (2*P)
  let C := 2*rowConstant*L^4
  let T := Real.sqrt ((M:ℝ)*Y)*Real.sqrt ((H+M)*(H+Y))
  have hH : 0 < H := by dsimp [H,height]; positivity
  have hZ : 0 < Z := by dsimp [Z]; positivity
  have hC : 0 ≤ C := mul_nonneg (by linarith only [rowConstant_large]) (by positivity)
  have hT : 0 ≤ T := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hden : 0 < Real.sqrt q*Real.sqrt Z := mul_pos (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hq)) (Real.sqrt_pos.mpr hZ)
  have hnorm : 1/(Real.sqrt q*Real.sqrt Z) ≤ 3/Real.sqrt H :=
    (div_le_div_iff₀ hden (Real.sqrt_pos.mpr hH)).mpr
      (by rw [one_mul];exact angle_root (q:=q) (β:=β) (zero_le_one.trans hp))
  have hsize : hybridTotal q U V (mellinRadius (sampleAngle P β)) A B ≤ C*T := by
    exact (hybrid_scale (q:=q) (β:=β) hp hu hv hu₂ hv₂ huP hvP ha₀ hb₀ ha hb).trans_eq (mul_assoc ..)
  have hgeom : T/Real.sqrt H ≤ 400*weakRen P H := balanced_scale hp hH (Nat.cast_nonneg _) (Nat.cast_nonneg _) hmul hM hY
  calc _ = hybridTotal q U V (mellinRadius (sampleAngle P β)) A B * (1/(Real.sqrt q*Real.sqrt Z)) := by ring
       _ ≤ (C*T)*(3/Real.sqrt H) := mul_le_mul hsize hnorm (by positivity) (mul_nonneg hC hT)
       _ = (3*C)*(T/Real.sqrt H) := by ring
       _ ≤ (3*C)*(400*weakRen P H) := mul_le_mul_of_nonneg_left hgeom (by positivity)
       _ = _ := by dsimp [C,L,H]; ring

end KawadaWooley.QuinticFengLiu
end
end

section
namespace KawadaWooley.QuinticFengLiu
open Finset
noncomputable section

/-- The original additive rectangle at α controlled by the fixed-modulus
hybrid character mean and an explicit smoothing error. -/
theorem original_rectangle_bound {P α : ℝ} {r q B M U N V : ℕ} [NeZero q] (hr : r.Coprime q)
    (hP : 32≤P) (hFB : ⌊P⌋₊≤B) (hB : (B:ℝ)≤2*P) (hU : U≤2*M) (hV : V≤2*N)
    (hMN : (M:ℝ)*N≤2*P) (hβ : |α-(r:ℝ)/q|≤1) (k : ℕ)
    (hk : (sampleWidth P)⁻¹≤(2:ℝ)^k*mellinRadius (sampleAngle P (α-(r:ℝ)/q)))
    (a b : ℕ → ℂ)
    (haz : ∀ m∈Ioc M U,¬m.Coprime q → a m=0) (hbz : ∀ n∈Ioc N V,¬n.Coprime q → b n=0)
    (ha : (∑ m∈Ioc M U,‖a m‖^2)≤2*(M:ℝ)*(1+Real.log (2*P))^3)
    (hb : (∑ n∈Ioc N V,‖b n‖^2)≤2*(N:ℝ)*(1+Real.log (2*P))^3) :
    let T := sampleAngle P (α-(r:ℝ)/q)
    ‖QuinticBilinear.rectangle ⌊P⌋₊ B M U N V α a b‖ ≤
      (q.divisors.card:ℝ)^6/Real.sqrt q*((84+32*k)*hybridTotal q U V (mellinRadius T)
        (∑ m∈Ioc M U,‖a m‖^2) (∑ n∈Ioc N V,‖b n‖^2)/Real.sqrt (1+|T|) +
        (q.totient:ℝ)*(1280*Real.pi*Real.exp 20)) :=
  (rectangle_character_transfer α r hr _ _ _ _ _ _ a b haz hbz).trans <|
    mul_le_mul_of_nonneg_left (twisted_rectangles_bound hP hFB hB hU hV hMN hβ k hk a b haz hbz ha hb) (by positivity)

/-- After character normalization the total error from the half-integer
cutoffs is absorbed by the middle term of the Ren estimate. -/
theorem character_smoothing_weak {P H E : ℝ} {q : ℕ}
    (hp : 1≤P) (hq : 0<q) (hqP : (q:ℝ)≤P) (hE : 0≤E) :
    ((q.divisors.card:ℝ)^6/Real.sqrt q)*((q.totient:ℝ)*E) ≤
      (q.divisors.card:ℝ)^6*E*weakRen P H := by
  have hq' := Nat.cast_pos (α:=ℝ).mpr hq
  have hroot := Real.sqrt_pos.mpr hq'
  have hφ := Nat.cast_le (α:=ℝ).mpr (Nat.totient_le q)
  have hφ' : (q.totient:ℝ)/Real.sqrt q ≤ Real.sqrt q := by
    apply (div_le_iff₀ hroot).mpr
    rwa [Real.mul_self_sqrt hq'.le]
  have hsave : Real.sqrt q ≤ P^(31/32:ℝ) := by
    apply (Real.sqrt_le_sqrt hqP).trans
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le hp (by norm_num)
  have hmiddle : P^(31/32:ℝ)≤weakRen P H := by
    unfold weakRen
    linarith only [Real.sqrt_nonneg (P*H), div_nonneg (zero_le_one.trans hp) (Real.sqrt_nonneg H)]
  calc _ = (q.divisors.card:ℝ)^6*E*((q.totient:ℝ)/Real.sqrt q) := by ring
       _ ≤ _ := mul_le_mul_of_nonneg_left (hφ'.trans (hsave.trans hmiddle)) (by positivity)

end
end KawadaWooley.QuinticFengLiu
end

section
namespace KawadaWooley.QuinticFengLiu
noncomputable section
open Filter Finset

private theorem short_height {P β : ℝ} {q : ℕ} (hp : 1 ≤ P) (hq : 0 < q)
    (h : height P q |β| ≤ P^(15/16:ℝ)) : (q:ℝ) ≤ P ∧ |β| ≤ 1 := by
  have hq₁ : (1:ℝ) ≤ q := by exact_mod_cast hq
  have hh := h.trans (Real.rpow_le_self_of_one_le hp (by norm_num))
  have hp₀ := zero_lt_one.trans_le hp
  have hfactor : 1 ≤ 1+P^5*|β| := le_add_of_nonneg_right (by positivity)
  have hl : 1+P^5*|β| ≤ height P q |β| :=
    le_mul_of_one_le_left (zero_le_one.trans hfactor) hq₁
  refine ⟨(le_mul_of_one_le_right (Nat.cast_nonneg q) hfactor).trans hh,?_⟩
  by_contra! hβ
  have hP5 : P ≤ P^5 := by
    calc P = P^1 := by ring
         _ ≤ P^5 := pow_le_pow_right₀ hp (by decide)
  linarith only [hl,hh,hP5,lt_mul_of_one_lt_right (pow_pos hp₀ 5) hβ]

private theorem combine_rectangle {τ F q₀ Z A φ E D K L W : ℝ}
    (hτ : 0 ≤ τ) (hF : 0 ≤ F) (hD : 0 ≤ D) (hK : 0 ≤ K) (hE : 0 ≤ E)
    (hL : 1 ≤ L) (hW : 0 ≤ W) (hA : 0 ≤ A)
    (hf : F ≤ K*L) (ha : A/(q₀*Z) ≤ D*L^4*W)
    (he : τ/q₀*(φ*E) ≤ τ*E*W) (hq : 0 ≤ q₀) (hz : 0 ≤ Z) :
    τ/q₀*(F*A/Z+φ*E) ≤ (K*D+E)*τ*L^5*W := by
  have hl₀ := zero_le_one.trans hL
  have hm := mul_le_mul hf ha (div_nonneg hA (mul_nonneg hq hz)) (mul_nonneg hK hl₀)
  have hs := mul_le_mul_of_nonneg_left hm hτ
  have hlpow : 1 ≤ L^5 := one_le_pow₀ hL
  have htail := mul_le_mul_of_nonneg_left hlpow (mul_nonneg (mul_nonneg hτ hE) hW)
  calc _ = τ*(F*(A/(q₀*Z)))+τ/q₀*(φ*E) := by ring
       _ ≤ τ*(K*L*(D*L^4*W))+τ*E*W := add_le_add hs he
       _ ≤ τ*(K*L*(D*L^4*W))+(τ*E*W)*L^5 := by
         exact add_le_add le_rfl (by simpa only [mul_one] using htail)
       _ = _ := by ring

/-- The balanced Vaughan rectangles satisfy the uniform rational-height estimate. -/
theorem balanced_input : balancedInput 6 5 := by
  let K := 84+32*(10/Real.log 2+1)
  let D := 2400*rowConstant
  let E := 1280*Real.pi*Real.exp 20
  have hK : 0 < K := by dsimp [K]; positivity
  have hD : 0 < D := by dsimp [D]; linarith only [rowConstant_large]
  have hE : 0 < E := by dsimp [E]; positivity
  refine ⟨K*D+E,add_pos (mul_pos hK hD) hE,?_⟩
  filter_upwards [eventually_ge_atTop (32:ℝ)] with P hP
  intro α r q B M U Y V a b _ hq hr hh hFB hB hMu hU hYv hV _ hxy _ _ hM hY haz hbz ha hb
  letI : NeZero q := ⟨hq.ne'⟩
  let β := α-(r:ℝ)/q
  let H := height P q |β|
  let T := sampleAngle P β
  let L := 1+Real.log (2*P)
  have hp : 1 ≤ P := by linarith only [hP]
  have hp₀ := zero_lt_one.trans_le hp
  obtain ⟨hqP,hβ⟩ := short_height hp hq hh
  obtain ⟨k,hbands,hk⟩ := band_count hp T
  have hw : (sampleWidth P)⁻¹ ≤ (2:ℝ)^k*mellinRadius T := by simpa [sampleWidth] using hbands
  have hU₂ := hU.trans (min_le_right _ _)
  have hV₂ := hV.trans (min_le_right _ _)
  have hUP := (Nat.cast_le (α:=ℝ).mpr (hU.trans (min_le_left _ _))).trans hB
  have hVP := (Nat.cast_le (α:=ℝ).mpr (hV.trans (min_le_left _ _))).trans hB
  have raw := original_rectangle_bound hr hP hFB hB hU₂ hV₂ hxy hβ k hw a b haz hbz ha hb
  have hs := hybrid_normalized (β:=β) hp hq (lt_of_le_of_lt (Nat.zero_le _) hMu)
    (lt_of_le_of_lt (Nat.zero_le _) hYv) hU₂ hV₂ hUP hVP (by positivity) (by positivity) ha hb hxy hM hY
  have he := character_smoothing_weak (H:=H) hp hq hqP hE.le
  have hL : 1 ≤ L := le_add_of_nonneg_right (Real.log_nonneg (by linarith))
  have hk' : 84+32*(k:ℝ) ≤ K*L := by
    dsimp [K]
    linarith only [hk,hL]
  have hW : 0 ≤ weakRen P H := by unfold weakRen; positivity
  exact raw.trans (combine_rectangle (by positivity) (by positivity) hD.le hK.le hE.le hL hW
    (Real.sqrt_nonneg _) hk' hs he (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))

end
end KawadaWooley.QuinticFengLiu
end
