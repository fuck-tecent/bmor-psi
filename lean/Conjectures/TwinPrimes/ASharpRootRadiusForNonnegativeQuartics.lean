import Mathlib

namespace Quartic

noncomputable def rad (t j : ℝ) := (t-1)/(j+1)
noncomputable def price (t j : ℝ) := (t-1)^2/(t+j)
noncomputable def curve (t x : ℝ) := x*(t-x^2)/(1+x)
noncomputable def cost (t R x : ℝ) := t-x+x/R^2+2+4*R^2*(t-x-R^2)/x

def vals (t j R : ℝ) (q : Bool) := {b : ℝ |
     ∃ (u v d e h : ℝ) (z : ℂ), 0 ≤ b ∧ 0 ≤ u ∧ 0 ≤ v ∧ 0 ≤ d ∧ 0 ≤ e ∧ 0 ≤ h ∧
     t ≤ b+u+v ∧ v+e+h ≤ 1 ∧ u+v+d+2*e+h ≤ j ∧ ‖z‖ ≤ R ∧
     (b:ℂ)+2*u*z+(d+2*v:ℝ)*z^2+2*e*z^3+h*z^4=0 ∧
     (z.im ≠ 0 ∨ (q=true ∧ (2*u:ℂ)+2*(d+2*v:ℝ)*z+6*e*z^2+4*h*z^3=0))}

structure Data (t j R : ℝ) (q : Bool) (b s a k u v d e h : ℝ) : Prop where
  sp : 0 < s
  sr : s ≤ R
  lo : -s ≤ a
  hi : a ≤ s
  strict : a < s ∨ q = true
  kn : 0 ≤ k
  un : 0 ≤ u
  vn : 0 ≤ v
  dn : 0 ≤ d
  en : 0 ≤ e
  hn : 0 ≤ h
  bound : t ≤ b+u+v
  cap : v+e+h ≤ 1
  budget : u+v+d+2*e+h ≤ j
  bb : b = k*s^2
  uu : u = (e-a*h)*s^2+a*k
  dd : d+2*v = k+4*a*(e-a*h)+h*s^2

theorem root_quad {s a : ℝ} {z : ℂ} (ha : z.re = -a) (hi : s^2-a^2 = z.im^2) :
    z^2 + 2*(a:ℂ)*z + (s:ℂ)^2 = 0 := by
  apply Complex.ext
  · simp [pow_two, ha]
    nlinarith only [hi]
  · simp [pow_two, ha]
    ring

theorem root_eval {b s a k u v d e h : ℝ} {z : ℂ}
    (hd : d+2*v = k+4*a*(e-a*h)+h*s^2)
    (hz : z^2 + 2*(a:ℂ)*z + (s:ℂ)^2 = 0) :
    (b:ℂ)+2*u*z+(d+2*v:ℝ)*z^2+2*e*z^3+h*z^4 =
      ((b-k*s^2 : ℝ):ℂ) + ((2*(u-((e-a*h)*s^2+a*k)) : ℝ):ℂ)*z := by
  rw [hd]
  push_cast
  linear_combination ((k:ℂ) + 2*(e-a*(h:ℂ))*z + h*z^2)*hz

theorem root_deriv {s a k u v d e h : ℝ} {z : ℂ}
    (hd : d+2*v = k+4*a*(e-a*h)+h*s^2)
    (hz : z^2 + 2*(a:ℂ)*z + (s:ℂ)^2 = 0) (hr : z+(a:ℂ)=0) :
    (2*u:ℂ)+2*(d+2*v:ℝ)*z+6*e*z^2+4*h*z^3 =
      ((2*(u-((e-a*h)*s^2+a*k)) : ℝ):ℂ) := by
  rw [hd]
  push_cast
  linear_combination (2*(e-a*(h:ℂ)) + 2*h*z)*hz +
    (2*((k:ℂ) + 2*(e-a*(h:ℂ))*z + h*z^2))*hr

theorem unpack {t j R b : ℝ} {q : Bool} (ht : t ∈ Set.Icc (2.85:ℝ) 2.9)
    (hb : b ∈ vals t j R q) : ∃ s a k u v d e h : ℝ, Data t j R q b s a k u v d e h := by
  obtain ⟨u,v,d,e,h,z,hb₀,hu,hv,hd,he,hh,hbnd,hcap,hj,hr,hz,hcase⟩ := hb
  let s := ‖z‖
  let a := -z.re
  let k := d+2*v - 4*a*(e-a*h) - h*s^2
  have hdd : d+2*v = k+4*a*(e-a*h)+h*s^2 := by unfold k; ring
  have him : s^2-a^2 = z.im^2 := by
    simpa only [s, a, neg_sq] using Complex.sq_norm_sub_sq_re z
  have hquad : z^2 + 2*(a:ℂ)*z + (s:ℂ)^2 = 0 := root_quad (by simp [a]) him
  have hvz := (root_eval (b := b) (u := u) hdd hquad).symm.trans hz
  have hu' : 2*(u-((e-a*h)*s^2+a*k)) = 0 := by
    by_cases hi : z.im = 0
    · have hreal : z+(a:ℂ) = 0 := by apply Complex.ext <;> simp [a, hi]
      have hder := (hcase.resolve_left (not_not.mpr hi)).2
      have hdu := (root_deriv (u := u) hdd hquad hreal).symm.trans hder
      exact_mod_cast hdu
    · have hzi : 2*(u-((e-a*h)*s^2+a*k))*z.im = 0 := by
        simpa only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
          zero_mul, add_zero, zero_add, Complex.zero_im] using congrArg Complex.im hvz
      exact (mul_eq_zero.mp hzi).resolve_right hi
  have huu : u=(e-a*h)*s^2+a*k := by linarith only [hu']
  have hbb : b=k*s^2 := by
    rw [hu', Complex.ofReal_zero, zero_mul, add_zero, Complex.ofReal_eq_zero,
      sub_eq_zero] at hvz
    exact hvz
  have hlo : -s ≤ a := neg_le_neg (Complex.re_le_norm z)
  have hhi : a ≤ s := neg_le.mpr (abs_le.mp (Complex.abs_re_le_norm z)).1
  have hsp : 0 < s := by
    by_contra! hs
    have hs₀ : s = 0 := le_antisymm hs (norm_nonneg z)
    have ha₀ : a = 0 := by linarith only [hs₀,hlo,hhi]
    rw [hs₀,ha₀] at huu
    rw [hs₀] at hbb
    linarith only [ht.1,hbnd,hcap,he,hh,huu,hbb]
  have hkn : 0 ≤ k := nonneg_of_mul_nonneg_left (hbb ▸ hb₀) (sq_pos_of_pos hsp)
  have hstrict : a < s ∨ q = true := by
    rcases hhi.eq_or_lt with has | has
    · have hi : z.im = 0 := by rw [has] at him; nlinarith only [him]
      exact .inr (hcase.resolve_left (not_not.mpr hi)).1
    · exact .inl has
  exact ⟨s,a,k,u,v,d,e,h,hsp,hr,hlo,hhi,hstrict,hkn,hu,hv,hd,he,hh,hbnd,hcap,hj,hbb,huu,hdd⟩

theorem pack {t j R b s a k u v d e h : ℝ} {q : Bool}
    (D : Data t j R q b s a k u v d e h) (left : -s < a) : b ∈ vals t j R q := by
  let z : ℂ := ⟨-a, Real.sqrt (s^2-a^2)⟩
  have ha : z.re = -a := rfl
  have hi : s^2-a^2 = z.im^2 := by
    have hnn : 0 ≤ s^2-a^2 := by
      nlinarith only [mul_nonneg (sub_nonneg.mpr D.hi) (show 0 ≤ s+a by linarith only [left])]
    exact (Real.sq_sqrt hnn).symm
  have hn : ‖z‖ = s := by
    have hn' := Complex.sq_norm_sub_sq_re z
    rw [ha, neg_sq] at hn'
    exact (sq_eq_sq₀ (norm_nonneg z) D.sp.le).mp (by linarith only [hi,hn'])
  have hquad := root_quad ha hi
  have hb : 0 ≤ b := D.bb.symm ▸ mul_nonneg D.kn (sq_nonneg s)
  refine ⟨u,v,d,e,h,z,hb,D.un,D.vn,D.dn,D.en,D.hn,D.bound,D.cap,D.budget,hn.le.trans D.sr,?_,?_⟩
  · rw [root_eval D.dd hquad, D.bb, D.uu]
    simp
  · by_cases hz : z.im = 0
    · have hq : q = true := by
        refine D.strict.resolve_left (fun ht => ?_)
        rw [hz] at hi
        nlinarith only [hi,mul_pos (sub_pos.mpr ht) (show 0 < s+a by linarith only [left])]
      have hr : z + (a:ℂ) = 0 := by apply Complex.ext <;> simp [ha,hz]
      refine .inr ⟨hq, ?_⟩
      rw [root_deriv D.dd hquad hr, D.uu]
      simp
    · exact .inl hz

theorem build_big {t j R b : ℝ} {q : Bool}
    (ht : t ∈ Set.Icc (2.85:ℝ) 2.9) (hR : 1.5 < R) (hb : 0 < b)
    (hd : b < t-R^2) (hc : cost t R b ≤ j)
    (hq : curve t R < b ∨ (curve t R = b ∧ q = true)) : b ∈ vals t j R q := by
  let k := b/R^2
  let a := R^2*(t-b-R^2)/b
  have hRp : 0 < R := by linarith only [hR]
  have hDen : 0 < 1+R := by linarith only [hRp]
  have hap : 0 < a := div_pos
    (mul_pos (sq_pos_of_pos hRp) (by linarith only [hd])) hb
  have hkp : 0 < k := by unfold k; positivity
  have hab : a < R ∨ (a = R ∧ q = true) := by
    unfold curve at hq
    rcases hq with hlt | ⟨heq, hq⟩
    · left
      apply (div_lt_iff₀ hb).mpr
      linarith only [mul_lt_mul_of_pos_left ((div_lt_iff₀ hDen).mp hlt) hRp]
    · refine .inr ⟨(div_eq_iff hb.ne').mpr ?_, hq⟩
      have hw := (div_eq_iff hDen.ne').mp heq
      linear_combination R * hw
  have hle : a ≤ R := hab.elim LT.lt.le (fun h => h.1.le)
  have hstrict : a < R ∨ q = true := hab.imp_right And.right
  have hleft : -R < a := by linarith only [hRp, hap]
  refine pack (s := R) (a := a) (k := k) (u := t-b) (v := 0)
    (d := k+4*a) (e := 1) (h := 0) ?_ hleft
  refine ⟨hRp, le_rfl, hleft.le, hle, hstrict, hkp.le, ?_, le_rfl, ?_,
    zero_le_one, le_rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hb₁ : b < 1 := by nlinarith only [ht.2, hd, hR]
    linarith only [ht.1, hb₁]
  · positivity
  · linarith
  · norm_num
  · calc
      _ = cost t R b := by unfold cost k a; ring
      _ ≤ _ := hc
  · exact (div_mul_cancel₀ b (pow_ne_zero 2 hRp.ne')).symm
  · unfold k a
    field_simp
    ring
  · ring

theorem build_zero {t j R : ℝ} {q : Bool}
    (ht : t ∈ Set.Icc (2.85:ℝ) 2.9) (hj : j ∈ Set.Icc (11.25:ℝ) 12)
    (hR : Real.sqrt t ≤ R) : 0 ∈ vals t j R q := by
  have htp : 0 < t := by linarith only [ht.1]
  have hsp := Real.sqrt_pos.mpr htp
  refine pack (s := Real.sqrt t) (a := 0) (k := 0) (u := t) (v := 0)
    (d := 0) (e := 1) (h := 0) ?_ (neg_neg_of_pos hsp)
  refine ⟨hsp, hR, (neg_neg_of_pos hsp).le, hsp.le, .inl hsp, le_rfl, htp.le,
    le_rfl, le_rfl, zero_le_one, le_rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp
  · norm_num
  · linarith only [ht.2, hj.1]
  · simp
  · simp [Real.sq_sqrt htp.le]
  · simp

theorem small_force {x y c z s a : ℝ} {q : Bool} (hc : 0 < c) (hz : 0 < z)
    (ha : a ≤ s) (hstrict : a < s ∨ q = true) (he : c*(s-a) ≤ z*(y-x)) :
    x < y ∨ (x = y ∧ q = true) := by
  rcases lt_or_ge x y with h | h
  · exact Or.inl h
  have hn := mul_nonneg hc.le (sub_nonneg.mpr ha)
  have hxy : x = y := by
    by_contra hne
    have ht := mul_neg_of_pos_of_neg hz (sub_neg.mpr (lt_of_le_of_ne h (Ne.symm hne)))
    exact ht.not_ge (hn.trans he)
  refine Or.inr ⟨hxy, hstrict.resolve_left (fun hlt => ?_)⟩
  rw [hxy, sub_self, mul_zero] at he
  exact (mul_pos hc (sub_pos.mpr hlt)).not_ge he

theorem small_rad_est {t j R b s a k u v d e h : ℝ} {q : Bool}
    (D : Data t j R q b s a k u v d e h) (hs : s ≤ 1/4) :
    (1-s)*k*(s-a) ≤ s*(j+1)-(t-1) := by
  have hs0 := D.sp
  have hs1 : 0 ≤ 1-s := by linarith
  have hs2 : s^2 ≤ (1/4:ℝ)^2 := pow_le_pow_left₀ hs0.le hs 2
  have hs3 : s^3 ≤ (1/4:ℝ)^3 := pow_le_pow_left₀ hs0.le hs 3
  have hsa : 0 ≤ s+a := by linarith only [D.lo]
  have hsq : 0 ≤ s^2-a^2 := by
    linarith only [mul_nonneg (sub_nonneg.mpr D.hi) hsa]
  have he : 0 ≤ (1-5*s^2+s^3+4*s*(s+a))*e := by
    apply mul_nonneg _ D.en
    have : 0 ≤ 1-5*s^2 := by linarith only [hs2]
    positivity
  have hh : 0 ≤ (1-4*s^3+s^4+4*s*(s^2-a^2)+(1-s)*(s+a)*s^2)*h := by
    apply mul_nonneg _ D.hn
    have : 0 ≤ 1-4*s^3 := by linarith only [hs3]
    positivity
  have hu : u+(d+2*v) ≤ j+1 := by
    linarith only [D.budget, D.cap, D.en, D.hn]
  calc
    _ ≤ s*(u+(d+2*v))+e+h-(b+u) := by
      rw [D.dd, D.uu, D.bb]
      linarith only [he, hh]
    _ ≤ _ := by
      linarith only [mul_le_mul_of_nonneg_left hu hs0.le, D.bound, D.cap]

theorem small_price_est {t j R b s a k u v d e h : ℝ} {q : Bool}
    (D : Data t j R q b s a k u v d e h) (hs : s ≤ 1) (r : ℝ) (hr : 0 < r)
    (ha : 0 ≤ 1+a*s^2) :
    2*r*k*(s-a) ≤ (1+r)^2*b-(2*r+r^2)*(t-1)+r^2*(j+1) := by
  have hs1 : 0 ≤ 1-s^2 := by nlinarith only [D.sp, hs]
  have ha1 : 0 ≤ 1+a := by linarith only [hs, D.lo]
  have hsa : 0 ≤ s+a := by linarith only [D.lo]
  have hsq : 0 ≤ s^2-a^2 := by
    linarith only [mul_nonneg (sub_nonneg.mpr D.hi) hsa]
  have he : 0 ≤ (2*r*(1-s^2)+4*r^2*(1+a))*e := by
    apply mul_nonneg _ D.en
    positivity
  have hh : 0 ≤ (2*r*(1+a*s^2)+r^2*(3*(1-s^2)+4*(s^2-a^2)))*h := by
    apply mul_nonneg _ D.hn
    positivity
  have hk := mul_nonneg (sq_nonneg (s-r)) D.kn
  have hu : u+(d+2*v)+3*e+2*h ≤ j+1 := by linarith only [D.budget, D.cap]
  have hl : t-1+e+h ≤ b+u := by linarith only [D.bound, D.cap]
  calc
    _ ≤ b-2*r*u+r^2*(d+2*v)+(2*r+4*r^2)*e+(2*r+3*r^2)*h := by
      rw [D.dd, D.uu, D.bb]
      linarith only [he, hh, hk]
    _ ≤ _ := by
      linarith only [mul_le_mul_of_nonneg_left hu (sq_nonneg r),
        mul_le_mul_of_nonneg_left hl (show 0 ≤ 2*r+r^2 by positivity)]

theorem small {t j R b s a k u v d e h : ℝ} {q : Bool}
    (ht : t ∈ Set.Icc (2.85:ℝ) 2.9) (hj : j ∈ Set.Icc (11.25:ℝ) 12)
    (D : Data t j R q b s a k u v d e h) (hs : s ≤ 1) :
    (rad t j < s ∨ (rad t j = s ∧ q = true)) ∧
    (price t j < b ∨ (price t j = b ∧ q = true)) := by
  have ht1 : 0 < t-1 := by linarith [ht.1]
  have hj1 : 0 < j+1 := by linarith [hj.1]
  have htj : 0 < t+j := by linarith [ht.1, hj.1]
  let r := rad t j
  have hr : 0 < r := div_pos ht1 hj1
  have hrad : r*(j+1) = t-1 := div_mul_cancel₀ _ hj1.ne'
  have hr4 : r ≤ 1/4 := (div_le_iff₀ hj1).mpr (by linarith [ht.2, hj.1])
  have hs2 : 0 ≤ 1-s^2 := by nlinarith only [D.sp, hs]
  have ha : 0 ≤ 1+a*s^2 := by
    have ha1 : 0 ≤ 1+a := by linarith only [hs, D.lo]
    linarith only [hs2, mul_nonneg ha1 (sq_nonneg s)]
  have hk : 0 < k := by
    by_contra! hkn
    have hk0 := le_antisymm hkn D.kn
    have hle : t-1+e+h ≤ b+u := by linarith only [D.bound, D.cap]
    rw [D.uu, D.bb, hk0] at hle
    linarith only [hle, ht1, mul_nonneg hs2 D.en, mul_nonneg ha D.hn]
  constructor
  · rcases lt_or_ge r s with hlt | hle
    · exact Or.inl hlt
    have hs4 := hle.trans hr4
    apply small_force (mul_pos (show 0 < 1-s by linarith) hk) hj1 D.hi D.strict
    change (1-s)*k*(s-a) ≤ (j+1)*(s-r)
    linarith only [hrad, small_rad_est D hs4]
  · have heq : (1+r)*price t j = r*(t-1) := by
      unfold r price rad
      field_simp
      ring
    apply small_force (show 0 < 2*r*k by positivity) (show 0 < (1+r)^2 by positivity)
      D.hi D.strict
    have hm := congrArg (fun x : ℝ => r*x) hrad
    have hn := congrArg (fun x : ℝ => (1+r)*x) heq
    linarith only [small_price_est D hs r hr ha, hm, hn]

theorem curve_lt {t R S : ℝ} (ht : t ∈ Set.Icc (2.85:ℝ) 2.9)
    (hR : 1 ≤ R) (hS : R < S) : curve t S < curve t R := by
  have hs : 1 ≤ S := hR.trans hS.le
  have hrs := one_le_mul_of_one_le_of_one_le hR hs
  have h : 0 < S^2+R*S+R^2+R*S*(R+S)-t := by
    linarith only [ht.2, hrs, (show 1 ≤ R^2 from one_le_pow₀ hR), (show 1 ≤ S^2 from one_le_pow₀ hs),
      one_le_mul_of_one_le_of_one_le hrs (show 1 ≤ R+S by linarith)]
  unfold curve
  apply (div_lt_div_iff₀ (by linarith : 0 < 1+S) (by linarith : 0 < 1+R)).mpr
  linarith only [mul_pos (sub_pos.mpr hS) h]

theorem crossing {t j : ℝ} (ht : t ∈ Set.Icc (2.85:ℝ) 2.9)
    (hj : j ∈ Set.Icc (11.25:ℝ) 12) :
    ∃! A : ℝ, A ∈ Set.Ioo (1.5:ℝ) 1.6 ∧ curve t A = price t j := by
  have htj : 0 < t+j := by linarith only [ht.1,hj.1]
  have hlo : 0.22 < price t j := by
    apply (lt_div_iff₀ htj).mpr
    linarith only [ht.2,hj.2,pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1.85)
      (show 1.85 ≤ t-1 by linarith only [ht.1]) 2]
  have hhi : price t j < 0.28 := by
    apply (div_lt_iff₀ htj).mpr
    linarith only [ht.1,hj.1,pow_le_pow_left₀ (by linarith only [ht.1] : 0 ≤ t-1)
      (show t-1 ≤ 1.9 by linarith only [ht.2]) 2]
  let P := fun x : ℝ => x*(t-x^2)-price t j*(1+x)
  have hp : Continuous P := by unfold P; fun_prop
  have hp1 : 0 < P 1.5 := by unfold P; linarith only [ht.1,hhi]
  have hp2 : P 1.6 < 0 := by unfold P; linarith only [ht.2,hlo]
  obtain ⟨A,hA,hPA⟩ := intermediate_value_Ioo' (by norm_num : (1.5:ℝ) ≤ 1.6)
    hp.continuousOn (show (0:ℝ) ∈ Set.Ioo (P 1.6) (P 1.5) from ⟨hp2,hp1⟩)
  have he : curve t A = price t j :=
    (div_eq_iff (by linarith only [hA.1] : 1+A ≠ 0)).mpr (sub_eq_zero.mp hPA)
  refine ⟨A,⟨hA,he⟩,?_⟩
  rintro B ⟨hB,hB'⟩
  rcases lt_trichotomy B A with h|h|h
  · exact ((curve_lt ht (by linarith only [hB.1]) h).ne (he.trans hB'.symm)).elim
  · exact h
  · exact ((curve_lt ht (by linarith only [hA.1]) h).ne (hB'.trans he.symm)).elim

theorem cost_lt {t R x y : ℝ} (hR : 1.5 < R) (hs : R^2 < t) (hx : 0 < x) (hy : x < y) :
    cost t R y < cost t R x := by
  have hsq : 1 < R^2 := by nlinarith only [hR]
  have hd := div_lt_self (sub_pos.mpr hy) hsq
  rw [sub_div] at hd
  have hc : 4*R^2*(t-y-R^2)/y < 4*R^2*(t-x-R^2)/x := by
    apply (div_lt_div_iff₀ (hx.trans hy) hx).mpr
    linarith only [mul_pos (mul_pos (zero_lt_one.trans hsq) (sub_pos.mpr hs))
      (sub_pos.mpr hy)]
  unfold cost
  linarith only [hd,hc]

theorem priced {t j R : ℝ} (ht : t ∈ Set.Icc (2.85:ℝ) 2.9)
    (hj : j ∈ Set.Icc (11.25:ℝ) 12) (hR : 1.5 < R) (hs : R^2 < t) :
    ∃! x : ℝ, x ∈ Set.Ioo 0 (t-R^2) ∧ cost t R x = j := by
  have hsq : 2 < R^2 := by nlinarith only [hR]
  have hr : 0 < R^2 := by linarith only [hsq]
  have htr := sub_pos.mpr hs
  let P := fun x : ℝ => (t-x+x/R^2+2-j)*x+4*R^2*(t-x-R^2)
  have hp : Continuous P := by
    unfold P
    simp only [div_eq_mul_inv]
    fun_prop
  have hp1 : 0 < P 0 := by
    simpa only [P,mul_zero,zero_add,sub_zero] using
      mul_pos (mul_pos (by norm_num : (0:ℝ) < 4) hr) htr
  have hp2 : P (t-R^2) < 0 := by
    have hdiv : (t-R^2)/R^2 < 1 := (div_lt_one hr).mpr (by linarith only [ht.2,hsq])
    have hneg : t-(t-R^2)+(t-R^2)/R^2+2-j < 0 :=
      by linarith only [hdiv,ht.2,hj.1,hs]
    unfold P
    rw [show t-(t-R^2)-R^2 = 0 by ring,mul_zero,add_zero]
    exact mul_neg_of_neg_of_pos hneg htr
  obtain ⟨x,hx,hpx⟩ := intermediate_value_Ioo' htr.le hp.continuousOn
    (show (0:ℝ) ∈ Set.Ioo (P (t-R^2)) (P 0) from ⟨hp2,hp1⟩)
  have he : cost t R x = j := by
    have hdiv : 4*R^2*(t-x-R^2)/x = j-(t-x+x/R^2+2) := by
      apply (div_eq_iff hx.1.ne').mpr
      unfold P at hpx
      linarith only [hpx]
    unfold cost
    rw [hdiv]
    ring
  refine ⟨x,⟨hx,he⟩,?_⟩
  rintro y ⟨hy,hy'⟩
  rcases lt_trichotomy y x with h|h|h
  · exact ((cost_lt hR hs hy.1 h).ne (he.trans hy'.symm)).elim
  · exact h
  · exact ((cost_lt hR hs hx.1 h).ne (hy'.trans he.symm)).elim

theorem param {t j : ℝ} (ht : t ∈ Set.Icc (2.85:ℝ) 2.9) (hj : j ∈ Set.Icc (11.25:ℝ) 12) :
    0 < rad t j ∧ rad t j < 1 ∧ 0 < price t j ∧ price t j < 0.3 ∧
    2 ≤ (j+1)/(1+rad t j) ∧
    (j+1)/(1+rad t j)*(rad t j)^2 = price t j ∧ rad t j*(j+1) = t-1 := by
  obtain ⟨t0,t1⟩ := ht
  obtain ⟨j0,j1⟩ := hj
  have jp : 0 < j+1 := by linarith
  have tj : 0 < t+j := by linarith
  have rp : 0 < rad t j := div_pos (by linarith) jp
  have rs : rad t j < 1 := (div_lt_iff₀ jp).2 (by linarith)
  have rz : rad t j * (j+1) = t-1 := div_mul_cancel₀ _ jp.ne'
  refine ⟨rp,rs,div_pos (by nlinarith) tj,(div_lt_iff₀ tj).2 ?_,
    (le_div_iff₀ (by linarith : 0 < 1 + rad t j)).2 (by linarith),?_,rz⟩
  · nlinarith
  · have ra : (1+rad t j)*(j+1) = t+j := by linarith
    unfold price
    field_simp
    nlinarith only [congrArg (fun x : ℝ => x^2) rz,
      congrArg (fun x : ℝ => x * ((j+1)*(rad t j)^2)) ra,
      congrArg (fun x : ℝ => (1+rad t j) * x^2) rz]

theorem big_cap {t j R b s a k u v d e h : ℝ} {q : Bool}
    (ht : t ∈ Set.Icc (2.85:ℝ) 2.9)
    (D : Data t j R q b s a k u v d e h) (hs : 1 < s)
    (hsq : s^2 < t) (hb : b ≤ 0.3) :
    e-a*h+v ≤ 1 ∧ t ≤ b+s^2+a*k ∧ 2.25 < s^2 ∧ 0 < k := by
  have hsq1 : 1 < s^2 := by nlinarith
  have hks : k ≤ b := by nlinarith only [D.bb, mul_nonneg D.kn (sub_nonneg.mpr hsq1.le)]
  have hc : e-a*h+v ≤ 1 := by
    by_cases ha : -1 ≤ a
    · nlinarith only [D.cap, mul_nonneg D.hn (show 0 ≤ 1 + a by linarith)]
    have hv : v ≤ 1 := by linarith [D.cap,D.en,D.hn]
    by_contra! bad
    have hc1 : 0 < e-a*h := by linarith
    have hsv : h*s^2 ≤ (1-v)*s^2 :=
      mul_le_mul_of_nonneg_right (by linarith [D.cap,D.en]) (sq_nonneg s)
    have hh2 : h*s^2 ≤ 3*(1-v) :=
      hsv.trans (by nlinarith only [mul_nonneg (sub_nonneg.mpr hv) (show 0 ≤ 3-s^2 by linarith [ht.2])])
    nlinarith only [D.dd,D.dn,hks,hb,hh2,bad,D.vn,
      mul_nonpos_of_nonpos_of_nonneg (show a+1 ≤ 0 by linarith) hc1.le]
  have hbt : t ≤ b+s^2+a*k := by
    nlinarith only [D.bound,D.uu,mul_nonneg D.vn (sub_nonneg.mpr hsq1.le),
      mul_nonneg (sub_nonneg.mpr hc) (sq_nonneg s)]
  have hk : 0 < k := by
    by_contra! bad
    have : k = 0 := le_antisymm bad D.kn
    rw [this, mul_zero, add_zero] at hbt
    rw [D.bb, this, zero_mul] at hbt
    linarith
  have hak : a*k < b := by
    nlinarith only [D.bb, mul_pos (show 0 < s^2-a by nlinarith [D.hi]) hk]
  exact ⟨hc,hbt,by linarith [ht.1],hk⟩

theorem big_curve {t j R b s a k u v d e h : ℝ} {q : Bool}
    (ht : t ∈ Set.Icc (2.85:ℝ) 2.9)
    (D : Data t j R q b s a k u v d e h) (hs : 1 < s)
    (hsq : s^2 < t) (hb : b ≤ 0.3) :
    curve t s < b ∨ (curve t s = b ∧ q = true) := by
  obtain ⟨_,hbt,_,hk⟩ := big_cap ht D hs hsq hb
  have sp := D.sp
  have cmp : s*(t-s^2) ≤ b*(1+s) := by
    nlinarith only [D.bb,mul_le_mul_of_nonneg_left hbt sp.le,
      mul_nonneg (sub_nonneg.mpr D.hi) (mul_pos sp hk).le]
  rcases ((div_le_iff₀ (by linarith : 0 < 1+s)).2 cmp).lt_or_eq with hy|hy
  · exact Or.inl hy
  refine Or.inr ⟨hy, D.strict.resolve_left fun ha => ?_⟩
  have eq := (div_eq_iff (by linarith : (1+s) ≠ 0)).1 hy
  nlinarith only [D.bb,mul_le_mul_of_nonneg_left hbt sp.le,eq,
    mul_pos (sub_pos.mpr ha) (mul_pos sp hk)]

theorem big_cost {t j R b s a k u v d e h : ℝ} {q : Bool}
    (ht : t ∈ Set.Icc (2.85:ℝ) 2.9)
    (D : Data t j R q b s a k u v d e h) (hs : 1 < s)
    (hsq : s^2 < t) (hb : b ≤ 0.3) (hd : b < t-s^2) :
    0 < b ∧ cost t s b ≤ j := by
  obtain ⟨hcap,hbt,hs2,hk⟩ := big_cap ht D hs hsq hb
  have sp := D.sp
  have bp : 0 < b := by rw [D.bb]; positivity
  have ap : 0 < a := pos_of_mul_pos_left (by linarith : 0 < a*k) hk.le
  have ea : e-a*h ≤ e := sub_le_self _ (mul_nonneg ap.le D.hn)
  have ce : 0 ≤ 1-(e-a*h) := by linarith [D.vn]
  have hks : k ≤ 0.3 := by
    nlinarith only [D.bb,hb,mul_nonneg hk.le (show 0 ≤ s^2-1 by linarith)]
  have hka : k*(a+1) ≤ s^2-1 := by
    have a2 : a ≤ 2 := by nlinarith [D.hi,ht.2]
    nlinarith only [hks,hs2,mul_nonneg hk.le (sub_nonneg.mpr a2)]
  have slack : (1-(e-a*h))*(s^2-1) ≤ a*k-(t-b-s^2) := by
    nlinarith only [D.bound,D.uu,hcap]
  have prc : 4*(t-b-s^2) ≤ k*(j-(t-b)-k-2) := by
    have hh : t-b+k+4*a*(e-a*h)+2*e-2*v ≤ j := by
      linarith [D.budget,D.bound,D.dd,D.hn,mul_nonneg D.hn (sq_nonneg s)]
    have hh' : t-b+k+4*a+2 - 4*(1-(e-a*h))*(a+1) ≤ j := by
      linarith [show 2*(1-e)+2*v ≤ 4*(1-(e-a*h)) by linarith]
    nlinarith only [slack, mul_le_mul_of_nonneg_left hka ce,
      mul_le_mul_of_nonneg_left hh' hk.le]
  refine ⟨bp,?_⟩
  have bk : b/s^2 = k := (div_eq_iff (pow_ne_zero 2 sp.ne')).2 D.bb
  unfold cost
  rw [bk, ← le_sub_iff_add_le', div_le_iff₀ bp, D.bb]
  nlinarith only [mul_le_mul_of_nonneg_right prc (sq_nonneg s),
     congrArg (fun x : ℝ => x*k*s^2) D.bb, congrArg (fun x : ℝ => x*s^2) D.bb]

theorem cost_move {t b s R : ℝ} (ht : t ∈ Set.Icc (2.85:ℝ) 2.9)
    (hs : 1 < s) (hs2 : 2.25 < s^2) (hsr : s ≤ R) (hb : 0 < b) :
    cost t R b ≤ cost t s b := by
  have sp : 0 < s := by linarith
  have rp : 0 < R := by linarith
  have sr2 : s^2 ≤ R^2 := by nlinarith
  have hh : R^2*(t-b-R^2) ≤ s^2*(t-b-s^2) := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr sr2)
      (show 0 ≤ R^2+s^2-(t-b) by linarith [ht.2])]
  unfold cost
  exact add_le_add (add_le_add (add_le_add le_rfl (div_le_div_of_nonneg_left hb.le (by positivity) sr2)) le_rfl) (div_le_div_of_nonneg_right (by linarith only [hh]) hb.le)
def result (Z : Set ℝ) (b : ℝ) (achieved : Prop) :=
  Z.Nonempty ∧ IsGLB Z b ∧ (b ∈ Z ↔ achieved)

theorem finish {Z : Set ℝ} {b : ℝ} {P : Prop}
    (lower : ∀ c ∈ Z, b < c ∨ (b = c ∧ P)) (hit : P → b ∈ Z)
    (nearby : ∀ y : ℝ, b < y → ∃ c ∈ Z, c < y) : result Z b P := by
  obtain ⟨c,hc,_⟩ := nearby (b+1) (by linarith)
  refine ⟨⟨c,hc⟩,⟨fun {x} hx => ?_,fun {x} hx => ?_⟩,fun hb => ?_,hit⟩
  · rcases lower x hx with h | h
    · exact h.le
    · exact h.1.le
  · by_contra! h
    obtain ⟨z,hz,hzx⟩ := nearby x h
    exact hzx.not_ge (hx hz)
  · exact ((lower b hb).resolve_left (lt_irrefl b)).2

theorem build_small {t j R c : ℝ} {q : Bool} (ht : t ∈ Set.Icc (2.85:ℝ) 2.9)
    (hj : j ∈ Set.Icc (11.25:ℝ) 12) (hR : rad t j ≤ R)
    (hc : price t j < c ∨ (price t j = c ∧ q = true))
    (hup : c ≤ (j+1)/(1+rad t j)*R^2) : c ∈ vals t j R q := by
  obtain ⟨rp,_,bp,_,k2,bk,eq⟩ := param ht hj
  let r := rad t j
  let k := (j+1)/(1+r)
  let s := Real.sqrt (c/k)
  change 2 ≤ k at k2
  change k*r^2 = price t j at bk
  change 0 < r at rp
  change r*(j+1) = t-1 at eq
  change c ≤ k*R^2 at hup
  have kp : 0 < k := by linarith
  have ck : price t j ≤ c := hc.elim (fun h => h.le) (fun h => h.1.le)
  have cp : 0 < c := bp.trans_le ck
  have sp : 0 < s := Real.sqrt_pos.2 (div_pos cp kp)
  have cs : c = k*s^2 := by
    rw [show s^2 = c/k from Real.sq_sqrt (div_pos cp kp).le, mul_div_cancel₀ _ kp.ne']
  have r2 : r^2 ≤ s^2 := le_of_mul_le_mul_left (by linarith) kp
  have s2 : s^2 ≤ R^2 := le_of_mul_le_mul_left (by linarith) kp
  have rs : r ≤ s := by nlinarith
  have sr : s ≤ R := by nlinarith [show r ≤ R from hR]
  have su : r < s ∨ q = true := by
    rcases rs.lt_or_eq with h|h
    · exact Or.inl h
    rw [← h] at cs
    exact Or.inr (hc.resolve_left (by linarith)).2
  have ku : k*(1+r) = j+1 := div_mul_cancel₀ _ (by linarith : (1+r) ≠ 0)
  have tu : t = price t j + r*k+1 := by
    nlinarith only [eq,bk,congrArg (fun x : ℝ => r*x) ku]
  refine pack (s := s) (a := r) (k := k) (u := r*k) (v := 1)
    (d := k-2) (e := 0) (h := 0) ?_ (by linarith)
  exact ⟨sp,sr,by linarith,rs,su,kp.le,(mul_pos rp kp).le,by norm_num,
    by linarith,le_rfl,le_rfl,by linarith,by norm_num,by linarith,cs,by ring,by ring⟩

theorem before {t j R A : ℝ} {q : Bool} (ht : t ∈ Set.Icc (2.85:ℝ) 2.9)
    (hj : j ∈ Set.Icc (11.25:ℝ) 12) (hA : A ∈ Set.Ioo (1.5:ℝ) 1.6)
    (hB : curve t A = price t j)
    (hok : ¬ (R < rad t j ∨ (R = rad t j ∧ q = false))) (hRA : R ≤ A) :
    result (vals t j R q) (price t j) (q = true) := by
  obtain ⟨rp,_,_,bp,k2,bk,_⟩ := param ht hj
  have hr : rad t j ≤ R := le_of_not_gt (fun h => hok (Or.inl h))
  let k := (j+1)/(1+rad t j)
  change k * (rad t j)^2 = price t j at bk
  have kp : 0 < k := lt_of_lt_of_le (by norm_num : (0:ℝ)<2) k2
  have hu : price t j ≤ k*R^2 := by rw [← bk]; gcongr
  apply finish
  · intro b hb
    by_cases hb' : price t j < b
    · exact Or.inl hb'
    obtain ⟨s,a,k',u,v,d,e,h,D⟩ := unpack ht hb
    rcases le_or_gt s 1 with hs|hs
    · exact (small ht hj D hs).2
    have sa := D.sr.trans hRA
    have sq : s^2 < t := by nlinarith [hA.2,ht.1]
    have hz := big_curve ht D hs sq (by linarith)
    rcases sa.lt_or_eq with l|l
    · have hu' := curve_lt ht hs.le l
      rcases hz with he|⟨he,_⟩ <;> exact Or.inl (by linarith)
    · rwa [l,hB] at hz
  · intro hq
    exact build_small ht hj hr (.inr ⟨rfl,hq⟩) hu
  · intro y hy
    rcases hr.lt_or_eq with h|h
    · have st : price t j < k*R^2 := by rw [← bk]; gcongr
      obtain ⟨c,hc,hu'⟩ := exists_between (lt_min hy st)
      exact ⟨c,build_small ht hj hr (.inl hc) (lt_min_iff.mp hu').2.le,(lt_min_iff.mp hu').1⟩
    · have hq : q = true := by
        by_contra no
        exact hok (.inr ⟨h.symm,by simpa using no⟩)
      exact ⟨_,build_small ht hj hr (.inr ⟨rfl,hq⟩) hu,hy⟩

theorem at_cross {t j A : ℝ} (ht : t ∈ Set.Icc (2.85:ℝ) 2.9)
    (hj : j ∈ Set.Icc (11.25:ℝ) 12) (hA : A ∈ Set.Ioo (1.5:ℝ) 1.6)
    (hB : curve t A = price t j) : cost t A (price t j) < j := by
  have ap : 0 < A := by linarith [hA.1]
  have bp := (param ht hj).2.2.1
  have h := (div_eq_iff (show 1+A ≠ 0 by linarith)).mp hB
  have hc : 4*A^2*(t-price t j-A^2)/price t j = 4*A := by
    apply (div_eq_iff bp.ne').2
    linear_combination 4*A*h
  have b2 : 0.2 < price t j :=
    (lt_div_iff₀ (show 0 < t+j by linarith [ht.1,hj.1])).2 (by nlinarith [ht.1,ht.2,hj.2])
  have hq : price t j/A^2 ≤ price t j/2 := by
    exact div_le_div_of_nonneg_left bp.le (by norm_num) (by nlinarith [hA.1])
  unfold cost
  rw [hc]
  linarith [hA.2,ht.2,hj.1]

theorem middle_lower {t j R b x : ℝ} {q : Bool}
    (ht : t ∈ Set.Icc (2.85:ℝ) 2.9) (hj : j ∈ Set.Icc (11.25:ℝ) 12)
    (hR : 1.5 < R) (hs : R^2 < t)
    (hx : x ∈ Set.Ioo 0 (t-R^2)) (he : cost t R x = j)
    (hB : max (curve t R) x < price t j) (hb : b ∈ vals t j R q) :
    max (curve t R) x < b ∨
      (max (curve t R) x = b ∧ (q = true ∨ curve t R < x)) := by
  by_cases hit : max (curve t R) x < b
  · exact .inl hit
  have low := (not_lt.mp hit).trans_lt hB
  have b03 := low.trans (param ht hj).2.2.2.1
  obtain ⟨s,a,k,u,v,d,e,h,D⟩ := unpack ht hb
  have sr := D.sr
  have sp := D.sp
  have ls : 1 < s := by
    by_contra! bad
    rcases (small ht hj D bad).2 with l|⟨l,_⟩ <;> linarith
  have st : s^2 < t := by nlinarith
  obtain ⟨_,_,s2,_⟩ := big_cap ht D ls st b03.le
  have curveD : curve t R < b ∨ (curve t R = b ∧ q = true) := by
    have cc := big_curve ht D ls st b03.le
    rcases sr.lt_or_eq with l|l
    · have cmp := curve_lt ht ls.le l
      rcases cc with l|⟨l,_⟩ <;> exact Or.inl (by linarith)
    · rwa [l] at cc
  have xb : x ≤ b := by
    by_contra! bad
    have hd : b < t-s^2 := by nlinarith [hx.2]
    obtain ⟨bp,hj'⟩ := big_cost ht D ls st b03.le hd
    have c := (cost_move ht ls s2 sr bp).trans hj'
    linarith [cost_lt hR hs bp bad]
  have e1 : max (curve t R) x = b :=
    le_antisymm (max_le (curveD.elim LT.lt.le (fun l => l.1.le)) xb) (not_lt.mp hit)
  refine Or.inr ⟨e1,?_⟩
  rcases curveD with l|l
  · exact Or.inr (by by_contra! bad; rw [max_eq_left bad] at e1; linarith)
  · exact Or.inl l.2

theorem middle {t j R A : ℝ} {q : Bool}
    (ht : t ∈ Set.Icc (2.85:ℝ) 2.9) (hj : j ∈ Set.Icc (11.25:ℝ) 12)
    (hA : A ∈ Set.Ioo (1.5:ℝ) 1.6) (hB : curve t A = price t j)
    (hRA : A < R) (hs : R^2 < t) :
    ∃! x : ℝ, x ∈ Set.Ioo 0 (t-R^2) ∧ cost t R x = j ∧
      result (vals t j R q) (max (curve t R) x) (q = true ∨ curve t R < x) := by
  have hR := hA.1.trans hRA
  obtain ⟨x,⟨hx,he⟩,uniq⟩ := priced ht hj hR hs
  refine ⟨x,⟨hx,he,?_⟩,fun y hy => uniq y ⟨hy.1,hy.2.1⟩⟩
  have bp := (param ht hj).2.2.1
  have ba : cost t R (price t j) < j := by
    have h := cost_move ht (show 1 < A by linarith [hA.1])
      (by nlinarith [hA.1]) hRA.le bp
    exact h.trans_lt (at_cross ht hj hA hB)
  have xB : x < price t j := by
    by_contra! bad
    rcases bad.lt_or_eq with l|l
    · linarith [cost_lt hR hs bp l]
    · rw [l] at ba
      linarith
  have cg : curve t R < price t j := hB ▸ curve_lt ht (by linarith [hA.1]) hRA
  have mB := max_lt cg xB
  have mp : 0 < max (curve t R) x := hx.1.trans_le (le_max_right _ _)
  have md : max (curve t R) x < t-R^2 := by
    apply max_lt _ hx.2
    exact (div_lt_iff₀ (show 0 < 1+R by linarith)).2 (by nlinarith)
  have mk : ∀ c : ℝ, max (curve t R) x ≤ c → c < t-R^2 →
      (curve t R < c ∨ (curve t R = c ∧ q = true)) → c ∈ vals t j R q := by
    intro c cm cd cc
    apply build_big ht hR (mp.trans_le cm) cd _ cc
    rcases ((le_max_right _ _).trans cm).lt_or_eq with l|l
    · exact (cost_lt hR hs hx.1 l).le.trans he.le
    · exact l ▸ he.le
  apply finish
  · exact fun b hb => middle_lower ht hj hR hs hx he mB hb
  · intro good
    refine mk _ le_rfl md ?_
    rcases good with h|h
    · exact (le_max_left _ _).lt_or_eq.imp_right (fun l => ⟨l,h⟩)
    · exact .inl (h.trans_le (le_max_right _ _))
  · intro y hy
    obtain ⟨c,l,u⟩ := exists_between (lt_min hy md)
    exact ⟨c,mk c l.le (lt_min_iff.mp u).2 (.inl ((le_max_left _ _).trans_lt l)),
      (lt_min_iff.mp u).1⟩

theorem impossible {t j R : ℝ} {q : Bool}
    (ht : t ∈ Set.Icc (2.85:ℝ) 2.9) (hj : j ∈ Set.Icc (11.25:ℝ) 12)
    (bad : R < rad t j ∨ (R=rad t j ∧ q=false)) : vals t j R q = ∅ := by
  apply Set.eq_empty_of_forall_notMem
  intro b hb
  obtain ⟨s,a,k,u,v,d,e,h,D⟩ := unpack ht hb
  have hs := D.sr
  have hR : R ≤ rad t j := bad.elim LT.lt.le (fun x => x.1.le)
  have hs1 := hs.trans (hR.trans (param ht hj).2.1.le)
  rcases (small ht hj D hs1).1 with l|⟨l,hq⟩
  · linarith
  rcases bad with l|⟨_,hf⟩
  · linarith
  simp [hq] at hf

theorem last {t j R : ℝ} {q : Bool}
    (ht : t ∈ Set.Icc (2.85:ℝ) 2.9) (hj : j ∈ Set.Icc (11.25:ℝ) 12)
    (hr : Real.sqrt t ≤ R) : result (vals t j R q) 0 True := by
  have h0 : (0:ℝ) ∈ vals t j R q := build_zero ht hj hr
  apply finish _ (fun _ => h0) (fun y hy => ⟨0,h0,hy⟩)
  rintro b ⟨u,v,d,e,h,z,hb,_⟩
  exact hb.lt_or_eq.imp_right (fun he => ⟨he,trivial⟩)


end Quartic

theorem Conjectures.TwinPrimes.ASharpRootRadiusForNonnegativeQuartics : (by
  classical
  exact
    ∀ t j : ℝ, t ∈ Set.Icc (2.85:ℝ) 2.9 → j ∈ Set.Icc (11.25:ℝ) 12 →
    let r := (t-1)/(j+1)
    let B := (t-1)^2/(t+j)
    let H := fun x : ℝ => x*(t-x^2)/(1+x)
    let values := fun (R : ℝ) (realOK : Bool) => {b : ℝ |
     ∃ (u v d e h : ℝ) (z : ℂ), 0 ≤ b ∧ 0 ≤ u ∧ 0 ≤ v ∧ 0 ≤ d ∧ 0 ≤ e ∧ 0 ≤ h ∧
     t ≤ b+u+v ∧ v+e+h ≤ 1 ∧ u+v+d+2*e+h ≤ j ∧ ‖z‖ ≤ R ∧
     (b:ℂ)+2*u*z+(d+2*v:ℝ)*z^2+2*e*z^3+h*z^4=0 ∧
     (z.im ≠ 0 ∨ (realOK=true ∧ (2*u:ℂ)+2*(d+2*v:ℝ)*z+6*e*z^2+4*h*z^3=0))}
    let answer := fun (Z : Set ℝ) (b : ℝ) (achieved : Prop) =>
     Z.Nonempty ∧ IsGLB Z b ∧ (b ∈ Z ↔ achieved)
    ∃! a : ℝ, a ∈ Set.Ioo (1.5:ℝ) 1.6 ∧ H a=B ∧
    ∀ R : ℝ, 0 ≤ R → ∀ q : Bool,
    let Z := values R q
    (if R < r ∨ (R=r ∧ q=false) then Z=∅
     else if R ≤ a then answer Z B (q=true)
     else if R < Real.sqrt t then
      ∃! x : ℝ, x ∈ Set.Ioo 0 (t-R^2) ∧ t-x+x/R^2+2+4*R^2*(t-x-R^2)/x=j ∧
       answer Z (max (H R) x) (q=true ∨ H R < x)
     else answer Z 0 True)) := by
  classical
  intro t j ht hj
  dsimp only
  obtain ⟨A,⟨hA,hB⟩,uniq⟩ := Quartic.crossing ht hj
  refine ⟨A,⟨hA,hB,?_⟩,fun y hy => uniq y ⟨hy.1,hy.2.1⟩⟩
  intro R hR q
  split
  · next h => exact Quartic.impossible ht hj h
  · next ok =>
      split
      · next h => exact Quartic.before ht hj hA hB ok h
      · next h =>
          split
          · next l =>
              have sr : R^2 < t := (Real.lt_sqrt hR).mp l
              exact Quartic.middle ht hj hA hB (lt_of_not_ge h) sr
          · next l => exact Quartic.last ht hj (le_of_not_gt l)
