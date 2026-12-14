import Mathlib
import Conjectures.Tfc.RadiusRationalBoxCheckerSound
import Conjectures.Tfc.RadiusShellKernelBounds
import Conjectures.Tfc.RadiusIntervalLogTailUpperBound

open MeasureTheory Set CertBox
namespace MidTrace
noncomputable section

-- Work on chords in a = 1/(x^2 + x*y + y^2).
-- The three squared terms are bounded from above by their chord.
def mix (u v a b : ℝ) : ℝ := u*a+v*b
structure Weights (u v : ℝ) : Prop where
  left : 0 ≤ u
  right : 0 ≤ v
  tot : u+v = 1

variable {u v : ℝ}
lemma Weights.mono (h : Weights u v) {a b c d : ℝ} (ha : a ≤ c) (hb : b ≤ d) :
    mix u v a b ≤ mix u v c d := by
  exact add_le_add (mul_le_mul_of_nonneg_left ha h.left) (mul_le_mul_of_nonneg_left hb h.right)

lemma Weights.sq (h : Weights u v) (a b : ℝ) :
    (mix u v a b)^2 ≤ mix u v (a^2) (b^2) := by
  have hu : u = 1-v := by linarith [h.tot]
  have hp := mul_nonneg (mul_nonneg h.left h.right) (sq_nonneg (a-b))
  unfold mix
  rw [hu] at hp ⊢
  linarith only [hp]

lemma Weights.root (h : Weights u v) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    mix u v (Real.sqrt a) (Real.sqrt b) ≤ Real.sqrt (mix u v a b) := by
  have ht := h.sq (Real.sqrt a) (Real.sqrt b)
  rw [Real.sq_sqrt ha, Real.sq_sqrt hb] at ht
  exact (Real.le_sqrt_of_sq_le ht)

lemma Weights.prod (h : Weights u v) {a b c d : ℝ} (h₁ : b ≤ a) (h₂ : c ≤ d) :
    mix u v (a*c) (b*d) ≤ mix u v a b * mix u v c d := by
  have hu : u = 1-v := by linarith [h.tot]
  have hp := mul_nonneg (mul_nonneg h.left h.right) (mul_nonneg (sub_nonneg.mpr h₁) (sub_nonneg.mpr h₂))
  unfold mix
  rw [hu] at hp ⊢
  linarith only [hp]

lemma Weights.inv (h : Weights u v) {d e q : ℝ} (hd : 0 < d) (he : d ≤ e)
    (hq : 0 < q) (hm : 1/q = mix u v (1/d) (1/e)) :
    q ≤ mix u v d e := by
  have hi := h.prod (one_div_le_one_div_of_le hd he) he
  have he' := hd.trans_le he
  rw [one_div_mul_cancel hd.ne', one_div_mul_cancel he'.ne', ← hm] at hi
  rw [one_div, inv_mul_eq_div, le_div_iff₀ hq, show mix u v 1 1 = 1 by
    simpa [mix] using h.tot, one_mul] at hi
  exact hi

lemma weights {d e q : ℝ} (hd : 0 < d) (hl : d ≤ q) (hh : q ≤ e) :
    ∃ u v, Weights u v ∧ 1/q = mix u v (1/d) (1/e) := by
  have ha := one_div_le_one_div_of_le hd hl
  have hb := one_div_le_one_div_of_le (hd.trans_le hl) hh
  rcases (hb.trans ha).eq_or_lt with h|h
  · exact ⟨1, 0, ⟨zero_le_one, le_rfl, by norm_num⟩, by simp only [mix,one_mul,zero_mul,add_zero]; linarith⟩
  refine ⟨(1/q-1/e)/(1/d-1/e), (1/d-1/q)/(1/d-1/e), ⟨?_,?_,?_⟩,?_⟩
  · exact div_nonneg (sub_nonneg.mpr hb) (sub_nonneg.mpr h.le)
  · exact div_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr h.le)
  · rw [← add_div, div_eq_iff (sub_pos.mpr h).ne']
    ring
  · unfold mix
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, eq_div_iff (sub_pos.mpr h).ne']
    ring

def mLow (s a : ℝ) := Real.sqrt ((1+s)*a) * (1-(a/s)^2)

lemma mLow_concave (h : Weights u v) {s a b : ℝ} (hs : 0 < s)
    (hb : 0 ≤ b) (hab : b ≤ a) (has : a ≤ s) :
    mix u v (mLow s a) (mLow s b) ≤ mLow s (mix u v a b) := by
  have ha := hb.trans hab
  have h₁ := h.root (mul_nonneg (by linarith : 0 ≤ 1+s) ha) (mul_nonneg (by linarith : 0 ≤ 1+s) hb)
  rw [show mix u v ((1+s)*a) ((1+s)*b) = (1+s)*mix u v a b by unfold mix; ring] at h₁
  have hc : mix u v (1-(a/s)^2) (1-(b/s)^2) ≤ 1-(mix u v a b/s)^2 := by
    rw [show mix u v a b/s = mix u v (a/s) (b/s) by unfold mix; ring]
    have hsq := h.sq (a/s) (b/s)
    unfold mix at hsq ⊢
    linarith only [hsq, h.tot]
  have h₂ : 1-(a/s)^2 ≤ 1-(b/s)^2 := by gcongr
  have h₃ : 0 ≤ 1-(a/s)^2 := sub_nonneg.mpr (pow_le_one₀ (by positivity) ((div_le_one hs).mpr has))
  have h₄ : 0 ≤ mix u v (1-(a/s)^2) (1-(b/s)^2) := by
    exact add_nonneg (mul_nonneg h.left h₃) (mul_nonneg h.right (h₃.trans h₂))
  unfold mLow
  refine le_trans (h.prod ?_ h₂) (mul_le_mul h₁ hc h₄ (Real.sqrt_nonneg _))
  gcongr

def sumD (x y : ℝ) := x^2+x*y+y^2

lemma mLow_le {s x y : ℝ} (hx : 0 < x) (hy : 0 < y) (hs : 0 < s)
    (has : aR x y ≤ s) (hp : s*sumD x y ≤ x*y) :
    mLow s (aR x y) ≤ mR x y := by
  have hq : 0 < sumD x y := by unfold sumD; positivity
  have ha : 0 < aR x y := one_div_pos.mpr hq
  have hm : Real.sqrt ((1+s)*aR x y) ≤ (x+y)*aR x y := by
    apply (Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩)
    have h₁ : 1+s ≤ (x+y)^2*aR x y := by
      change 1+s ≤ (x+y)^2*(1/sumD x y)
      rw [← mul_div_assoc, mul_one, le_div_iff₀ hq]
      unfold sumD at hp ⊢
      linarith only [hp]
    convert mul_le_mul_of_nonneg_right h₁ ha.le using 1
    ring
  have hq' : 1/(x*y) ≤ aR x y/s := by
    change 1/(x*y) ≤ (1/sumD x y)/s
    rw [div_div]
    exact one_div_le_one_div_of_le (by positivity) (by linarith)
  have hv : 1/(x*y)^2 ≤ (aR x y/s)^2 := by
    rw [one_div, ← inv_pow, ← one_div]
    gcongr
  have hh := sub_nonneg.mpr (pow_le_one₀ (by positivity : 0 ≤ aR x y/s) ((div_le_one hs).mpr has) (n:=2))
  unfold mLow mR
  rw [mul_right_comm (x+y)]
  exact mul_le_mul hm (sub_le_sub_left hv _) hh (by positivity)

def jl (bh c a : ℝ) := (5/9)*(2*c-c^2*a)-bh*a
def ju (bl s q : ℝ) := (1-s-s^2)*q - bl*(1/q)

lemma j_range {x y s β bl bh d e : ℝ} (h : Weights u v)
    (hx : 0 < x) (hy : 0 < y) (hd : 0 < d) (hde : d ≤ e) (hs : 0 < s)
    (hp : s*sumD x y ≤ x*y) (hm : aR x y = mix u v (1/d) (1/e))
    (hl : bl ≤ β) (hh : β ≤ bh) (c : ℝ) :
    mix u v (jl bh c (1/d)) (jl bh c (1/e)) ≤ BR x y - β*aR x y ∧
    BR x y - β*aR x y ≤ mix u v (ju bl s d) (ju bl s e) := by
  let q := sumD x y
  have hq : 0 < q := by unfold q sumD; positivity
  have ha : 0 < aR x y := one_div_pos.mpr hq
  have h₀ : q^2 - (x*y)*q - (x*y)^2 = x^4+x^3*y+x^2*y^2+x*y^3+y^4 := by
    unfold q sumD
    ring
  have hb : BR x y = (q^2-x*y*q-(x*y)^2)/q := by
    rw [h₀, BR, aR, ← mul_div_assoc, mul_one]
    rfl
  have hxy : x*y ≤ q/3 := by unfold q sumD; nlinarith only [sq_nonneg (x-y)]
  have hsq : s ≤ 1/3 := le_of_mul_le_mul_right (by linarith only [show s*q ≤ x*y from hp, hxy]) hq
  have hL : (5/9)*q ≤ BR x y := by
    rw [hb, le_div_iff₀ hq]
    linarith only [mul_le_mul_of_nonneg_right hxy hq.le, pow_le_pow_left₀ (by positivity) hxy 2]
  have hU : BR x y ≤ (1-s-s^2)*q := by
    rw [hb, div_le_iff₀ hq]
    change s*q ≤ x*y at hp
    linarith only [mul_le_mul_of_nonneg_right hp hq.le, pow_le_pow_left₀ (by positivity) hp 2]
  constructor
  · have htan : 2*c-c^2*aR x y ≤ q := by
      change 2*c-c^2*(1/q) ≤ q
      rw [← mul_div_assoc, mul_one, sub_le_comm, le_div_iff₀ hq]
      linarith only [sq_nonneg (q-c)]
    refine le_trans ?_ (sub_le_sub ((mul_le_mul_of_nonneg_left htan (by norm_num : (0:ℝ) ≤ 5/9)).trans hL)
      (mul_le_mul_of_nonneg_right hh ha.le))
    rw [hm]
    unfold jl mix
    have ht := congrArg (fun a : ℝ => (5/9)*(2*c)*a) h.tot
    linarith only [ht]
  · have hpos : 0 ≤ 1-s-s^2 := by nlinarith
    have hr := hU.trans (mul_le_mul_of_nonneg_left (h.inv hd hde hq hm) hpos)
    refine le_trans (sub_le_sub hr (mul_le_mul_of_nonneg_right hl ha.le)) ?_
    rw [hm]
    unfold ju mix
    exact le_of_eq (by ring)

lemma prod_floor {x y l k d e s : ℝ} (hl : 0 < l)
    (hx : l ≤ x) (hy : l ≤ y) (hx' : x ≤ k) (hy' : y ≤ k)
    (hd : 0 < d) (hdq : d ≤ sumD x y) (hqe : sumD x y ≤ e)
    (hs : s*(k+2*l)*e ≤ l*e + l^2*(k-l) ∨
       s*(l+2*k)*d + k^2*(k-l) ≤ k*d) : s*sumD x y ≤ x*y := by
  have hk := hl.trans_le (hx.trans hx')
  have he := (hd.trans_le hdq).trans_le hqe
  have h₁ := mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr hx')
  have h₂ := mul_nonneg (sub_nonneg.mpr hy) (sub_nonneg.mpr hy')
  have hw := sub_nonneg.mpr (hx.trans hx')
  rcases hs with h|h
  · have hh : (s*(k+2*l)-l)*sumD x y ≤ l^2*(k-l) := by
      rcases le_total (s*(k+2*l)-l) 0 with h₀|h₀
      · exact (mul_nonpos_of_nonpos_of_nonneg h₀ (hd.trans_le hdq).le).trans (by positivity)
      · exact (mul_le_mul_of_nonneg_left hqe h₀).trans (by linarith only [h])
    apply le_of_mul_le_mul_left _ (show 0 < k+2*l by positivity)
    unfold sumD at hh ⊢
    linarith only [hh,mul_nonneg hl.le h₁,mul_nonneg hl.le h₂,
      mul_nonneg (add_nonneg hk.le hl.le) (mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr hy))]
  · have hh : k^2*(k-l) ≤ (k-s*(l+2*k))*d := by linarith only [h]
    have hp : 0 ≤ k-s*(l+2*k) :=
      nonneg_of_mul_nonneg_left ((by positivity : 0 ≤ k^2*(k-l)).trans hh) hd
    have hh' := hh.trans (mul_le_mul_of_nonneg_left hdq hp)
    apply le_of_mul_le_mul_left _ (show 0 < l+2*k by positivity)
    unfold sumD at hh' ⊢
    linarith only [hh',mul_nonneg hk.le h₁,mul_nonneg hk.le h₂,
      mul_nonneg (add_nonneg hk.le hl.le) (mul_nonneg (sub_nonneg.mpr hx') (sub_nonneg.mpr hy'))]

structure Coef where
  lo : ℝ
  hi : ℝ
  a : ℝ
  b : ℝ
  w : ℝ
  h : ℝ
  A : ℝ
  J : ℝ
  det : ℝ

structure Strip where
  p : ℝ
  P : ℝ
  q : ℝ
  Q : ℝ
  r : ℝ
  R : ℝ

def key (C : Coef) (t κ : ℝ) := 329/1000*C.a*qValR p₁r t + 26/1000*C.b*qValR p₂r t - κ

structure Fits (C : Coef) (z : M) : Prop where
  a : 0 ≤ C.a
  b : 0 ≤ C.b
  w : 0 ≤ C.w
  h : 0 ≤ C.h
  J : 0 ≤ C.J
  det : 1/100 ≤ C.det
  f1 : (z.1.2.1 : ℝ) = -C.a
  f2 : (z.1.2.2 : ℝ) = -C.b
  r1 : (z.2.2.1 : ℝ) = -C.w
  r2 : (z.2.2.2 : ℝ) = C.h
  ca : C.A = (z.1.1 : ℝ)-329/1000*C.a^2-26/1000*C.b^2
  cj : -C.J = (z.2.1 : ℝ)-329/1000*C.a*C.w+26/1000*C.b*C.h
  cd : C.det = Δ z (329/1000) (26/1000)

structure InStrip (C : Coef) (g : Strip) (t κ : ℝ) : Prop where
  p : g.p ≤ qValR p₁r t
  P : qValR p₁r t ≤ g.P
  q : g.q ≤ qValR p₂r t
  Q : qValR p₂r t ≤ g.Q
  r : g.r ≤ key C t κ
  R : key C t κ ≤ g.R

def energy (D x y z : ℝ) := 329/1000*x^2+26/1000*y^2+z^2/D

structure EndBound (C : Coef) (g : Strip) (s c d U x y z : ℝ) : Prop where
  p : -x ≤ g.p - C.a*(1/d) - C.w*ju C.lo s d
  P : g.P - C.a*(1/d) - C.w*jl C.hi c (1/d) ≤ x
  q : -y ≤ g.q - C.b*(1/d) + C.h*jl C.hi c (1/d)
  Q : g.Q - C.b*(1/d) + C.h*ju C.lo s d ≤ y
  r : -z ≤ g.r + C.A*(1/d) - C.J*ju C.lo s d
  R : g.R + C.A*(1/d) - C.J*jl C.hi c (1/d) ≤ z
  budget : energy C.det x y z ≤ U * (mLow s (1/d)/(22/25) - 172/1000)

def GoodEnd (C : Coef) (g : Strip) (s c d U : ℝ) :=
  ∃ x y z, EndBound C g s c d U x y z

lemma Weights.affine (h : Weights u v) (p b a c d i j : ℝ) :
    mix u v (p+b*c+a*i) (p+b*d+a*j) = p+b*mix u v c d+a*mix u v i j := by
  unfold mix
  have hv := congrArg (p * ·) h.tot
  linarith only [hv]

lemma Weights.control (h : Weights u v) {p q r b a A c d i j k l t x y : ℝ}
    (hp : p ≤ r) (hq : r ≤ q)
    (hl : mix u v (a*i) (a*j) ≤ a*t) (hh : a*t ≤ mix u v (a*k) (a*l))
    (ha : A = mix u v c d)
    (hxl : -x ≤ p+b*c+a*i) (hx : q+b*c+a*k ≤ x)
    (hyl : -y ≤ p+b*d+a*j) (hy : q+b*d+a*l ≤ y) :
    (r+b*A+a*t)^2 ≤ mix u v (x^2) (y^2) := by
  have h₁ := h.mono hxl hyl
  have h₂ := h.mono hx hy
  rw [h.affine] at h₁ h₂
  have h₃ : |r+b*A+a*t| ≤ mix u v x y := by
    rw [ha, abs_le]
    unfold mix at *
    constructor <;> linarith only [h₁,h₂,hp,hq,hl,hh]
  exact (sq_le_sq.mpr (h₃.trans (le_abs_self _))).trans (h.sq _ _)

lemma Weights.pospart (_h : Weights u v) {a i j t : ℝ} (ha : 0 ≤ a)
    (ht : mix u v i j ≤ t) : mix u v (a*i) (a*j) ≤ a*t := by
  convert mul_le_mul_of_nonneg_left ht ha using 1
  unfold mix
  ring
lemma Weights.pospart' (_h : Weights u v) {a i j t : ℝ} (ha : 0 ≤ a)
    (ht : t ≤ mix u v i j) : a*t ≤ mix u v (a*i) (a*j) := by
  convert mul_le_mul_of_nonneg_left ht ha using 1
  unfold mix
  ring
lemma Weights.negpart (_h : Weights u v) {a i j t : ℝ} (ha : 0 ≤ a)
    (ht : t ≤ mix u v i j) : mix u v (-a*i) (-a*j) ≤ -a*t := by
  convert mul_le_mul_of_nonpos_left ht (neg_nonpos.mpr ha) using 1
  unfold mix
  ring
lemma Weights.negpart' (_h : Weights u v) {a i j t : ℝ} (ha : 0 ≤ a)
    (ht : mix u v i j ≤ t) : -a*t ≤ mix u v (-a*i) (-a*j) := by
  convert mul_le_mul_of_nonpos_left ht (neg_nonpos.mpr ha) using 1
  unfold mix
  ring

def num (C : Coef) (t κ a j : ℝ) := energy C.det
  (qValR p₁r t + -C.a*a + -C.w*j)
  (qValR p₂r t + -C.b*a + C.h*j)
  (key C t κ + C.A*a + -C.J*j)

lemma as_trace {C : Coef} {z : M} (hf : Fits C z) (t κ x y R β : ℝ) :
    CertBox.trace z R β (172/1000) (329/1000) (26/1000) t x y κ =
      num C t κ (aR x y) (BR x y - β*aR x y) / (mR x y/R - 172/1000) := by
  have hj : C.J = -((z.2.1 : ℝ)-329/1000*C.a*C.w+26/1000*C.b*C.h) := by linarith [hf.cj]
  simp only [CertBox.trace, num, energy, key, hf.f1, hf.f2, hf.r1, hf.r2, hf.cd, hf.ca, hj]
  congr 5
  ring

set_option maxHeartbeats 1200000 in
lemma mix_num {C : Coef} {z : M} {g : Strip} {s c d e U t κ a j : ℝ} (hf : Fits C z)
    (hg : InStrip C g t κ) (hw : Weights u v)
    (hm : a = mix u v (1/d) (1/e))
    (hl : mix u v (jl C.hi c (1/d)) (jl C.hi c (1/e)) ≤ j)
    (hh : j ≤ mix u v (ju C.lo s d) (ju C.lo s e))
    (he₁ : GoodEnd C g s c d U) (he₂ : GoodEnd C g s c e U) :
    num C t κ a j ≤ U * (mix u v (mLow s (1/d)) (mLow s (1/e))/(22/25) - 172/1000) := by
  obtain ⟨x,y,w,h₁⟩ := he₁
  obtain ⟨x',y',w',h₂⟩ := he₂
  have e₁ := hw.control (b:=-C.a) (x:=x) (y:=x') hg.p hg.P
    (hw.negpart hf.w hh) (hw.negpart' hf.w hl) hm
    (by simpa only [sub_eq_add_neg,neg_mul] using h₁.p)
    (by simpa only [sub_eq_add_neg,neg_mul] using h₁.P)
    (by simpa only [sub_eq_add_neg,neg_mul] using h₂.p)
    (by simpa only [sub_eq_add_neg,neg_mul] using h₂.P)
  have e₂ := hw.control (b:=-C.b) (x:=y) (y:=y') hg.q hg.Q
    (hw.pospart hf.h hl) (hw.pospart' hf.h hh) hm
    (by simpa only [sub_eq_add_neg,neg_mul] using h₁.q)
    (by simpa only [sub_eq_add_neg,neg_mul] using h₁.Q)
    (by simpa only [sub_eq_add_neg,neg_mul] using h₂.q)
    (by simpa only [sub_eq_add_neg,neg_mul] using h₂.Q)
  have e₃ := hw.control (b:=C.A) (x:=w) (y:=w') hg.r hg.R
    (hw.negpart hf.J hh) (hw.negpart' hf.J hl) hm
    (by simpa only [sub_eq_add_neg,neg_mul] using h₁.r)
    (by simpa only [sub_eq_add_neg,neg_mul] using h₁.R)
    (by simpa only [sub_eq_add_neg,neg_mul] using h₂.r)
    (by simpa only [sub_eq_add_neg,neg_mul] using h₂.R)
  have hD : 0 ≤ C.det := by linarith [hf.det]
  calc
    num C t κ a j ≤ mix u v (energy C.det x y w) (energy C.det x' y' w') := by
      unfold num energy
      refine le_trans (add_le_add (add_le_add
        (mul_le_mul_of_nonneg_left e₁ (by norm_num : (0:ℝ) ≤ 329/1000))
        (mul_le_mul_of_nonneg_left e₂ (by norm_num : (0:ℝ) ≤ 26/1000)))
        (div_le_div_of_nonneg_right e₃ hD)) ?_
      unfold mix
      exact le_of_eq (by ring)
    _ ≤ _ := by
      refine (hw.mono h₁.budget h₂.budget).trans ?_
      unfold mix
      have huu : u = 1-v := by linarith [hw.tot]
      rw [huu]
      exact le_of_eq (by ring)

lemma trace_cell {C : Coef} {z : M} {g : Strip} {s c d e U t κ x y R β : ℝ}
    (hf : Fits C z) (hg : InStrip C g t κ) (hx : 0 < x) (hy : 0 < y)
    (hl : C.lo ≤ β) (hh : β ≤ C.hi) (hR : 0 < R) (hr : R ≤ 22/25)
    (hm : 0 < mR x y/R - 172/1000) (hU : 0 ≤ U)
    (hd : 0 < d) (hdq : d ≤ sumD x y) (hqe : sumD x y ≤ e)
    (hs : 1/d ≤ s) (hp : s*sumD x y ≤ x*y)
    (h₁ : GoodEnd C g s c d U) (h₂ : GoodEnd C g s c e U) :
    CertBox.trace z R β (172/1000) (329/1000) (26/1000) t x y κ ≤ U := by
  have he := hdq.trans hqe
  obtain ⟨u,v,hw,ha⟩ := weights hd hdq hqe
  change aR x y = _ at ha
  have hs' := (one_div_pos.mpr hd).trans_le hs
  have hj := j_range hw hx hy hd he hs' hp ha hl hh c
  have hmn := mLow_concave hw hs' (one_div_pos.mpr (hd.trans_le he)).le
    (one_div_le_one_div_of_le hd he) hs
  rw [← ha] at hmn
  have hme := hmn.trans (mLow_le hx hy hs' ((one_div_le_one_div_of_le hd hdq).trans hs) hp)
  have hmp : 0 ≤ mR x y := by
    have hp' := (lt_div_iff₀ hR).mp (show 172/1000 < mR x y/R by linarith)
    exact le_trans (by positivity) hp'.le
  rw [as_trace hf, div_le_iff₀ hm]
  refine (mix_num hf hg hw ha hj.1 hj.2 h₁ h₂).trans ?_
  exact mul_le_mul_of_nonneg_left (sub_le_sub_right
    ((div_le_div_of_nonneg_right hme (by norm_num : (0:ℝ) ≤ 22/25)).trans
      (div_le_div_of_nonneg_left hmp hR hr)) _) hU

-- All coordinates are scaled by base. The entries A, J and det use base^3.
-- Each pair of natural numbers below encodes a signed difference.
def base : ℕ := 10000000
def rn (n : ℕ) : ℝ := (n:ℝ)/base
lemma base_pos : 0 < (base:ℝ) := by norm_num [base]
lemma rn_nonneg (n : ℕ) : 0 ≤ rn n := div_nonneg (Nat.cast_nonneg _) base_pos.le
lemma rn_pos {n : ℕ} (h : 0 < n) : 0 < rn n := div_pos (by exact_mod_cast h) base_pos

structure Data where
  lo : ℕ
  hi : ℕ
  a : ℕ
  b : ℕ
  w : ℕ
  h : ℕ
  A : ℕ
  J : ℕ
  det : ℕ
  y : ℕ
  kl : ℕ
  kh : ℕ

def Data.geom (z : Data) : Coef :=
  ⟨rn z.lo,rn z.hi,rn z.a,rn z.b,rn z.w,rn z.h,
    z.A/(base:ℝ)^3,z.J/(base:ℝ)^3,z.det/(base:ℝ)^3⟩

structure Band where
  p : ℕ
  P : ℕ
  q : ℕ
  Q : ℕ
  r : ℕ
  l : ℕ
  R : ℕ
  L : ℕ

def Band.geom (g : Band) : Strip :=
  ⟨rn g.p-10,rn g.P-10,rn g.q-10,rn g.Q-10,
   ((g.r:ℝ)-g.l)/(base:ℝ)^3,((g.R:ℝ)-g.L)/(base:ℝ)^3⟩

def span (n d h k : ℕ) : ℕ := max (d-n) (h-k)

lemma span_bound (n d h k : ℕ) {b : ℝ} (hb : 0 < b) :
    -((span n d h k : ℝ)/b) ≤ ((n:ℝ)-d)/b ∧
    ((h:ℝ)-k)/b ≤ (span n d h k : ℝ)/b := by
  have h₁ : (d:ℝ) ≤ (span n d h k : ℝ)+n := by
    exact_mod_cast Nat.sub_le_iff_le_add.mp (le_max_left (d-n) (h-k))
  have h₂ : (h:ℝ) ≤ (span n d h k : ℝ)+k := by
    exact_mod_cast Nat.sub_le_iff_le_add.mp (le_max_right (d-n) (h-k))
  rw [← neg_div]
  exact ⟨div_le_div_of_nonneg_right (by linarith) hb.le,
    div_le_div_of_nonneg_right (by linarith) hb.le⟩

def width (q : ℕ) := 36*q*base^3
def unitQ := 36*base^4
def loP (d e q : ℕ) := 20*base^2*(d+e)*q
def loM (z : Data) (d e : ℕ) := 5*base^2*(d+e)^2 + 36*z.hi*base^3
def hiP (q : ℕ) := 36*base^2*q^2
def hiM (z : Data) (s q : ℕ) := 36*(base*s+s^2)*q^2 + 36*z.lo*base^3

def vx (z : Data) (g : Band) (d e s q : ℕ) :=
  span (g.p*width q + z.w*hiM z s q)
       (10*base*width q + z.a*unitQ + z.w*hiP q)
       (g.P*width q + z.w*loM z d e)
       (10*base*width q + z.a*unitQ + z.w*loP d e q)
def vy (z : Data) (g : Band) (d e s q : ℕ) :=
  span (g.q*width q + z.h*loP d e q)
       (10*base*width q + z.b*unitQ + z.h*loM z d e)
       (g.Q*width q + z.h*hiP q)
       (10*base*width q + z.b*unitQ + z.h*hiM z s q)
def vz (z : Data) (g : Band) (d e s q : ℕ) :=
  span (g.r*width q + z.A*unitQ + z.J*hiM z s q)
       (g.l*width q + z.J*hiP q)
       (g.R*width q + z.A*unitQ + z.J*loM z d e)
       (g.L*width q + z.J*loP d e q)

def sqN (x y z det : ℕ) := (329*x^2+26*y^2)*base*det + 1000*z^2
def sqD (q det : ℕ) := 1000*base^3*det*(width q)^2

def testSq (x y z det s q U : ℕ) : Bool :=
  let N := sqN x y z det
  let H := sqD q det
  decide (base^2 ≤ q*s ∧ q*((N*base*1000+172*U*H)*22*(q*s)^2)^2 ≤
    (base+s)*((25*1000*U*H)*((q*s)^2-base^4))^2)

def edge (z : Data) (g : Band) (d e s q U : ℕ) :=
  testSq (vx z g d e s q) (vy z g d e s q) (vz z g d e s q) z.det s q U

lemma width_pos {q : ℕ} (hq : 0 < q) : 0 < (width q:ℝ) := by
  unfold width
  have := base_pos
  push_cast
  positivity

lemma square_eq {q det : ℕ} (hq : 0 < q) (hd : 0 < det) (x y z : ℕ) :
    energy ((det:ℝ)/(base:ℝ)^3)
      (x/((base:ℝ)*width q)) (y/((base:ℝ)*width q)) (z/((base:ℝ)^3*width q)) =
    (sqN x y z det : ℝ)/(sqD q det : ℝ) := by
  have hb := base_pos
  have hw := width_pos hq
  unfold energy sqN sqD
  push_cast
  field_simp

lemma from_sq {q s U N H : ℕ} (hq : 0 < q) (hs : 0 < s) (hU : 0 < U) (hH : 0 < H)
    (hqs : base^2 ≤ q*s)
    (ht : q*((N*base*1000+172*U*H)*22*(q*s)^2)^2 ≤
        (base+s)*((25*1000*U*H)*((q*s)^2-base^4))^2) :
    (N:ℝ)/H ≤ rn U * (mLow (rn s) (1/rn q)/(22/25)-172/1000) := by
  have hsub : base^4 ≤ (q*s)^2 := by
    rw [show base^4 = (base^2)^2 by ring]
    exact Nat.pow_le_pow_left hqs _
  have ht' := Nat.cast_le (α:=ℝ) |>.mpr ht
  push_cast [Nat.cast_sub hsub] at ht'
  have hb := base_pos
  have hp := rn_pos hU
  have hq' := rn_pos hq
  have hs' := rn_pos hs
  have hs₀ : 1/rn q ≤ rn s := by
    have hi : (base:ℝ)^2 ≤ (q:ℝ)*s := by exact_mod_cast hqs
    unfold rn
    field_simp
    linarith only [hi]
  have ha := pow_le_one₀ (by positivity : 0 ≤ (1/rn q)/rn s) ((div_le_one hs').mpr hs₀) (n:=2)
  rw [mul_comm (rn U), ← div_le_iff₀ hp, le_sub_iff_add_le, le_div_iff₀ (by norm_num : (0:ℝ) < 22/25)]
  unfold mLow
  apply le_of_sq_le_sq _ (mul_nonneg (Real.sqrt_nonneg _) (sub_nonneg.mpr ha))
  rw [mul_pow (Real.sqrt _), Real.sq_sqrt (by positivity)]
  unfold rn
  field_simp
  linarith only [ht']

lemma edge_budget {z : Data} {g : Band} {d e s q U : ℕ}
    (ht : edge z g d e s q U = true) (hq : 0 < q) (hs : 0 < s) (hU : 0 < U) (hd : 0 < z.det) :
    energy z.geom.det
      (vx z g d e s q/((base:ℝ)*width q)) (vy z g d e s q/((base:ℝ)*width q))
      (vz z g d e s q/((base:ℝ)^3*width q)) ≤
      rn U * (mLow (rn s) (1/rn q)/(22/25)-172/1000) := by
  unfold edge testSq at ht
  dsimp only at ht
  rw [decide_eq_true_eq] at ht
  unfold Data.geom
  rw [square_eq hq hd]
  exact from_sq hq hs hU (by unfold sqD width base; positivity) ht.1 ht.2

lemma lower {n d h k : ℕ} {a b : ℝ} (hb : 0 < b) (h₁ : a = ((n:ℝ)-d)/b) :
    -((span n d h k : ℝ)/b) ≤ a := h₁ ▸ (span_bound n d h k hb).1

lemma upper {n d h k : ℕ} {a b : ℝ} (hb : 0 < b) (h₁ : a = ((h:ℝ)-k)/b) :
    a ≤ (span n d h k : ℝ)/b := h₁ ▸ (span_bound n d h k hb).2

set_option maxHeartbeats 2400000 in
lemma edge_valid {z : Data} {g : Band} {d e s q U : ℕ}
    (ht : edge z g d e s q U = true) (hq : 0 < q) (hs : 0 < s) (hU : 0 < U) (hd : 0 < z.det) :
    GoodEnd z.geom g.geom (rn s) ((rn d+rn e)/2) (rn q) (rn U) := by
  have hb := base_pos
  have hw := width_pos hq
  refine ⟨_,_,_,⟨?_,?_,?_,?_,?_,?_,edge_budget ht hq hs hU hd⟩⟩
  all_goals
    first | apply lower (by positivity) | apply upper (by positivity)
    simp only [Data.geom,Band.geom,ju,jl,rn,hiP,hiM,loP,loM,unitQ,width]
    push_cast
    field_simp
    ring

-- Try both product bounds on every subdivision. A leaf is usable
-- only if its two endpoint inequalities have been checked.
def floorX : ℕ := 14950000

def slope (k d e : ℕ) : ℕ :=
  max ((floorX*e*base+floorX^2*(k-floorX))/((k+2*floorX)*e))
      ((k*d*base-k^2*(k-floorX))/((floorX+2*k)*d))

def hit (z : Data) (g : Band) (k U d e : ℕ) : Bool :=
  let s := slope k d e
  decide (0 < d ∧ 0 < s ∧ base^2 ≤ d*s ∧
    (s*(k+2*floorX)*e ≤ floorX*e*base + floorX^2*(k-floorX) ∨
     s*(floorX+2*k)*d + k^2*(k-floorX) ≤ k*d*base)) &&
    edge z g d e s d U && edge z g d e s e U

def walk (z : Data) (g : Band) (k U : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, d, e => hit z g k U d e
  | n+1, d, e => hit z g k U d e ||
      (walk z g k U n d ((d+e)/2) && walk z g k U n ((d+e)/2) e)

lemma descend {z : Data} {g : Band} {k U n d e : ℕ} {x : ℝ} (hw : walk z g k U n d e = true)
    (hd : rn d ≤ x) (he : x ≤ rn e) :
    ∃ i j, rn i ≤ x ∧ x ≤ rn j ∧ hit z g k U i j = true := by
  induction n generalizing d e with
  | zero => exact ⟨d,e,hd,he,hw⟩
  | succ n ih =>
    rw [walk, Bool.or_eq_true, Bool.and_eq_true] at hw
    rcases hw with h|⟨h,h'⟩
    · exact ⟨d,e,hd,he,h⟩
    rcases le_total x (rn ((d+e)/2)) with hh|hh
    · exact ih h hd hh
    · exact ih h' hh he

lemma pass_floor {k d e s : ℕ} (hk : floorX ≤ k)
    (hp : s*(k+2*floorX)*e ≤ floorX*e*base + floorX^2*(k-floorX) ∨
      s*(floorX+2*k)*d + k^2*(k-floorX) ≤ k*d*base) :
    rn s*(rn k+2*rn floorX)*rn e ≤ rn floorX*rn e + (rn floorX)^2*(rn k-rn floorX) ∨
    rn s*(rn floorX+2*rn k)*rn d + (rn k)^2*(rn k-rn floorX) ≤ rn k*rn d := by
  have hb := base_pos
  unfold rn
  rcases hp with h|h
  · left
    have hi := Nat.cast_le (α:=ℝ) |>.mpr h
    push_cast [Nat.cast_sub hk] at hi
    field_simp
    linarith only [hi]
  · right
    have hi := Nat.cast_le (α:=ℝ) |>.mpr h
    push_cast [Nat.cast_sub hk] at hi
    field_simp
    linarith only [hi]

lemma walk_valid {z : Data} {g : Band} {k U n d e : ℕ} {t κ x y R β : ℝ} {Z : M}
    (hf : Fits z.geom Z) (hg : InStrip z.geom g.geom t κ)
    (hk : floorX ≤ k) (hx : rn floorX ≤ x) (hy : rn floorX ≤ y)
    (hx' : x ≤ rn k) (hy' : y ≤ rn k)
    (hl : z.geom.lo ≤ β) (hh : β ≤ z.geom.hi) (hR : 0 < R) (hr : R ≤ 22/25)
    (hm : 0 < mR x y/R - 172/1000) (hU : 0 < U) (hD : 0 < z.det)
    (hw : walk z g k U n d e = true) (hd : rn d ≤ sumD x y) (he : sumD x y ≤ rn e) :
    CertBox.trace Z R β (172/1000) (329/1000) (26/1000) t x y κ ≤ rn U := by
  obtain ⟨i,j,hi,hj,heq⟩ := descend hw hd he
  simp only [hit,Bool.and_eq_true,decide_eq_true_eq] at heq
  obtain ⟨⟨⟨hi',hs,hs',hp⟩,h₁⟩,h₂⟩ := heq
  have h₀ : 0 < rn floorX := rn_pos (by norm_num [floorX])
  have hji : 0 < j := by
    by_contra! h
    have eq : rn j = 0 := by simp [Nat.eq_zero_of_le_zero h,rn]
    exact (rn_pos hi').not_ge ((hi.trans hj).trans_eq eq)
  have hsq : 1/rn i ≤ rn (slope k i j) := by
    have hb := base_pos
    have hi'' : (base:ℝ)^2 ≤ (i:ℝ)*slope k i j := by exact_mod_cast hs'
    unfold rn
    field_simp
    linarith only [hi'']
  exact trace_cell hf hg (h₀.trans_le hx) (h₀.trans_le hy) hl hh hR hr hm (rn_nonneg _)
    (rn_pos hi') hi hj hsq (prod_floor h₀ hx hy hx' hy' (rn_pos hi') hi hj (pass_floor hk hp))
    (edge_valid h₁ hi' hs hU hD) (edge_valid h₂ hji hs hU hD)

-- Each guide encloses the two polynomials and the two scalar kernels.
-- The grid is uniform up to 147/148 and geometric on the remaining tail.
structure Guide where
  k : ℕ
  p : ℕ
  P : ℕ
  q : ℕ
  Q : ℕ
  gl : ℕ
  gu : ℕ
  jl : ℕ
  ju : ℕ

def band (z : Data) (g : Guide) : Band :=
  let c₁ := 3290000*z.a
  let c₂ := 260000*z.b
  let off := 10*base*(c₁+c₂)
  ⟨g.p,g.P,g.q,g.Q,c₁*g.p+c₂*g.q,off+z.kh*g.gu*base,c₁*g.P+c₂*g.Q,off+z.kl*g.gl*base⟩

def startD (z : Data) := (floorX^2+floorX*z.y+z.y^2)/base
def stopD (g : Guide) := (3*g.k^2+base-1)/base
def validBox (z : Data) (g : Guide) (U : ℕ) :=
  decide (0 < U ∧ z.y ≥ floorX ∧ g.k ≥ floorX ∧
    startD z * base ≤ floorX^2+floorX*z.y+z.y^2 ∧
    3*g.k^2 ≤ stopD g * base) &&
    walk z (band z g) g.k (U*1000) 12 (startD z) (stopD g)

def boxes (z : Data) : List Guide → List ℕ → Bool
  | [], [] => true
  | g::gs, U::us => validBox z g U && boxes z gs us
  | _,_ => false

def mark (i : ℕ) : ℚ :=
  if i < 148 then (i:ℚ)/148 else
  let j := i-147
  1 - 1/(148 * 2^(min 6 j+(j-6)*6) : ℚ)

def cost (i : ℕ) : List ℕ → ℚ
  | [] => 0
  | U::us => (U:ℚ)/10000*((mark (i+1))^3-(mark i)^3)/3 + cost (i+1) us

def nq (n : ℕ) : ℚ := (n:ℚ)/base
def red (a b : ℚ) (j : ℕ) := ((b+a)/(b-a))/2^j
def bot (a b : ℚ) (j : ℕ) (n : ℕ) : Bool :=
  let r := red a b j
  if a = 0 then decide (nq n * (3.141593*b^2) ≤ 1) else
    decide (1 ≤ r ∧ nq n*(2*3.141593*b*a) ≤ series r + j*series 2)
def top (a b : ℚ) (j : ℕ) (n : ℕ) : Bool :=
  let r := red a b j
  decide (1 ≤ r ∧ series r+error r+j*(series 2+error 2) ≤ nq n*(2*3.141592*b*a))

def validGuide (g : Guide) (i : ℕ) : Bool :=
  let a := mark i
  let b := mark (i+1)
  let p := poly p₁ (a,b)
  let q := poly p₂ (a,b)
  decide (0 ≤ a ∧ a < b ∧ b < 1 ∧
    (3.823 ≤ nq g.k ∨ 35*1.982 ≤ a^3*(nq g.k)^5+(1-a^3)*7.475) ∧
    nq g.p-10 ≤ p.1 ∧ p.2 ≤ nq g.P-10 ∧ nq g.q-10 ≤ q.1 ∧ q.2 ≤ nq g.Q-10) &&
    bot a (917/860) g.jl g.gl && top b 1 g.ju g.gu

def guides (i : ℕ) : List Guide → Bool
  | [] => decide (i=162)
  | g::gs => validGuide g i && guides (i+1) gs

lemma cast_nq (n : ℕ) : (nq n : ℝ) = rn n := by simp [nq,rn]

lemma red_bound {a b : ℚ} {j : ℕ} (hr : 1 ≤ red a b j) :
    ((series (red a b j)+j*series 2 : ℚ) : ℝ) ≤ Real.log (((b:ℝ)+a)/(b-a)) ∧
    Real.log (((b:ℝ)+a)/(b-a)) ≤
      ((series (red a b j)+error (red a b j)+j*(series 2+error 2) : ℚ) : ℝ) := by
  have h := log_bound _ j hr
  have he : 2^j*(red a b j:ℝ) = ((b:ℝ)+a)/(b-a) := by
    unfold red
    push_cast
    field_simp
  rw [he] at h
  exact h

lemma bot_ok {a b : ℚ} {j n : ℕ} (h : bot a b j n = true) (ha : 0 ≤ a) (hb : 0 < b) :
    rn n ≤ RadiusShell.g a b := by
  have hb' : 0 < (b:ℝ) := by exact_mod_cast hb
  have hp := Real.pi_pos
  by_cases he : a = 0
  · subst a
    simp only [bot, ite_true, decide_eq_true_eq] at h
    have hl := Rat.cast_le (K:=ℝ) |>.mpr h
    push_cast [cast_nq] at hl
    simp only [RadiusShell.g, Rat.cast_zero, ite_true, ← one_div]
    rw [le_div_iff₀ (by positivity)]
    refine le_trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right Real.pi_lt_d6.le (sq_nonneg _)) (rn_nonneg n)) ?_
    norm_num at hl ⊢
    exact hl
  have hp' : 0 < (a:ℝ) := by exact_mod_cast (lt_of_le_of_ne ha (Ne.symm he))
  simp only [bot, ite_eq_right he, decide_eq_true_eq] at h
  rw [RadiusShell.g, ite_eq_right hp'.ne', le_div_iff₀ (by positivity)]
  refine le_trans ?_ (red_bound h.1).1
  have hl := Rat.cast_le (K:=ℝ) |>.mpr h.2
  rw [Rat.cast_mul, cast_nq] at hl
  refine le_trans (mul_le_mul_of_nonneg_left
    (show 2*Real.pi*(b:ℝ)*a ≤ 2*3.141593*(b:ℝ)*a by gcongr; exact Real.pi_lt_d6.le)
    (rn_nonneg _)) ?_
  convert hl using 2
  norm_num

lemma top_ok {a b : ℚ} {j n : ℕ} (h : top a b j n = true) (ha : 0 < a) (hb : 0 < b) :
    RadiusShell.g a b ≤ rn n := by
  have ha' : 0 < (a:ℝ) := by exact_mod_cast ha
  have hb' : 0 < (b:ℝ) := by exact_mod_cast hb
  simp only [top, decide_eq_true_eq] at h
  rw [RadiusShell.g, ite_eq_right ha'.ne', div_le_iff₀ (by positivity)]
  refine le_trans (red_bound h.1).2 ?_
  have hh := Rat.cast_le (K:=ℝ) |>.mpr h.2
  rw [Rat.cast_mul, cast_nq] at hh
  refine hh.trans (mul_le_mul_of_nonneg_left ?_ (rn_nonneg _))
  calc
    _ = 2*3.141592*(b:ℝ)*a := by norm_num
    _ ≤ _ := by gcongr; exact Real.pi_gt_d6.le

def G := fun (t b : ℝ) => Real.log ((b+t)/(b-t))/(2*Real.pi*t*b)
def l : ℝ := (5 : ℝ)^(1/4 : ℝ)
def eligible := fun (R β μ : ℝ) =>
      0 < μ ∧ μ^4 ≤ 35 ∧ 4*Real.pi*R^3*μ ≤ 3*(132/25) ∧ 5 ≤ β ∧ β ≤ μ^4
def physical := fun (R β μ b : ℝ) (x y κ : ℝ → ℝ) =>
      1 ≤ b ∧ b*R ≤ 917/1000 ∧ b^3 ≤ 1+(μ-β^(1/4 : ℝ))/l ∧
      Measurable x ∧ Measurable y ∧ Measurable κ ∧
      ∀ t ∈ Set.Ioo (0 : ℝ) 1,
        l ≤ x t ∧ β^(1/4 : ℝ) ≤ y t ∧ x t ≤ (391/200 : ℝ)^2 ∧ y t ≤ (391/200 : ℝ)^2 ∧
        t^3*(x t)^5+(1-t^3)*l^5 ≤ 35*μ ∧
        t^3*(y t)^5+(1-t^3)*(β^(1/4 : ℝ))^5 ≤ 35*μ ∧
        (β+Real.sqrt 5*Real.sqrt 35)/(Real.sqrt 5+Real.sqrt 35)*G t b ≤ κ t ∧
        κ t ≤ Real.sqrt β*G t 1

lemma limits {R β μ : ℝ} (hr : 43/50 < R) (he : eligible R β μ) :
    μ ≤ 1.982 ∧ β ≤ 617/40 := by
  obtain ⟨hμ,_,hv,_,hβ⟩ := he
  have h : 4*(3.141592:ℝ)*(43/50)^3*μ ≤ 3*(132/25) := by
    refine le_trans ?_ hv
    gcongr
    exact Real.pi_gt_d6.le
  have hu : μ ≤ 1.98176 := by linarith only [h]
  exact ⟨by linarith, hβ.trans ((pow_le_pow_left₀ hμ.le hu 4).trans (by norm_num))⟩

lemma oneFourth {β : ℝ} (h : 0 ≤ β) : (β^(1/4:ℝ))^4 = β := by
  rw [← Real.rpow_mul_natCast h]
  norm_num

lemma floorVal : rn floorX = 1.495 := by norm_num [rn, floorX,base]
lemma floor_le : rn floorX ≤ l := by
  apply le_of_pow_le_pow_left₀ (by norm_num : (4:ℕ) ≠ 0) (by unfold l; positivity)
  rw [l,oneFourth (by norm_num),floorVal]
  norm_num

lemma rpow_le {β : ℝ} (h : 5 ≤ β) : l ≤ β^(1/4:ℝ) :=
  Real.rpow_le_rpow (by norm_num) h (by norm_num)

lemma denom {x y R : ℝ} (hx : l ≤ x) (hy : l ≤ y)
    (hx' : x ≤ (391/200)^2) (hy' : y ≤ (391/200)^2) (hR : 0 < R) (hr : R ≤ 22/25) :
    1/40 ≤ mR x y/R-172/1000 := by
  have hl : 0 < l := by unfold l; positivity
  have hx4 : 5 ≤ x^4 := by
    calc
      (5:ℝ) = l^4 := (oneFourth (by norm_num)).symm
      _ ≤ _ := by gcongr
  have hy4 : 5 ≤ y^4 := by
    calc
      (5:ℝ) = l^4 := (oneFourth (by norm_num)).symm
      _ ≤ _ := by gcongr
  have hm := m_anti (hl.trans_le hx) (hl.trans_le hy) hx' hy' hx4 hy4
  rw [le_sub_iff_add_le, le_div_iff₀ hR]
  refine le_trans ?_ hm
  exact (mul_le_mul_of_nonneg_left hr (by norm_num : (0:ℝ) ≤ 1/40+172/1000)).trans
    (by norm_num [mR,aR])

lemma cap {a t x y μ : ℝ} {k : ℕ} (hx : x ≤ (391/200)^2) (hμ : μ ≤ 1.982)
    (hy : l ≤ y) (ht : t ∈ Ioo (0:ℝ) 1) (ha : 0 ≤ a) (hat : a < t)
    (hc : 3.823 ≤ rn k ∨ 35*1.982 ≤ a^3*(rn k)^5+(1-a^3)*7.475)
    (hp : t^3*x^5+(1-t^3)*y^5 ≤ 35*μ) : x ≤ rn k := by
  rcases hc with h|h
  · linarith
  have hl : 0 < l := by unfold l; positivity
  have h₀ : 7.475 ≤ l^5 := by
    rw [pow_succ, l, oneFourth (by norm_num)]
    have hf := floor_le
    rw [floorVal,l] at hf
    linarith
  have hy' := h₀.trans (pow_le_pow_left₀ hl.le hy 5)
  have hk : 7.475 ≤ (rn k)^5 := by
    by_contra! hi
    linarith only [h,mul_le_mul_of_nonneg_left hi.le (pow_nonneg ha 3)]
  have ht' : t^3 ≤ 1 := pow_le_one₀ ht.1.le ht.2.le
  have hx' := mul_le_mul_of_nonneg_left hy' (sub_nonneg.mpr ht')
  have hkt := mul_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ ha hat.le 3)) (sub_nonneg.mpr hk)
  apply le_of_pow_le_pow_left₀ (by norm_num : (5:ℕ) ≠ 0) (rn_nonneg _)
  apply le_of_mul_le_mul_left _ (pow_pos ht.1 3)
  linarith only [hμ,hp,h,hx',hkt]

lemma G_eq {t : ℝ} (ht : 0 < t) (s : ℝ) : G t s = RadiusShell.g t s := by
  rw [G, RadiusShell.g, ite_eq_right ht.ne', mul_right_comm (2*Real.pi)]

lemma kappa_bounds {z : Data} {β : ℝ} (_hb : 5 ≤ β) (hl : z.geom.lo ≤ β)
    (hh : β ≤ z.geom.hi) (h₁ : rn z.kl * 8.1522 ≤ z.geom.lo+13.2287)
    (h₂ : z.geom.hi ≤ (rn z.kh)^2) :
    rn z.kl ≤ (β+Real.sqrt 5*Real.sqrt 35)/(Real.sqrt 5+Real.sqrt 35) ∧
      Real.sqrt β ≤ rn z.kh := by
  refine ⟨?_,Real.sqrt_le_iff.mpr ⟨rn_nonneg _,hh.trans h₂⟩⟩
  have h₃ : Real.sqrt 5 ≤ 2.2361 := Real.sqrt_le_iff.mpr (by norm_num)
  have h₄ : Real.sqrt 35 ≤ 5.9161 := Real.sqrt_le_iff.mpr (by norm_num)
  have h₅ : 13.2287 ≤ Real.sqrt 5*Real.sqrt 35 := by
    rw [← Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 5)]
    exact Real.le_sqrt_of_sq_le (by norm_num)
  rw [le_div_iff₀ (by positivity)]
  refine le_trans (mul_le_mul_of_nonneg_left (by linarith : Real.sqrt 5+Real.sqrt 35 ≤ 8.1522)
    (rn_nonneg _)) ?_
  linarith

lemma strip_ok {z : Data} {g : Guide} {t κ : ℝ}
    (p : rn g.p-10 ≤ qValR p₁r t) (P : qValR p₁r t ≤ rn g.P-10)
    (q : rn g.q-10 ≤ qValR p₂r t) (Q : qValR p₂r t ≤ rn g.Q-10)
    (l₀ : rn z.kl*rn g.gl ≤ κ) (h₀ : κ ≤ rn z.kh*rn g.gu) :
    InStrip z.geom (band z g).geom t κ := by
  have ha : 0 ≤ 329/1000*z.geom.a :=
    mul_nonneg (by norm_num) (rn_nonneg _)
  have hb : 0 ≤ 26/1000*z.geom.b :=
    mul_nonneg (by norm_num) (rn_nonneg _)
  refine ⟨p,P,q,Q,?_,?_⟩
  · refine le_trans ?_ (sub_le_sub (add_le_add (mul_le_mul_of_nonneg_left p ha)
      (mul_le_mul_of_nonneg_left q hb)) h₀)
    exact le_of_eq (by norm_num [Band.geom,band,Data.geom,rn,base]; ring)
  · refine le_trans (sub_le_sub (add_le_add (mul_le_mul_of_nonneg_left P ha)
      (mul_le_mul_of_nonneg_left Q hb)) l₀) ?_
    exact le_of_eq (by norm_num [Band.geom,band,Data.geom,rn,base]; ring)

structure Ready (z : Data) (Z : M) : Prop where
  fits : Fits z.geom Z
  det : 0 < z.det
  yl : (rn z.y)^4 ≤ z.geom.lo
  kl : rn z.kl * 8.1522 ≤ z.geom.lo+13.2287
  kh : z.geom.hi ≤ (rn z.kh)^2
  a : z.geom.a ≤ 10
  b : z.geom.b ≤ 20
  w : z.geom.w ≤ 1
  h : z.geom.h ≤ 1
  A : |z.geom.A| ≤ 10
  J : z.geom.J ≤ 1

lemma slab_k {z : Data} {a c : ℚ} {g : Guide} {Z : M} {t b β κ : ℝ}
    (hf : Ready z Z) (hb : 5 ≤ β) (hl : z.geom.lo ≤ β) (hh : β ≤ z.geom.hi)
    (hb₀ : 1 ≤ b) (hb₁ : b ≤ 917/860)
    (hk₁ : (β+Real.sqrt 5*Real.sqrt 35)/(Real.sqrt 5+Real.sqrt 35)*G t b ≤ κ)
    (hk₂ : κ ≤ Real.sqrt β*G t 1)
    (ha : 0 ≤ a) (hc : c < 1) (ht : t ∈ Ioo (a:ℝ) (c:ℝ))
    (h₁ : bot a (917/860) g.jl g.gl = true) (h₂ : top c 1 g.ju g.gu = true) :
    rn z.kl*rn g.gl ≤ κ ∧ κ ≤ rn z.kh*rn g.gu := by
  have ha' : (0:ℝ) ≤ a := by exact_mod_cast ha
  have hc' : (c:ℝ) < 1 := by exact_mod_cast hc
  have ht' : t ∈ Ico (0:ℝ) 1 := ⟨ha'.trans ht.1.le, ht.2.trans hc'⟩
  have ht₀ := ha'.trans_lt ht.1
  rw [G_eq ht₀] at hk₁ hk₂
  obtain ⟨hl',hh'⟩ := kappa_bounds hb hl hh hf.kl hf.kh
  have hlow := bot_ok h₁ ha (by norm_num)
  have hc₀ := ht₀.trans ht.2
  have hhigh := top_ok h₂ (by exact_mod_cast hc₀) (by norm_num)
  push_cast at hlow hhigh
  constructor
  · refine le_trans ?_ hk₁
    apply mul_le_mul hl' _ (rn_nonneg _) ((rn_nonneg _).trans hl')
    refine hlow.trans (le_trans ?_ (RadiusShell.g_anti _ ht' hb₀ (hb₀.trans hb₁) hb₁))
    exact RadiusShell.g_mono _ (hb₀.trans hb₁) ⟨ha',ht.1.trans ht'.2⟩ ht' ht.1.le
  · refine hk₂.trans (mul_le_mul hh' ?_ (RadiusShell.g_nonneg _ _ ht' le_rfl) (rn_nonneg _))
    exact (RadiusShell.g_mono 1 le_rfl ht' ⟨hc₀.le,hc'⟩ ht.2.le).trans hhigh

def val (Z : M) (R β : ℝ) (x y κ : ℝ → ℝ) (t : ℝ) :=
  t^2 * CertBox.trace Z R β (172/1000) (329/1000) (26/1000) t (x t) (y t) (κ t)

def atT (i : ℕ) := (mark i : ℝ)
def height (U : ℕ) : ℝ := (U:ℝ)/10000

structure Use (z : Data) (Z : M) (R β μ b : ℝ) (x y κ : ℝ → ℝ) : Prop where
  ready : Ready z Z
  elig : eligible R β μ
  low : 43/50 < R
  high : R ≤ 22/25
  lo : z.geom.lo ≤ β
  hi : β ≤ z.geom.hi
  ph : physical R β μ b x y κ

lemma grid {i : ℕ} {g : Guide} (hg : validGuide g i = true) :
    0 ≤ atT i ∧ atT i < atT (i+1) ∧ atT (i+1) < 1 := by
  simp only [validGuide,Bool.and_eq_true,decide_eq_true_eq] at hg
  obtain ⟨⟨⟨h₁,h₂,h₃,_⟩,_⟩,_⟩ := hg
  unfold atT
  exact ⟨by exact_mod_cast h₁,by exact_mod_cast h₂,by exact_mod_cast h₃⟩

lemma poly_bounds {i : ℕ} {g : Guide} {t : ℝ} (hg : validGuide g i = true)
    (ht : t ∈ Ioo (atT i) (atT (i+1))) :
    rn g.p-10 ≤ qValR p₁r t ∧ qValR p₁r t ≤ rn g.P-10 ∧
    rn g.q-10 ≤ qValR p₂r t ∧ qValR p₂r t ≤ rn g.Q-10 := by
  simp only [validGuide,Bool.and_eq_true,decide_eq_true_eq] at hg
  obtain ⟨⟨⟨h₁,_,_,_,hp,hP,hq,hQ⟩,_⟩,_⟩ := hg
  let b := (mark i,mark (i+1))
  have h₀ : InI b t := ⟨ht.1.le,ht.2.le⟩
  have h := poly_val p₁ b h₁ h₀
  have h' := poly_val p₂ b h₁ h₀
  rw [← p₁eq] at h
  rw [← p₂eq] at h'
  have p := Rat.cast_le (K:=ℝ) |>.mpr hp
  have P := Rat.cast_le (K:=ℝ) |>.mpr hP
  have q := Rat.cast_le (K:=ℝ) |>.mpr hq
  have Q := Rat.cast_le (K:=ℝ) |>.mpr hQ
  push_cast [cast_nq] at p P q Q
  exact ⟨p.trans h.1,h.2.trans P,q.trans h'.1,h'.2.trans Q⟩

lemma domD {z : Data} {g : Guide} {U : ℕ} {x y : ℝ}
    (hv : validBox z g U = true) (hx : rn floorX ≤ x) (hy : rn z.y ≤ y)
    (hx' : x ≤ rn g.k) (hy' : y ≤ rn g.k) :
    rn (startD z) ≤ sumD x y ∧ sumD x y ≤ rn (stopD g) := by
  simp only [validBox,Bool.and_eq_true,decide_eq_true_eq] at hv
  obtain ⟨⟨_,_,_,hd,he⟩,_⟩ := hv
  have hl := rn_nonneg floorX
  have hr := rn_nonneg z.y
  have hb := base_pos
  have h₁ : rn (startD z) ≤ (rn floorX)^2+rn floorX*rn z.y+(rn z.y)^2 := by
    have h := Nat.cast_le (α:=ℝ) |>.mpr hd
    push_cast at h
    unfold rn
    field_simp
    linarith only [h]
  have h₂ : (rn g.k)^2+rn g.k*rn g.k+(rn g.k)^2 ≤ rn (stopD g) := by
    have h := Nat.cast_le (α:=ℝ) |>.mpr he
    push_cast at h
    unfold rn
    field_simp
    linarith only [h]
  have hx₀ := hl.trans hx
  have hy₀ := hr.trans hy
  have hk := rn_nonneg g.k
  unfold sumD
  exact ⟨h₁.trans (by gcongr),le_trans (by gcongr) h₂⟩

set_option maxHeartbeats 900000 in
lemma oneBox {z : Data} {Z : M} {R β μ b : ℝ} {x y κ : ℝ → ℝ} (h : Use z Z R β μ b x y κ)
    {i : ℕ} {g : Guide} {U : ℕ} (hg : validGuide g i = true) (hv : validBox z g U = true)
    (t : ℝ) (ht : t ∈ Ioo (atT i) (atT (i+1))) : val Z R β x y κ t ≤ height U * t^2 := by
  obtain ⟨ha,_,hc⟩ := grid hg
  have ht' : t ∈ Ioo (0:ℝ) 1 := ⟨ha.trans_lt ht.1,ht.2.trans hc⟩
  obtain ⟨hp,hP,hq,hQ⟩ := poly_bounds hg ht
  have hb := h.elig.2.2.2.1
  obtain ⟨hb₀,hb₁,_,_,_,_,hp'⟩ := h.ph
  obtain ⟨hx,hy,hx',hy',hxx,hyy,hk,hk'⟩ := hp' t ht'
  have hb₂ : b ≤ 917/860 := by nlinarith only [hb₁,mul_le_mul_of_nonneg_left h.low.le (zero_le_one.trans hb₀)]
  simp only [validGuide,Bool.and_eq_true,decide_eq_true_eq] at hg
  obtain ⟨⟨⟨h₀,_,hc',hcap,_⟩,h₁⟩,h₂⟩ := hg
  have hk₀ := slab_k h.ready hb h.lo h.hi hb₀ hb₂ hk hk' h₀ hc' ht h₁ h₂
  have hs := strip_ok hp hP hq hQ hk₀.1 hk₀.2
  have hμ := (limits h.low h.elig).1
  have hcap' : 3.823 ≤ rn g.k ∨ 35*1.982 ≤ (atT i)^3*(rn g.k)^5+(1-(atT i)^3)*7.475 := by
    rcases hcap with h|h
    · left
      have h' := Rat.cast_le (K:=ℝ) |>.mpr h
      norm_num [cast_nq] at h' ⊢
      exact h'
    · right
      have h' := Rat.cast_le (K:=ℝ) |>.mpr h
      norm_num [atT,cast_nq] at h' ⊢
      exact h'
  have hy₀ := rpow_le hb
  have hxl := floor_le.trans hx
  have hyl := floor_le.trans (hy₀.trans hy)
  have hxu := cap hx' hμ le_rfl ht' ha ht.1 hcap' hxx
  have hyu := cap hy' hμ hy₀ ht' ha ht.1 hcap' hyy
  have hbf := (by norm_num : (0:ℝ) ≤ 5).trans hb
  have hy₂ : rn z.y ≤ β^(1/4:ℝ) := by
    apply le_of_pow_le_pow_left₀ (by norm_num : (4:ℕ) ≠ 0) (by positivity)
    rw [oneFourth hbf]
    exact h.ready.yl.trans h.lo
  have hdm := domD hv hxl (hy₂.trans hy) hxu hyu
  simp only [validBox,Bool.and_eq_true,decide_eq_true_eq] at hv
  have hR := (by norm_num : (0:ℝ) < 43/50).trans h.low
  have hm := (by norm_num : (0:ℝ) < 1/40).trans_le (denom hx (hy₀.trans hy) hx' hy' hR h.high)
  have hx0 := hv.1.1
  have hz := walk_valid h.ready.fits hs hv.1.2.2.1 hxl hyl hxu hyu h.lo h.hi hR h.high hm
    (show 0 < U*1000 by positivity) h.ready.det hv.2 hdm.1 hdm.2
  rw [val, mul_comm (height U),show height U = rn (U*1000) by norm_num [height,rn,base]; ring]
  exact mul_le_mul_of_nonneg_left hz (sq_nonneg _)

def heightAt (us : List ℕ) (j : ℕ) := height (us[j]?.getD 0)
def cut : ℝ := 1/(148*2^60)

lemma end_cut : atT 162 = 1-cut := by norm_num [atT,cut,mark]
lemma init_cut : atT 0 = 0 := by norm_num [atT,mark]

lemma sum_cost (us : List ℕ) (i : ℕ) :
    ∑ j ∈ Finset.range us.length, heightAt us j * (atT (i+j+1)^3-atT (i+j)^3)/3 =
      (cost i us : ℝ) := by
  induction us generalizing i with
  | nil => simp [cost]
  | cons u us ih =>
    rw [List.length_cons,Finset.sum_range_succ', cost, Rat.cast_add, add_comm]
    congr 1
    · simp [heightAt, height, atT]
    · rw [← ih (i+1)]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [heightAt,List.getElem?_cons_succ,show i+(j+1) = i+1+j by omega]

lemma all_boxes {z : Data} {Z : M} {R β μ b : ℝ} {x y κ : ℝ → ℝ} (h : Use z Z R β μ b x y κ)
    {i : ℕ} {gs : List Guide} {us : List ℕ}
    (h₁ : guides i gs = true) (h₂ : boxes z gs us = true) :
    i+us.length = 162 ∧ ∀ j < us.length, atT (i+j) ≤ atT (i+j+1) ∧
      ∀ t ∈ Ioo (atT (i+j)) (atT (i+j+1)), val Z R β x y κ t ≤ heightAt us j * t^2 := by
  induction gs generalizing i us with
  | nil =>
    cases us with
    | nil => simpa [guides] using h₁
    | cons u us => simp [boxes] at h₂
  | cons g gs ih =>
    cases us with
    | nil => simp [boxes] at h₂
    | cons u us =>
      rw [guides, Bool.and_eq_true] at h₁
      rw [boxes, Bool.and_eq_true] at h₂
      obtain ⟨hlen,hh⟩ := ih h₁.2 h₂.2
      rw [List.length_cons]
      refine ⟨by omega,?_⟩
      rintro (_|j) hj
      · simp only [Nat.add_zero]
        exact ⟨(grid h₁.1).2.1.le,oneBox h h₁.1 h₂.1⟩
      · rw [show i+j.succ = i+1+j by omega]
        exact hh j (by omega)

lemma small_tail :
    cut * (10^12 + 10^12 * ((Real.log (2/cut))^2+2*Real.log (2/cut)+2)) ≤ 1/1000 := by
  have h₁ : 2/cut ≤ (2:ℝ)^69 := by norm_num [cut]
  have h₂ := Real.log_le_log (by norm_num [cut] : 0 < 2/cut) h₁
  rw [Real.log_pow] at h₂
  have h₃ : Real.log (2/cut) ≤ 69 := by
    norm_num at h₂
    norm_num [cut] at h₂ ⊢
    linarith only [h₂,Real.log_two_lt_d9]
  have h₄ : 0 ≤ Real.log (2/cut) := Real.log_nonneg (by norm_num [cut])
  have h₅ : (Real.log (2/cut))^2+2*Real.log (2/cut)+2 ≤ 5000 := by
    linarith only [pow_le_pow_left₀ h₄ h₃ 2,h₃]
  exact (mul_le_mul_of_nonneg_left
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left h₅ (by norm_num : (0:ℝ) ≤ 10^12)))
    (by norm_num [cut] : 0 ≤ cut)).trans (by norm_num [cut])

def wave (t : ℝ) := Real.log (2/(1-t))
def big (t : ℝ) := 10^12 + 10^12 * (wave t)^2

lemma wave_pos {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) : 0 ≤ wave t :=
  Real.log_nonneg ((le_div_iff₀ (sub_pos.mpr ht.2)).mpr (by linarith [ht.1]))

lemma wave_control {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) :
    RadiusShell.g t 1 ≤ 1+wave t := by
  have h₀ := ht.1
  have h₁ := ht.2
  have h₂ := wave_pos ht
  have hp := Real.pi_gt_three
  rcases le_total t (1/2) with hl|hh
  · have hu := RadiusShell.g_mono 1 le_rfl (show t ∈ Ico (0:ℝ) 1 from ⟨h₀.le,h₁⟩)
      (by norm_num : (1/2:ℝ) ∈ Ico (0:ℝ) 1) hl
    refine hu.trans (le_trans ?_ (le_add_of_nonneg_right h₂))
    change RadiusShell.g (1/2) 1 ≤ 1
    rw [RadiusShell.g, ite_eq_right (by norm_num : (1/2:ℝ) ≠ 0),
      div_le_iff₀ (by positivity)]
    norm_num
    linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 3),hp]
  · have hs := sub_pos.mpr h₁
    have hw : Real.log ((1+t)/(1-t)) ≤ wave t :=
      Real.log_le_log (by positivity) (div_le_div_of_nonneg_right (by linarith) hs.le)
    rw [RadiusShell.g,ite_eq_right h₀.ne',div_le_iff₀ (by positivity)]
    exact hw.trans ((le_add_of_nonneg_left zero_le_one).trans
      (le_mul_of_one_le_right (by positivity) (by nlinarith)))

lemma kappa_coarse {β b t κ : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) (hb : 1 ≤ b) (hβ : 5 ≤ β)
    (hβ' : β ≤ 617/40)
    (hl : (β+Real.sqrt 5*Real.sqrt 35)/(Real.sqrt 5+Real.sqrt 35)*G t b ≤ κ)
    (hh : κ ≤ Real.sqrt β*G t 1) : |κ| ≤ 4*(1+wave t) := by
  rw [G_eq ht.1] at hl hh
  have h₀ := RadiusShell.g_nonneg _ _ ⟨ht.1.le, ht.2⟩ hb
  have h₁ : 0 ≤ β := by linarith
  have h₂ : 0 ≤ κ := le_trans (mul_nonneg (by positivity) h₀) hl
  rw [abs_of_nonneg h₂]
  exact hh.trans (mul_le_mul (Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith⟩) (wave_control ht)
    (RadiusShell.g_nonneg _ _ ⟨ht.1.le,ht.2⟩ le_rfl) (by norm_num))

lemma q_coarse {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) :
    |qValR p₁r t| ≤ 1000 ∧ |qValR p₂r t| ≤ 1000 := by
  have hz : InI (0,1) t := by simpa [InI] using And.intro ht.1.le ht.2.le
  have aux (p : ℕ → ℚ)
      (h : -1000 ≤ (poly p (0,1)).1 ∧ (poly p (0,1)).2 ≤ 1000) :
      |qValR (fun i => (p i:ℝ)) t| ≤ 1000 := by
    have hq := poly_val p _ le_rfl hz
    exact abs_le.mpr ⟨le_trans (by exact_mod_cast h.1) hq.1,le_trans hq.2 (by exact_mod_cast h.2)⟩
  rw [p₁eq,p₂eq]
  exact ⟨aux p₁ (by decide +kernel),aux p₂ (by decide +kernel)⟩

lemma factors {x y β : ℝ} (hx : l ≤ x) (hy : l ≤ y) (hx' : x ≤ (391/200)^2)
    (hy' : y ≤ (391/200)^2) (hl : 5 ≤ β) (hh : β ≤ 617/40) :
    |aR x y| ≤ 1 ∧ |BR x y - β*aR x y| ≤ 100 := by
  have hl₁ : 1 ≤ l := le_trans (by rw [floorVal]; norm_num) floor_le
  have hx₀ := zero_lt_one.trans_le (hl₁.trans hx)
  have hy₀ := zero_lt_one.trans_le (hl₁.trans hy)
  have h₁ := a_anti zero_lt_one zero_lt_one (hl₁.trans hx) (hl₁.trans hy)
  have h₂ := B_mono hx₀ hy₀ (show x ≤ 4 by linarith) (show y ≤ 4 by linarith)
  have ha : 0 < aR x y := by unfold aR; positivity
  have hb : 0 < BR x y := by unfold BR; positivity
  have hu : aR x y ≤ 1 := h₁.trans (by norm_num [aR])
  have hv : BR x y ≤ 30 := h₂.trans (by norm_num [BR,aR])
  exact ⟨by rwa [abs_of_pos ha],abs_le.mpr
    ⟨by linarith [mul_le_mul hh hu ha.le (by norm_num)],by nlinarith⟩⟩

lemma norm3 {p x y a j B : ℝ} (hp : |p| ≤ B) (hx : |x| ≤ 20) (hy : |y| ≤ 1)
    (ha : |a| ≤ 1) (hj : |j| ≤ 100) :
    |p+x*a+y*j| ≤ B+20*1+1*100 := by
  refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add hp ?_)) ?_)
  · rw [abs_mul]
    exact mul_le_mul hx ha (abs_nonneg _) (by norm_num)
  · rw [abs_mul]
    exact mul_le_mul hy hj (abs_nonneg _) (by norm_num)

lemma norm_key {z : Data} {Z : M} {t κ : ℝ} (h : Ready z Z)
    (hp : |qValR p₁r t| ≤ 1000) (hq : |qValR p₂r t| ≤ 1000) (hk : |κ| ≤ 4*(1+wave t)) :
    |key z.geom t κ| ≤ 4000+4*wave t := by
  have h₁ : |329/1000*z.geom.a| ≤ 329/1000*10 := by
    rw [abs_of_nonneg (mul_nonneg (by norm_num) h.fits.a)]
    exact mul_le_mul_of_nonneg_left h.a (by norm_num)
  have h₂ : |26/1000*z.geom.b| ≤ 26/1000*20 := by
    rw [abs_of_nonneg (mul_nonneg (by norm_num) h.fits.b)]
    exact mul_le_mul_of_nonneg_left h.b (by norm_num)
  unfold key
  refine (abs_sub _ _).trans ((add_le_add (abs_add_le _ _) hk).trans ?_)
  rw [abs_mul,abs_mul (26/1000*z.geom.b)]
  linarith only [mul_le_mul h₁ hp (abs_nonneg _) (by norm_num),mul_le_mul h₂ hq (abs_nonneg _) (by norm_num)]

lemma energy_coarse {D a b c l : ℝ} (hD : 1/100 ≤ D)
    (ha : |a| ≤ 1200) (hb : |b| ≤ 1200) (hc : |c| ≤ 5000+4*l) :
    0 ≤ energy D a b c ∧ energy D a b c ≤ 10^10+10^10*l^2 := by
  have hd := lt_of_lt_of_le (by norm_num : (0:ℝ) < 1/100) hD
  unfold energy
  refine ⟨by positivity,?_⟩
  have h₁ := sq_le_sq.mpr (ha.trans (le_abs_self _))
  have h₂ := sq_le_sq.mpr (hb.trans (le_abs_self _))
  have h₃ := sq_le_sq.mpr (hc.trans (le_abs_self _))
  have h₄ : c^2/D ≤ c^2/(1/100) := div_le_div_of_nonneg_left (sq_nonneg _) (by norm_num) hD
  linarith only [h₁,h₂,h₃,h₄,sq_nonneg (5000-4*l),sq_nonneg l]

set_option maxHeartbeats 950000 in
lemma major {z : Data} {Z : M} {R β μ b : ℝ} {x y κ : ℝ → ℝ}
    (h : Use z Z R β μ b x y κ) {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) :
    0 ≤ val Z R β x y κ t ∧ val Z R β x y κ t ≤ big t := by
  have hR := (by norm_num : (0:ℝ) < 43/50).trans h.low
  have hlo := h.elig.2.2.2.1
  have hhi := (limits h.low h.elig).2
  have hf := h.ready.fits
  obtain ⟨hb,_,_,_,_,_,hh⟩ := h.ph
  obtain ⟨hx,hy,hx',hy',_,_,hk,hk'⟩ := hh t ht
  obtain ⟨hp,hq⟩ := q_coarse ht
  have hy₀ := (rpow_le hlo).trans hy
  obtain ⟨ha,hj⟩ := factors hx hy₀ hx' hy' hlo hhi
  have hκ := kappa_coarse ht hb hlo hhi hk hk'
  have e₁ := norm3 hp (show |-z.geom.a| ≤ 20 by rw [abs_neg,abs_of_nonneg hf.a]; linarith [h.ready.a])
    (show |-z.geom.w| ≤ 1 by rw [abs_neg,abs_of_nonneg hf.w]; exact h.ready.w) ha hj
  have e₂ := norm3 hq (show |-z.geom.b| ≤ 20 by rw [abs_neg,abs_of_nonneg hf.b]; exact h.ready.b)
    (show |z.geom.h| ≤ 1 by rw [abs_of_nonneg hf.h]; exact h.ready.h) ha hj
  have e₃ := norm3 (norm_key h.ready hp hq hκ) (h.ready.A.trans (by norm_num : (10:ℝ) ≤ 20))
    (show |-z.geom.J| ≤ 1 by rw [abs_neg,abs_of_nonneg hf.J]; exact h.ready.J) ha hj
  obtain ⟨en,eu⟩ := energy_coarse (l:=wave t) hf.det
    (e₁.trans (by norm_num)) (e₂.trans (by norm_num)) (e₃.trans (by linarith))
  have hm := denom hx hy₀ hx' hy' hR h.high
  have hm₀ := (by norm_num : (0:ℝ) < 1/40).trans_le hm
  have he := div_nonneg en hm₀.le
  rw [val,as_trace hf,num]
  refine ⟨mul_nonneg (sq_nonneg _) he,?_⟩
  refine (mul_le_of_le_one_left he (pow_le_one₀ ht.1.le ht.2.le)).trans ?_
  rw [div_le_iff₀ hm₀]
  refine eu.trans (le_trans ?_ (mul_le_mul_of_nonneg_left hm (by unfold big; positivity : 0 ≤ big t)))
  unfold big
  linarith only [sq_nonneg (wave t)]

lemma integrable_val {z : Data} {Z : M} {R β μ b : ℝ} {x y κ : ℝ → ℝ}
    (h : Use z Z R β μ b x y κ) :
    IntegrableOn (val Z R β x y κ) (Ioo (0:ℝ) 1) := by
  have hs : MemLp wave 2 (volume.restrict (Ioo (0:ℝ) 1)) := by
    unfold wave
    simpa only [mul_div_cancel_left₀ _ Real.pi_ne_zero] using logMajorant Real.pi
  have h₁ : IntegrableOn (fun _ : ℝ => (10:ℝ)^12) (Ioo (0:ℝ) 1) :=
    integrableOn_const (by rw [Real.volume_Ioo]; finiteness)
  have h₂ : IntegrableOn big (Ioo (0:ℝ) 1) := h₁.add (hs.integrable_sq.const_mul (10^12))
  have hm : Measurable (val Z R β x y κ) := by
    obtain ⟨_,_,_,hx,hy,hk,_⟩ := h.ph
    unfold val CertBox.trace qValR mR BR aR
    fun_prop
  refine h₂.mono' hm.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  rw [Real.norm_eq_abs,abs_of_nonneg (major h ht).1]
  exact (major h ht).2

def Result (Z : M) (R β : ℝ) (x y κ : ℝ → ℝ) :=
  1/100 ≤ Δ Z (329/1000) (26/1000) ∧
  IntegrableOn (val Z R β x y κ) (Ioo (0:ℝ) 1) ∧
  (∫ t in Ioo (0:ℝ) 1, val Z R β x y κ t) ≤ 898870691/1000000000

set_option maxRecDepth 5000 in
lemma finish {z : Data} {Z : M} {R β μ b : ℝ} {x y κ : ℝ → ℝ}
    {gs : List Guide} {us : List ℕ} (h : Use z Z R β μ b x y κ)
    (hm : guides 0 gs = true)
    (hv : (boxes z gs us && decide (cost 0 us ≤ 897/1000)) = true) :
    Result Z R β x y κ := by
  rw [Bool.and_eq_true,decide_eq_true_eq] at hv
  obtain ⟨hlen,hu⟩ := all_boxes h hm hv.1
  simp only [zero_add] at hlen hu
  have hf := integrable_val h
  have he : 0 < cut := by norm_num [cut]
  have hi : cut < 1 := by norm_num [cut]
  have hs := Conjectures.Tfc.RadiusIntervalLogTailUpperBound us.length atT (heightAt us)
    cut (10^12) (10^12) (val Z R β x y κ) he hi init_cut (by rw [hlen,end_cut])
    (fun j hj => (hu j hj).1) (by norm_num) (by norm_num) hf
    (fun j hj => (hu j hj).2)
    (fun t ht => (major h (t:=t) ⟨lt_trans (sub_pos.mpr hi) ht.1,ht.2⟩).2)
  have hc := sum_cost us 0
  simp only [zero_add] at hc
  rw [hc] at hs
  have hq : (cost 0 us : ℝ) ≤ 897/1000 := by
    have h' := Rat.cast_le (K:=ℝ) |>.mpr hv.2
    push_cast at h'
    exact h'
  refine ⟨by rw [← h.ready.fits.cd]; exact h.ready.fits.det,hf,?_⟩
  exact hs.trans ((add_le_add hq small_tail).trans (by norm_num))

abbrev Row := (ℚ × ℚ) × (ℚ × ℚ) × ((ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ))
def row0 : Row := ((43/50,22/25),(5,25/4),(211229253, -61050218, -125317589),(-118591, -1070868, 1387257))
def row1 : Row := ((43/50,22/25),(25/4,15/2),(217022582, -60046267, -125330675),(-51881, -1084169, 1364266))
def row2 : Row := ((43/50,22/25),(15/2,35/4),(227046314, -60297743, -129219133),(-7294, -1097323, 1351280))
def row3 : Row := ((43/50,22/25),(35/4,10),(229925036, -60014699, -130210428),(22410, -1103057, 1379217))
def row4 : Row := ((43/50,22/25),(10,45/4),(300614551, -73032412, -155907898),(-171951, -1061725, 1436902))
def row5 : Row := ((43/50,22/25),(45/4,25/2),(305408233, -72744070, -160017143),(-112624, -1072848, 1428361))
def row6 : Row := ((43/50,22/25),(25/2,55/4),(335617568, -77678155, -174388135),(-162000, -1063010, 1494989))
def row7 : Row := ((43/50,22/25),(55/4,15),(335688963, -77516757, -174390182),(-160649, -1061190, 1496056))
def row8 : Row := ((43/50,22/25),(15,617/40),(342967195, -77206216, -184645723),(-39109, -1086084, 1495980))
def cells := [row0,row1,row2,row3,row4,row5,row6,row7,row8]
def inside := fun (row : Row) (R β : ℝ) =>
      R ∈ Set.Ioc (row.1.1 : ℝ) (row.1.2 : ℝ) ∧
      β ∈ Set.Icc (row.2.1.1 : ℝ) (row.2.1.2 : ℝ)
def coeff := fun (v : ℤ × ℤ × ℤ) =>
      ((v.1 : ℚ) / 10000000, (v.2.1 : ℚ) / 10000000, (v.2.2 : ℚ) / 10000000)

def coeffs (r : Row) : M := (coeff r.2.2.1,coeff r.2.2.2)

structure Assign (r : Row) (z : Data) : Prop where
  left : (r.1.1:ℝ) = 43/50
  right : (r.1.2:ℝ) = 22/25
  lo : (r.2.1.1:ℝ) = z.geom.lo
  hi : (r.2.1.2:ℝ) = z.geom.hi
  ready : Ready z (coeffs r)

lemma solve_row {r : Row} {z : Data} {gs : List Guide} {us : List ℕ}
    (ha : Assign r z) (hm : guides 0 gs = true)
    (hv : (boxes z gs us && decide (cost 0 us ≤ 897/1000)) = true)
    (R β μ b : ℝ) (x y κ : ℝ → ℝ) (he : eligible R β μ)
    (hi : inside r R β) (hp : physical R β μ b x y κ) :
    Result (coeffs r) R β x y κ := by
  unfold inside at hi
  rw [ha.left,ha.right,ha.lo,ha.hi] at hi
  exact finish ⟨ha.ready,he,hi.1.1,hi.1.2,hi.2.1,hi.2.2,hp⟩ hm hv

lemma beta_cover (R : ℝ) (hr : R ∈ Ioc (43/50:ℝ) (22/25))
    (β μ : ℝ) (he : eligible R β μ) : ∃ r ∈ cells, inside r R β := by
  have h₀ := he.2.2.2.1
  have ht := (limits hr.1 he).2
  rcases le_total β (25/4:ℝ) with hu|h1
  · refine ⟨row0,by simp [cells],?_⟩
    norm_num [inside,row0,mem_Ioc,mem_Icc]
    exact ⟨hr,h₀,hu⟩
  rcases le_total β (15/2:ℝ) with hu|h2
  · refine ⟨row1,by simp [cells],?_⟩
    norm_num [inside,row1,mem_Ioc,mem_Icc]
    exact ⟨hr,h1,hu⟩
  rcases le_total β (35/4:ℝ) with hu|h3
  · refine ⟨row2,by simp [cells],?_⟩
    norm_num [inside,row2,mem_Ioc,mem_Icc]
    exact ⟨hr,h2,hu⟩
  rcases le_total β (10:ℝ) with hu|h4
  · refine ⟨row3,by simp [cells],?_⟩
    norm_num [inside,row3,mem_Ioc,mem_Icc]
    exact ⟨hr,h3,hu⟩
  rcases le_total β (45/4:ℝ) with hu|h5
  · refine ⟨row4,by simp [cells],?_⟩
    norm_num [inside,row4,mem_Ioc,mem_Icc]
    exact ⟨hr,h4,hu⟩
  rcases le_total β (25/2:ℝ) with hu|h6
  · refine ⟨row5,by simp [cells],?_⟩
    norm_num [inside,row5,mem_Ioc,mem_Icc]
    exact ⟨hr,h5,hu⟩
  rcases le_total β (55/4:ℝ) with hu|h7
  · refine ⟨row6,by simp [cells],?_⟩
    norm_num [inside,row6,mem_Ioc,mem_Icc]
    exact ⟨hr,h6,hu⟩
  rcases le_total β (15:ℝ) with hu|h8
  · refine ⟨row7,by simp [cells],?_⟩
    norm_num [inside,row7,mem_Ioc,mem_Icc]
    exact ⟨hr,h7,hu⟩
  refine ⟨row8,by simp [cells],?_⟩
  norm_num [inside,row8,mem_Ioc,mem_Icc]
  exact ⟨hr,h8,ht⟩

-- Heights use units of 1/10000. All table entries are checked below.
def mesh : List Guide := [
  ⟨38230000,127167757,127168594,27207265,27221701,2799679,3183148,0,0⟩,
  ⟨38230000,127165250,127167758,27221700,27264999,2799716,3183294,0,0⟩,
  ⟨38230000,127161070,127165251,27264995,27337129,2799829,3183536,0,0⟩,
  ⟨38230000,127155218,127161071,27337118,27438040,2800016,3183875,0,0⟩,
  ⟨38230000,127147693,127155219,27438018,27567659,2800279,3184312,0,0⟩,
  ⟨38230000,127138496,127147695,27567623,27725894,2800616,3184846,0,0⟩,
  ⟨38230000,127127625,127138497,27725841,27912631,2801029,3185477,0,0⟩,
  ⟨38230000,127115080,127127627,27912558,28127739,2801517,3186206,0,0⟩,
  ⟨38230000,127100860,127115082,28127641,28371062,2802081,3187032,0,0⟩,
  ⟨38230000,127084965,127100862,28370937,28642427,2802720,3187957,0,0⟩,
  ⟨38230000,127067394,127084967,28642272,28941642,2803435,3188981,0,0⟩,
  ⟨38230000,127048145,127067396,28941453,29268491,2804226,3190103,0,0⟩,
  ⟨38230000,127027218,127048147,29268265,29622743,2805094,3191325,0,0⟩,
  ⟨38230000,127004612,127027220,29622477,30004144,2806038,3192646,0,0⟩,
  ⟨38230000,126980326,127004614,30003835,30412424,2807059,3194067,0,0⟩,
  ⟨38230000,126954358,126980328,30412067,30847290,2808156,3195588,0,0⟩,
  ⟨38230000,126926708,126954361,30846884,31308435,2809332,3197211,0,0⟩,
  ⟨38230000,126897375,126926711,31307976,31795528,2810585,3198935,0,0⟩,
  ⟨38230000,126866357,126897378,31795014,32308225,2811916,3200762,0,0⟩,
  ⟨38230000,126833653,126866360,32307652,32846160,2813326,3202691,0,0⟩,
  ⟨38230000,126799262,126833656,32845525,33408952,2814814,3204724,0,0⟩,
  ⟨38230000,126763183,126799266,33408253,33996201,2816383,3206861,0,0⟩,
  ⟨38230000,126725415,126763187,33995435,34607490,2818031,3209103,0,0⟩,
  ⟨38230000,126685957,126725419,34606654,35242387,2819759,3211450,0,0⟩,
  ⟨38230000,126644808,126685961,35241478,35900441,2821568,3213904,0,0⟩,
  ⟨38230000,126601966,126644812,35899457,36581186,2823459,3216466,0,0⟩,
  ⟨38230000,126557432,126601971,36580125,37284142,2825432,3219135,0,0⟩,
  ⟨38230000,126511204,126557436,37283001,38008811,2827487,3221914,0,0⟩,
  ⟨38230000,126463281,126511208,38007588,38754683,2829626,3224803,0,0⟩,
  ⟨38230000,126413664,126463286,38753375,39521231,2831848,3227804,0,0⟩,
  ⟨38230000,126362351,126413668,39519836,40307915,2834156,3230916,0,0⟩,
  ⟨38230000,126309343,126362356,40306431,41114181,2836548,3234142,0,0⟩,
  ⟨38230000,126254639,126309347,41112607,41939464,2839027,3237483,0,0⟩,
  ⟨38230000,126198240,126254643,41937797,42783184,2841593,3240940,0,0⟩,
  ⟨38230000,126140145,126198244,42781423,43644749,2844246,3244514,0,0⟩,
  ⟨38230000,126080355,126140148,43642892,44523557,2846988,3248206,0,0⟩,
  ⟨38230000,126018871,126080358,44521602,45418993,2849820,3252018,0,0⟩,
  ⟨38230000,125955693,126018874,45416938,46330431,2852741,3255952,0,0⟩,
  ⟨38230000,125890824,125955696,46328276,47257238,2855755,3260008,0,0⟩,
  ⟨38230000,125824263,125890826,47254980,48198767,2858860,3264189,0,0⟩,
  ⟨38230000,125756013,125824265,48196407,49154366,2862059,3268496,0,0⟩,
  ⟨38230000,125686076,125756015,49151901,50123370,2865353,3272931,0,0⟩,
  ⟨38230000,125614454,125686077,50120801,51105111,2868742,3277495,0,0⟩,
  ⟨38230000,125541149,125614455,51102435,52098910,2872227,3282191,0,0⟩,
  ⟨38230000,125466164,125541151,52096127,53104082,2875811,3287020,0,0⟩,
  ⟨38230000,125389502,125466167,53101192,54119936,2879494,3291984,0,0⟩,
  ⟨38230000,125311168,125389506,54116937,55145774,2883278,3297085,0,0⟩,
  ⟨38230000,125231165,125311173,55142667,56180895,2887163,3302326,0,0⟩,
  ⟨38230000,125149497,125231170,56177678,57224591,2891151,3307709,0,0⟩,
  ⟨38230000,125066169,125149503,57221266,58276152,2895245,3313236,0,1⟩,
  ⟨38230000,124981185,125066176,58272718,59334864,2899444,3318909,0,1⟩,
  ⟨38230000,124894553,124981194,59331320,60400009,2903751,3324731,0,1⟩,
  ⟨38230000,124806276,124894563,60396356,61470868,2908167,3330704,0,1⟩,
  ⟨38230000,124716362,124806288,61467107,62546721,2912695,3336832,1,1⟩,
  ⟨38230000,124624818,124716375,62542852,63626846,2917335,3343116,1,1⟩,
  ⟨38230000,124531650,124624832,63622868,64710519,2922089,3349560,1,1⟩,
  ⟨38230000,124436866,124531666,64706435,65797020,2926960,3356168,1,1⟩,
  ⟨38230000,124340473,124436883,65792829,66885627,2931949,3362941,1,1⟩,
  ⟨38230000,124242482,124340493,66881330,67975621,2937058,3369883,1,1⟩,
  ⟨38230000,124142900,124242503,67971219,69066282,2942290,3376998,1,1⟩,
  ⟨38230000,124041737,124142923,69061777,70156898,2947646,3384289,1,1⟩,
  ⟨38230000,123939003,124041762,70152290,71246754,2953128,3391760,1,1⟩,
  ⟨38230000,123834707,123939030,71242045,72335145,2958740,3399415,1,1⟩,
  ⟨38167200,123728862,123834737,72330336,73421365,2964483,3407257,1,1⟩,
  ⟨37811600,123621477,123728894,73416458,74504716,2970359,3415291,1,1⟩,
  ⟨37464900,123512566,123621512,74499713,75584506,2976372,3423521,1,1⟩,
  ⟨37126800,123402139,123512603,75579408,76660048,2982524,3431951,1,1⟩,
  ⟨36796900,123290209,123402178,76654857,77730661,2988818,3440586,1,1⟩,
  ⟨36475000,123176790,123290251,77725379,78795674,2995256,3449431,1,1⟩,
  ⟨36160600,123061895,123176835,78790303,79854421,3001842,3458492,1,1⟩,
  ⟨35853600,122945537,123061942,79848963,80906246,3008578,3467773,1,1⟩,
  ⟨35553700,122827730,122945587,80900704,81950501,3015468,3477279,1,1⟩,
  ⟨35260500,122708490,122827784,81944878,82986550,3022516,3487017,1,1⟩,
  ⟨34974000,122587832,122708547,82980847,84013765,3029724,3496993,1,1⟩,
  ⟨34693700,122465769,122587891,84007984,85031527,3037096,3507212,1,1⟩,
  ⟨34419700,122342319,122465831,85025673,86039232,3044636,3517682,1,1⟩,
  ⟨34151500,122217496,122342384,86033306,87036285,3052348,3528409,1,1⟩,
  ⟨33889000,122091318,122217565,87030290,88022102,3060236,3539401,1,1⟩,
  ⟨33632100,121963800,122091390,88016042,88996115,3068304,3550664,1,1⟩,
  ⟨33380500,121834959,121963875,88989991,89957765,3076557,3562207,1,1⟩,
  ⟨33134200,121704812,121835037,89951582,90906510,3084998,3574039,1,1⟩,
  ⟨32892800,121573375,121704893,90900270,91841818,3093634,3586167,1,1⟩,
  ⟨32656300,121440666,121573459,91835525,92763175,3102468,3598600,1,1⟩,
  ⟨32424500,121306702,121440754,92756832,93670078,3111506,3611349,1,1⟩,
  ⟨32197200,121171499,121306793,93663688,94562041,3120754,3624423,1,1⟩,
  ⟨31974400,121035076,121171593,94555607,95438592,3130217,3637832,1,1⟩,
  ⟨31755900,120897448,121035173,95432119,96299276,3139901,3651589,1,1⟩,
  ⟨31541500,120758633,120897548,96292766,97143653,3149812,3665703,1,1⟩,
  ⟨31331200,120618648,120758736,97137109,97971297,3159956,3680189,1,2⟩,
  ⟨31124800,120477508,120618754,97964724,98781802,3170341,3695057,1,2⟩,
  ⟨30922200,120335230,120477617,98775203,99574775,3180973,3710323,1,2⟩,
  ⟨30723400,120191831,120335342,99568154,100349843,3191860,3726000,1,2⟩,
  ⟨30528100,120047324,120191945,100343203,101106647,3203009,3742104,1,2⟩,
  ⟨30336400,119901725,120047440,101099992,101844846,3214430,3758651,1,2⟩,
  ⟨30148000,119755048,119901844,101838180,102564116,3226129,3775657,1,2⟩,
  ⟨29963000,119607306,119755169,102557442,103264151,3238117,3793141,2,2⟩,
  ⟨29781200,119458513,119607430,103257473,103944661,3250402,3811123,2,2⟩,
  ⟨29602600,119308681,119458639,103937981,104605373,3262995,3829621,2,2⟩,
  ⟨29427000,119157820,119308808,104598696,105246031,3275906,3848658,2,2⟩,
  ⟨29254500,119005941,119157948,105239361,105866399,3289145,3868257,2,2⟩,
  ⟨29084800,118853052,119006070,105859739,106466254,3302726,3888443,2,2⟩,
  ⟨28918000,118699162,118853182,106459607,107045392,3316659,3909241,2,2⟩,
  ⟨28753900,118544276,118699292,107038762,107603626,3330957,3930680,2,2⟩,
  ⟨28592500,118388399,118544406,107597016,108140783,3345635,3952789,2,2⟩,
  ⟨28433800,118231536,118388530,108134197,108656710,3360707,3975601,2,2⟩,
  ⟨28277600,118073687,118231666,108650150,109151267,3376188,3999150,2,2⟩,
  ⟨28123900,117914852,118073815,109144736,109624329,3392094,4023473,2,2⟩,
  ⟨27972700,117755030,117914979,109617831,110075791,3408442,4048610,2,2⟩,
  ⟨27823900,117594216,117755155,110069328,110505556,3425250,4074604,2,2⟩,
  ⟨27677400,117432404,117594339,110499131,110913548,3442539,4101500,2,2⟩,
  ⟨27533200,117269585,117432524,110907163,111299699,3460328,4129351,2,2⟩,
  ⟨27391200,117105748,117269701,111293358,111663959,3478640,4158210,2,2⟩,
  ⟨27251400,116940879,117105860,111657664,112006288,3497498,4188136,2,2⟩,
  ⟨27113800,116774961,116940986,112000040,112326659,3516927,4219194,2,2⟩,
  ⟨26978200,116607974,116775062,112320461,112625055,3536954,4251454,2,2⟩,
  ⟨26844600,116439897,116608070,112618908,112901471,3557608,4284995,2,3⟩,
  ⟨26713100,116270701,116439985,112895377,113155912,3578920,4319901,2,3⟩,
  ⟨26583400,116100358,116270782,113149873,113388390,3600923,4356264,2,3⟩,
  ⟨26455700,115928834,116100431,113382406,113598927,3623652,4394189,2,3⟩,
  ⟨26329900,115756091,115928897,113593000,113787550,3647147,4433790,2,3⟩,
  ⟨26205900,115582089,115756144,113781680,113954293,3671449,4475194,2,3⟩,
  ⟨26083700,115406779,115582130,113948481,114099196,3696603,4518543,2,3⟩,
  ⟨25963200,115230113,115406808,114093441,114222300,3722658,4563995,2,3⟩,
  ⟨25844500,115052035,115230129,114216603,114323650,3749668,4611731,3,3⟩,
  ⟨25727400,114872468,115052052,114318010,114403291,3777690,4661951,3,3⟩,
  ⟨25612000,114691362,114872502,114397709,114461271,3806789,4714887,3,3⟩,
  ⟨25498200,114508645,114691414,114455744,114497632,3837033,4770800,3,3⟩,
  ⟨25386000,114324241,114508717,114492159,114512415,3868499,4829993,3,3⟩,
  ⟨25275300,114138065,114324333,114500265,114512387,3901272,4892815,3,3⟩,
  ⟨25166200,113950030,114138180,114472043,114505630,3935444,4959672,3,3⟩,
  ⟨25058600,113760038,113950168,114422328,114477362,3971118,5031044,3,4⟩,
  ⟨24952400,113567988,113760202,114351132,114427604,4008409,5107497,3,4⟩,
  ⟨24847600,113373770,113568179,114258454,114356369,4047444,5189710,3,4⟩,
  ⟨24744300,113177265,113373990,114144281,114263655,4088369,5278503,3,4⟩,
  ⟨24642400,112978350,113177516,114008583,114149451,4131344,5374884,3,4⟩,
  ⟨24541800,112776891,112978633,113851312,114013727,4176552,5480104,3,4⟩,
  ⟨24442500,112572746,112777207,113672403,113856436,4224201,5595749,3,4⟩,
  ⟨24344600,112365765,112573099,113471765,113677513,4274530,5723862,3,4⟩,
  ⟨24247900,112155789,112366156,113249286,113476868,4327811,5867141,3,4⟩,
  ⟨24152500,111942649,112156221,113004825,113254388,4384364,6029255,3,5⟩,
  ⟨24058400,111726168,111943124,112738211,113009934,4444556,6215357,4,5⟩,
  ⟨23965400,111506155,111726687,112449245,112743336,4508825,6433022,4,5⟩,
  ⟨23873700,111282413,111506722,112137688,112454394,4577687,6694026,4,5⟩,
  ⟨23783100,111054730,111283029,111803267,112142871,4651762,7018160,4,6⟩,
  ⟨23693700,110822887,111055399,111445669,111808495,4731802,7442646,4,6⟩,
  ⟨23605400,110586649,110823611,111064536,111450952,4818731,8051324,4,7⟩,
  ⟨23518300,110345773,110587431,110659464,111069886,4913703,9112677,4,8⟩,
  ⟨23432200,110223515,110345980,110447811,110660817,5018180,10191409,4,9⟩,
  ⟨23389600,110161916,110223569,110339679,110448152,5074555,11280557,4,10⟩,
  ⟨23368400,110130998,110161931,110285033,110339765,5103897,12375806,4,11⟩,
  ⟨23357800,110115509,110131002,110257565,110285056,5118873,13474558,4,12⟩,
  ⟨23352500,110107757,110115511,110243794,110257571,5126440,14575291,4,13⟩,
  ⟨23349900,110103879,110107758,110236900,110243797,5130243,15677131,4,14⟩,
  ⟨23348500,110100060,110103880,110230107,110236902,5132150,22294665,4,20⟩,
  ⟨23347200,110100000,110100061,110230001,110230108,5134030,28913700,4,26⟩,
  ⟨23347200,110100000,110100001,110230000,110230002,5134060,35532768,4,32⟩,
  ⟨23347200,110100000,110100001,110230000,110230001,5134060,42151838,4,38⟩,
  ⟨23347200,110100000,110100001,110230000,110230001,5134060,48770907,4,44⟩,
  ⟨23347200,110100000,110100001,110230000,110230001,5134060,55389976,4,50⟩,
  ⟨23347200,110100000,110100001,110230000,110230001,5134060,62009046,4,56⟩,
  ⟨23347200,110100000,110100001,110230000,110230001,5134060,68628115,4,62⟩,
  ⟨23347200,110100000,110100001,110230000,110230001,5134060,75247185,4,68⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
lemma mesh_ok : guides 0 mesh = true := by decide +kernel

def z0 : Data := ⟨50000000,62500000,61050218,125317589,1070868,1387257,4777500992960686580000,181748122087469980000,25900426292960686580000,14953000,22360467,25000000⟩
def u0 : List ℕ := [
  244106,243986,243582,242894,241925,240677,239154,237360,235300,232980,230406,227586,
  224528,221239,217730,214009,210088,205977,201688,197233,192623,187873,183099,178105,
  173012,167832,162580,157272,151921,146543,141153,135765,130587,125248,120339,115108,
  110441,107250,104335,100876,98168,96486,94802,93020,91428,89429,87343,85425,
  83680,81949,80234,78537,76860,75285,73789,72311,70851,69411,67992,66595,
  65221,63898,62596,61306,59989,58525,57227,55961,54726,53522,52348,50916,
  49850,48808,47790,46796,45825,44835,43850,42898,42000,41134,40289,39470,
  38676,37899,37140,36397,35660,34933,34216,33517,32830,32165,31513,30876,
  30253,29650,29045,28447,27856,27273,26695,26122,25571,25008,24448,23892,
  23339,22776,22228,21683,21140,20598,20057,19518,18988,18451,17914,17381,
  16857,16351,15869,15424,14974,14533,14072,13612,13159,12723,12287,11849,
  11411,10976,10544,10117,9701,9297,8906,8533,8179,7848,7734,7871,
  8206,8906,10550,12344,14672,17470,20708,24374,28462,61757,109964,173126,
  251225,344260,452233,575142,712988,865771]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
lemma cert0 : (boxes z0 mesh u0 && decide (cost 0 u0 ≤ 897/1000)) = true := by decide +kernel

def z1 : Data := ⟨62500000,75000000,60046267,125330675,1084169,1364266,5755962640761436690000,174912152651551670000,27458220840761436690000,15811000,23893795,27386128⟩
def u1 : List ℕ := [
  244468,244348,243943,243255,242285,241036,239512,237717,235655,233334,230759,227937,
  224876,221586,218074,214351,210427,206313,202021,197562,192949,188194,183311,178314,
  173215,168129,162871,157556,152198,146812,141413,136016,130637,125475,120546,115304,
  110139,107371,104519,100897,98883,97169,95056,93356,91463,89422,87614,85818,
  84036,82268,80517,78898,77343,75804,74282,72778,71294,69830,68387,66985,
  65622,64280,62961,61653,60203,58670,57190,55818,54628,53464,52325,51101,
  50000,48926,47878,46856,45860,44888,43941,43018,42118,41240,40383,39548,
  38726,37936,37159,36397,35656,34929,34224,33535,32859,32196,31544,30903,
  30273,29651,29039,28435,27838,27248,26665,26087,25514,24945,24381,23820,
  23262,22713,22160,21609,21060,20512,19965,19420,18875,18332,17795,17254,
  16714,16175,15645,15127,14629,14183,13744,13288,12849,12424,11999,11572,
  11144,10716,10294,9877,9469,9072,8688,8320,7970,7642,7629,7815,
  8217,9023,10886,12949,15598,18771,22440,26593,31222,68919,123498,195002,
  283414,388733,510960,650094,806135,979083]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
lemma cert1 : (boxes z1 mesh u1 && decide (cost 0 u1 ≤ 897/1000)) = true := by decide +kernel

def z2 : Data := ⟨75000000,87500000,60297743,129219133,1097323,1351280,6401418875507939650000,173016949985681410000,29106050275507939650000,16548000,25427123,29580399⟩
def u2 : List ℕ := [
  248654,248534,248127,247435,246460,245204,243671,241865,239792,237457,234866,232027,
  228948,225637,222103,218357,214409,210268,205949,201461,196817,192031,187116,182084,
  176951,171731,166437,161184,155787,150362,144923,139486,134065,128676,123455,118621,
  113413,108433,105636,102230,99517,97772,95573,93887,91574,89722,87880,86050,
  84250,82627,81016,79419,77837,76271,74722,73193,71697,70251,68825,67420,
  65860,64463,63090,61728,60329,58681,57413,56172,54959,53770,52490,51250,
  50155,49085,48033,46996,45976,44971,44027,43103,42185,41295,40434,39589,
  38775,37979,37201,36441,35697,34969,34256,33558,32873,32200,31540,30892,
  30253,29625,29005,28394,27791,27195,26605,26021,25442,24868,24299,23732,
  23169,22609,22051,21496,20945,20393,19841,19290,18741,18193,17648,17103,
  16562,16017,15473,14929,14393,13865,13360,12912,12484,12074,11656,11239,
  10822,10404,9993,9587,9189,8801,8427,8068,7729,7412,7502,7740,
  8212,9123,11193,13500,16437,19944,23992,28571,33675,75210,135329,214074,
  311429,427391,561963,715142,886930,1077327]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
lemma cert2 : (boxes z2 mesh u2 && decide (cost 0 u2 ≤ 897/1000)) = true := by decide +kernel

def z3 : Data := ⟨87500000,100000000,60014699,130210428,1103057,1379217,6734463278375394870000,168862801989165710000,29726966878375394870000,17198000,26960452,31622777⟩
def u3 : List ℕ := [
  242070,241952,241552,240871,239911,238675,237167,235390,233350,231053,228504,225712,
  222683,219427,215953,212270,208389,204320,200076,195668,191108,186409,181585,176649,
  171614,166496,161308,156162,150878,145569,140249,134935,129639,124379,119726,114577,
  110260,106844,104161,101763,99677,97602,95568,93681,91799,89925,88061,86387,
  84733,83089,81458,79841,78240,76655,75088,73581,72099,70509,69021,67560,
  66122,64709,63321,61945,60534,59012,57633,56317,55069,53851,52662,51502,
  50357,49220,48165,47136,46115,45114,44157,43212,42302,41415,40549,39705,
  38880,38074,37286,36517,35764,35027,34306,33600,32907,32227,31559,30903,
  30257,29622,28996,28378,27767,27164,26568,25977,25392,24811,24234,23661,
  23091,22523,21958,21399,20837,20277,19719,19165,18611,18057,17503,16954,
  16400,15846,15300,14780,14313,13880,13445,12998,12569,12152,11728,11304,
  10880,10457,10039,9626,9220,8826,8445,8080,7734,7581,7711,8004,
  8557,9602,11949,14588,17921,21887,26458,31621,37371,84084,151592,239943,
  349117,479113,629932,801574,994038,1207325]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
lemma cert3 : (boxes z3 mesh u3 && decide (cost 0 u3 ≤ 897/1000)) = true := by decide +kernel

def z4 : Data := ⟨100000000,112500000,73032412,155907898,1061725,1436902,6193581972368437200000,214056474487484040000,36255037072368437200000,17782000,28493780,33541020⟩
def u4 : List ℕ := [
  248550,248430,248023,247329,246350,245090,243552,241740,239659,237315,234715,231865,
  228775,225452,221906,218146,214183,210029,205694,201191,196533,191732,186801,181755,
  176607,171372,166064,160698,155289,149949,144499,139051,133621,128223,122874,118143,
  112930,109037,105255,102991,100726,98594,96919,94620,92713,90815,88959,87268,
  85587,83917,82259,80616,78989,77417,75873,74347,72839,71157,69625,68141,
  66682,65248,63839,62442,60995,59491,58096,56797,55529,54315,53082,51877,
  50749,49627,48534,47474,46447,45450,44478,43529,42603,41700,40819,39959,
  39119,38298,37497,36714,35948,35199,34466,33748,33044,32353,31675,31009,
  30353,29709,29073,28447,27829,27218,26614,26017,25425,24838,24256,23678,
  23104,22533,21965,21402,20839,20278,19718,19160,18604,18049,17496,16944,
  16397,15848,15301,14756,14219,13678,13169,12677,12228,11801,11367,10937,
  10508,10082,9664,9254,8855,8469,8100,7750,7422,7120,7166,7460,
  8003,9007,11218,13659,16726,20369,24565,29305,34584,77517,139629,220967,
  321514,441267,580228,738397,915772,1112355]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
lemma cert4 : (boxes z4 mesh u4 && decide (cost 0 u4 ≤ 897/1000)) = true := by decide +kernel

def z5 : Data := ⟨112500000,125000000,72744070,160017143,1072848,1428361,6473704846648042260000,208598771675292420000,37014528146648042260000,18314000,30027109,35355340⟩
def u5 : List ℕ := [
  251143,251023,250613,249914,248929,247660,246111,244286,242190,239830,237210,234340,
  231227,227880,224307,220520,216527,212342,207974,203437,198743,193904,188936,183850,
  178661,173384,168034,162625,157172,151690,146291,140797,135320,129875,124479,119704,
  114443,110028,106524,103546,101136,99439,97738,95122,93185,91444,89717,87999,
  86290,84593,82909,81277,79676,78091,76522,74738,73162,71609,70079,68573,
  67092,65559,64173,62791,61343,59826,58489,57159,55872,54616,53391,52195,
  51032,49914,48824,47761,46723,45710,44723,43759,42819,41903,41008,40135,
  39283,38451,37639,36845,36068,35309,34566,33838,33124,32425,31738,31063,
  30399,29746,29102,28467,27841,27223,26611,26005,25406,24811,24221,23635,
  23053,22474,21898,21324,20755,20186,19618,19051,18487,17923,17361,16800,
  16241,15686,15130,14575,14023,13478,12939,12412,11958,11525,11094,10667,
  10240,9817,9401,8993,8597,8214,7847,7500,7176,6877,6993,7329,
  7930,9026,11426,14098,17440,21403,25965,31117,36856,83539,151096,239576,
  348961,479249,630441,802537,995536,1209438]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
lemma cert5 : (boxes z5 mesh u5 && decide (cost 0 u5 ≤ 897/1000)) = true := by decide +kernel

def z6 : Data := ⟨125000000,137500000,77678155,174388135,1063010,1494989,5803322112286419250000,220079867423715600000,39365078912286419250000,18803000,31560437,37080993⟩
def u6 : List ℕ := [
  245446,245328,244922,244230,243254,241996,240460,238650,236572,234231,231635,228789,
  225703,222385,218845,215092,211137,206992,202667,198176,193530,188743,183828,178800,
  173672,168459,163175,157836,152456,147147,141731,136320,130930,125576,120829,115587,
  112041,107777,105947,103647,101928,99615,97347,95583,93821,92065,90314,88573,
  86865,85201,83549,81910,80286,78397,76761,75145,73551,71980,70385,68909,
  67414,65943,64480,63010,61597,60158,58794,57461,56162,54917,53700,52493,
  51333,50202,49097,48020,46969,45943,44944,43968,43017,42090,41185,40302,
  39440,38599,37777,36974,36190,35422,34671,33935,33213,32506,31811,31129,
  30458,29797,29147,28505,27871,27246,26627,26015,25408,24806,24210,23617,
  23028,22442,21862,21281,20703,20127,19553,18981,18410,17841,17276,16710,
  16145,15583,15027,14478,13958,13489,13024,12556,12097,11651,11201,10755,
  10311,9873,9442,9021,8611,8218,7843,7489,7160,6858,6911,7269,
  7903,9050,11544,14319,17776,21869,26578,31896,37820,86026,155822,247260,
  360318,494998,651299,829221,1028764,1249928]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
lemma cert6 : (boxes z6 mesh u6 && decide (cost 0 u6 ≤ 897/1000)) = true := by decide +kernel

def z7 : Data := ⟨137500000,150000000,77516757,174390182,1061190,1496056,5892684393749496550000,218866979905360780000,39461580693749496550000,19256000,33093766,38729834⟩
def u7 : List ℕ := [
  246930,246811,246404,245710,244731,243470,241929,240115,238086,235738,233134,230280,
  227185,223858,220307,216543,212576,208417,204079,199573,194912,190110,185179,180133,
  174987,169755,164452,159093,153693,148361,142923,137490,132077,126699,121921,116654,
  112572,108636,106694,104338,102602,100320,98080,96295,94513,92735,90965,89203,
  87489,85806,84135,82478,80585,78911,77256,75622,74010,72386,70857,69317,
  67793,66262,64815,63411,61937,60509,59130,57795,56504,55243,53991,52788,
  51614,50467,49348,48257,47192,46154,45141,44154,43190,42251,41335,40440,
  39568,38716,37884,37070,36275,35498,34736,33991,33260,32543,31839,31147,
  30467,29797,29137,28486,27844,27209,26581,25959,25343,24732,24126,23524,
  22925,22330,21737,21149,20561,19975,19391,18808,18227,17647,17069,16495,
  15920,15346,14779,14218,13678,13198,12731,12264,11805,11359,10910,10464,
  10022,9584,9155,8735,8328,7937,7565,7214,6888,6707,6939,7359,
  8081,9367,12137,15233,19065,23584,28775,34628,41140,93992,170340,270239,
  393668,540625,711111,905126,1122669,1363742]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
lemma cert7 : (boxes z7 mesh u7 && decide (cost 0 u7 ≤ 897/1000)) = true := by decide +kernel

def z8 : Data := ⟨150000000,154250000,77206216,184645723,1086084,1495980,5821237008292712220000,207966573844573360000,40117956508292712220000,19679000,34627094,39274674⟩
def u8 : List ℕ := [
  246935,246817,246409,245712,244727,243459,241909,240083,237987,235625,233061,230190,
  227076,223728,220155,216369,212378,208195,203832,199301,194614,189785,184828,179756,
  174584,169327,163999,158616,153193,147841,142383,136930,131500,126106,121255,116051,
  112785,108615,106471,104648,102880,100060,98209,96392,94579,92805,91064,89331,
  87608,85631,83878,82141,80422,78684,77043,75386,73742,72079,70535,68996,
  67463,65971,64538,63122,61692,60246,58879,57541,56234,54957,53693,52477,
  51290,50132,49003,47902,46828,45782,44762,43768,42799,41855,40934,40036,
  39160,38306,37472,36657,35861,35082,34321,33575,32845,32128,31425,30735,
  30056,29388,28729,28080,27440,26807,26181,25561,24948,24339,23735,23134,
  22538,21945,21354,20768,20182,19597,19015,18434,17854,17276,16702,16127,
  15553,14985,14423,13915,13463,13007,12547,12082,11618,11171,10722,10274,
  9829,9390,8960,8539,8133,7742,7370,7020,6696,6401,6438,6822,
  7497,8718,11381,14387,18128,22560,27668,33443,39885,92468,168818,268989,
  392959,540730,712300,907669,1126838,1369807]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
lemma cert8 : (boxes z8 mesh u8 && decide (cost 0 u8 ≤ 897/1000)) = true := by decide +kernel

set_option maxHeartbeats 1400000 in
lemma assign0 : Assign row0 z0 := by
  refine ⟨?_,?_,?_,?_,⟨⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩⟩
  all_goals norm_num [row0, z0, coeffs, coeff, Data.geom, rn, base, Δ]

set_option maxHeartbeats 1400000 in
lemma assign1 : Assign row1 z1 := by
  refine ⟨?_,?_,?_,?_,⟨⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩⟩
  all_goals norm_num [row1, z1, coeffs, coeff, Data.geom, rn, base, Δ]

set_option maxHeartbeats 1400000 in
lemma assign2 : Assign row2 z2 := by
  refine ⟨?_,?_,?_,?_,⟨⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩⟩
  all_goals norm_num [row2, z2, coeffs, coeff, Data.geom, rn, base, Δ]

set_option maxHeartbeats 1400000 in
lemma assign3 : Assign row3 z3 := by
  refine ⟨?_,?_,?_,?_,⟨⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩⟩
  all_goals norm_num [row3, z3, coeffs, coeff, Data.geom, rn, base, Δ]

set_option maxHeartbeats 1400000 in
lemma assign4 : Assign row4 z4 := by
  refine ⟨?_,?_,?_,?_,⟨⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩⟩
  all_goals norm_num [row4, z4, coeffs, coeff, Data.geom, rn, base, Δ]

set_option maxHeartbeats 1400000 in
lemma assign5 : Assign row5 z5 := by
  refine ⟨?_,?_,?_,?_,⟨⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩⟩
  all_goals norm_num [row5, z5, coeffs, coeff, Data.geom, rn, base, Δ]

set_option maxHeartbeats 1400000 in
lemma assign6 : Assign row6 z6 := by
  refine ⟨?_,?_,?_,?_,⟨⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩⟩
  all_goals norm_num [row6, z6, coeffs, coeff, Data.geom, rn, base, Δ]

set_option maxHeartbeats 1400000 in
lemma assign7 : Assign row7 z7 := by
  refine ⟨?_,?_,?_,?_,⟨⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩⟩
  all_goals norm_num [row7, z7, coeffs, coeff, Data.geom, rn, base, Δ]

set_option maxHeartbeats 1400000 in
lemma assign8 : Assign row8 z8 := by
  refine ⟨?_,?_,?_,?_,⟨⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩⟩
  all_goals norm_num [row8, z8, coeffs, coeff, Data.geom, rn, base, Δ]

lemma task :
    (∀ R ∈ Ioc (43/50:ℝ) (22/25), ∀ β μ, eligible R β μ → ∃ r ∈ cells, inside r R β) ∧
    ∀ r ∈ cells, ∀ R β μ b : ℝ, ∀ x y κ : ℝ → ℝ,
      eligible R β μ → inside r R β → physical R β μ b x y κ →
      Result (coeffs r) R β x y κ := by
  refine ⟨beta_cover, ?_⟩
  intro r hr
  simp only [cells,List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact solve_row assign0 mesh_ok cert0
  · exact solve_row assign1 mesh_ok cert1
  · exact solve_row assign2 mesh_ok cert2
  · exact solve_row assign3 mesh_ok cert3
  · exact solve_row assign4 mesh_ok cert4
  · exact solve_row assign5 mesh_ok cert5
  · exact solve_row assign6 mesh_ok cert6
  · exact solve_row assign7 mesh_ok cert7
  · exact solve_row assign8 mesh_ok cert8

end
end MidTrace

theorem Conjectures.Tfc.RadiusTraceCertificateMiddle : (by
  classical
  exact
    let V := ℚ × ℚ × ℚ
    let M := V × V
    let Row := (ℚ × ℚ) × (ℚ × ℚ) × ((ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ))
    let cells : List Row := [
      ((43/50,22/25),(5,25/4),(211229253, -61050218, -125317589),(-118591, -1070868, 1387257)),
      ((43/50,22/25),(25/4,15/2),(217022582, -60046267, -125330675),(-51881, -1084169, 1364266)),
      ((43/50,22/25),(15/2,35/4),(227046314, -60297743, -129219133),(-7294, -1097323, 1351280)),
      ((43/50,22/25),(35/4,10),(229925036, -60014699, -130210428),(22410, -1103057, 1379217)),
      ((43/50,22/25),(10,45/4),(300614551, -73032412, -155907898),(-171951, -1061725, 1436902)),
      ((43/50,22/25),(45/4,25/2),(305408233, -72744070, -160017143),(-112624, -1072848, 1428361)),
      ((43/50,22/25),(25/2,55/4),(335617568, -77678155, -174388135),(-162000, -1063010, 1494989)),
      ((43/50,22/25),(55/4,15),(335688963, -77516757, -174390182),(-160649, -1061190, 1496056)),
      ((43/50,22/25),(15,617/40),(342967195, -77206216, -184645723),(-39109, -1086084, 1495980))]

    let p₁ : ℕ → ℝ := fun j => ([347758,-234360,-24444,113256,-72930] : List ℝ)[j]?.getD 0
    let p₂ : ℕ → ℝ := fun j => ([-931747,4047380,-5278266,3083652,-790075] : List ℝ)[j]?.getD 0
    let qVal := fun (p : ℕ → ℝ) (t : ℝ) => (∑ i ∈ Finset.range 5, p i*t^(2*i))/128000
    let a := fun (x y : ℝ) => 1/(x^2+x*y+y^2)
    let B := fun (x y : ℝ) => (x^4+x^3*y+x^2*y^2+x*y^3+y^4)*a x y
    let m := fun (x y : ℝ) => (x+y)*(1-1/(x*y)^2)*a x y
    let Δ := fun (z : M) (γ₁ γ₂ : ℝ) =>
      2*(z.1.1 : ℝ)-γ₁*(z.1.2.1 : ℝ)^2-γ₂*(z.1.2.2 : ℝ)^2
    let trace := fun (z : M) (R β c γ₁ γ₂ t x y κ : ℝ) =>
      let h := a x y
      let j := B x y - β*h
      let g₀ := (z.1.1 : ℝ)*h+(z.2.1 : ℝ)*j-κ
      let g₁ := qVal p₁ t+(z.1.2.1 : ℝ)*h+(z.2.2.1 : ℝ)*j
      let g₂ := qVal p₂ t+(z.1.2.2 : ℝ)*h+(z.2.2.2 : ℝ)*j
      (γ₁*g₁^2+γ₂*g₂^2+
        (g₀-γ₁*(z.1.2.1 : ℝ)*g₁-γ₂*(z.1.2.2 : ℝ)*g₂)^2/Δ z γ₁ γ₂)/(m x y/R-c)

    let G := fun (t b : ℝ) => Real.log ((b+t)/(b-t))/(2*Real.pi*t*b)
    let l : ℝ := (5 : ℝ)^(1/4 : ℝ)
    let eligible := fun (R β μ : ℝ) =>
      0 < μ ∧ μ^4 ≤ 35 ∧ 4*Real.pi*R^3*μ ≤ 3*(132/25) ∧ 5 ≤ β ∧ β ≤ μ^4
    let physical := fun (R β μ b : ℝ) (x y κ : ℝ → ℝ) =>
      1 ≤ b ∧ b*R ≤ 917/1000 ∧ b^3 ≤ 1+(μ-β^(1/4 : ℝ))/l ∧
      Measurable x ∧ Measurable y ∧ Measurable κ ∧
      ∀ t ∈ Set.Ioo (0 : ℝ) 1,
        l ≤ x t ∧ β^(1/4 : ℝ) ≤ y t ∧ x t ≤ (391/200 : ℝ)^2 ∧ y t ≤ (391/200 : ℝ)^2 ∧
        t^3*(x t)^5+(1-t^3)*l^5 ≤ 35*μ ∧
        t^3*(y t)^5+(1-t^3)*(β^(1/4 : ℝ))^5 ≤ 35*μ ∧
        (β+Real.sqrt 5*Real.sqrt 35)/(Real.sqrt 5+Real.sqrt 35)*G t b ≤ κ t ∧
        κ t ≤ Real.sqrt β*G t 1
    let inside := fun (row : Row) (R β : ℝ) =>
      R ∈ Set.Ioc (row.1.1 : ℝ) (row.1.2 : ℝ) ∧
      β ∈ Set.Icc (row.2.1.1 : ℝ) (row.2.1.2 : ℝ)
    let coeff := fun (v : ℤ × ℤ × ℤ) =>
      ((v.1 : ℚ) / 10000000, (v.2.1 : ℚ) / 10000000, (v.2.2 : ℚ) / 10000000)
    (∀ R ∈ Set.Ioc ((43/50) : ℝ) (22/25), ∀ β μ, eligible R β μ →
      ∃ row ∈ cells, inside row R β) ∧
    ∀ (row : Row), row ∈ cells → ∀ (R β μ b : ℝ) (x y κ : ℝ → ℝ),
      eligible R β μ → inside row R β → physical R β μ b x y κ →
      let z : M := (coeff row.2.2.1, coeff row.2.2.2)
      let f := fun t : ℝ => t^2*trace z R β (172/1000) (329/1000) (26/1000) t (x t) (y t) (κ t)
      1/100 ≤ Δ z (329/1000) (26/1000) ∧
      MeasureTheory.IntegrableOn f (Set.Ioo (0 : ℝ) 1) ∧
      (∫ t in Set.Ioo (0 : ℝ) 1, f t) ≤ (898870691/1000000000)) := by
  classical
  exact MidTrace.task
