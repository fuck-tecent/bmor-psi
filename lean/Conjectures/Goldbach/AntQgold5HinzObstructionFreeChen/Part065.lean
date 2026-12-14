import Conjectures.Goldbach.AntQgold5HinzObstructionFreeChen.Part064
import Conjectures.Goldbach.AntQgold5HinzObstructionFreeChen.Part043
import Conjectures.Goldbach.AntQgold5HinzObstructionFreeChen.Part063
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

section
namespace GoldbachDot.HinzPerronBoxCoordinates
open Complex Set
open HinzVaughan HinzDivisorMoment HinzDivisorEnergy HinzMitsuiModes HinzMitsuiAngle HinzMitsuiShifted
  HinzMitsuiUnweightedSector HinzSharpBoxBoundary HinzMitsuiSectorIdeals
open scoped Classical BigOperators

theorem mem_primeAnnulus {Y X : ℝ} (hY : 0≤Y) (hYX : Y≤X) {J : Ideal GI} :
    J∈primeAnnulus Y X ↔ J≠⊥ ∧ Prime J ∧ Y<normI J ∧ normI J≤X := by
  unfold primeAnnulus primesLE
  rw [Finset.mem_sdiff,Finset.mem_filter,Finset.mem_filter,
    mem_bounded (hY.trans hYX),mem_bounded hY]
  constructor
  · rintro ⟨⟨⟨h₀,hX⟩,hP⟩,hn⟩
    exact ⟨h₀,hP,lt_of_not_ge (fun hh=>hn ⟨⟨h₀,hh⟩,hP⟩),hX⟩
  · rintro ⟨h₀,hP,hy,hx⟩
    exact ⟨⟨⟨h₀,hx⟩,hP⟩,fun h=>not_le_of_gt hy h.1.2⟩

theorem primeAnnulus_angle {r s Y X : ℝ} (ht : r+s=1) (hn : r*s= -1) (hr : 1<r)
    (hY : 0≤Y) (hYX : Y≤X) {J : Ideal GI} (hJ : J∈primeAnnulus Y X) :
    canonicalAngle ht hn hr J∈Ico 0 1 := by
  have h₀ := ((mem_primeAnnulus hY hYX).mp hJ).1
  rw [canonicalAngle,dite_eq_left h₀]
  exact (canonical_spec ht hn hr J h₀).2.2

theorem prime_arc_log_mass {r s X Y l u : ℝ} (ht : r+s=1) (hn : r*s= -1) (hr : 1<r)
    (hY : 1≤Y) (hYX : Y≤X) (hl : 0≤l) (hlu : l≤u) (hu : u≤1)
    {w : Ideal GI→ℂ} (hw : ∀ J,‖w J‖≤1) :
    (∑ J∈primeAnnulus Y X with canonicalAngle ht hn hr J∈Ico l u,
      ‖(Real.log (normI J):ℂ)*w J‖) ≤
    (idealDensity r s*(X-Y)*(u-l)+68*Real.sqrt X)*Real.log X := by
  set S := (primeAnnulus Y X).filter (fun J=>canonicalAngle ht hn hr J∈Ico l u)
  have hY0 := zero_le_one.trans hY
  have hX := hY.trans hYX
  have hX0 := zero_le_one.trans hX
  have hS : S⊆annularArc r s Y X l u := by
    intro J hJ
    obtain ⟨hp,hangle⟩ := Finset.mem_filter.mp hJ
    obtain ⟨h₀,_,hy,hx⟩ := (mem_primeAnnulus hY0 hYX).mp hp
    rw [canonicalAngle,dite_eq_left h₀] at hangle
    have hBX := (mem_bounded hX0).mpr ⟨h₀,hx⟩
    apply Finset.mem_sdiff.mpr
    refine ⟨(mem_arc_iff ht hn hr hX0 hBX).mpr hangle,?_⟩
    intro h
    have hBY : J∈bounded Y := (Finset.mem_filter.mp (Finset.mem_sdiff.mp h).1).1
    exact (not_le_of_gt hy) ((mem_bounded hY0).mp hBY).2
  calc
    _ ≤ ∑ _J∈S,Real.log X := by
      apply Finset.sum_le_sum
      intro J hJ
      obtain ⟨h₀,_,_,h⟩ := (mem_primeAnnulus hY0 hYX).mp (Finset.mem_filter.mp hJ).1
      have h₁ := normI_ge_one h₀
      rw [norm_mul,Complex.norm_of_nonneg (Real.log_nonneg h₁)]
      exact (mul_le_of_le_one_right (Real.log_nonneg h₁) (hw _)).trans
        (Real.log_le_log (zero_lt_one.trans_le h₁) h)
    _ = (S.card:ℝ)*Real.log X := by simp [nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right ((by
        exact_mod_cast Finset.card_le_card hS : (S.card:ℝ)≤(annularArc r s Y X l u).card).trans
      (annulus_arc_card_upper ht hn hr hY hYX hl hlu hu)) (Real.log_nonneg hX)

end GoldbachDot.HinzPerronBoxCoordinates

end

section
namespace GoldbachDot.HinzFejerArcTaper
open Complex AddCircle Set
open HinzMitsuiShifted HinzMitsuiFiniteAngle
open scoped Classical
local instance : Fact (0<(1:ℝ)) := ⟨zero_lt_one⟩
abbrev T := AddCircle (1:ℝ)

noncomputable def ramp (v : ℝ) : ℝ := min 1 (max 0 v)
noncomputable def cap (l u η x : ℝ) : ℝ := ramp (min (x-l) (u-x)/η)
noncomputable def taperReal (l u η t x : ℝ) : ℂ := (cap l u η x:ℂ)*wave (-t) x

theorem cap_nonneg (l u η x : ℝ) : 0≤cap l u η x := le_min zero_le_one (le_max_left _ _)
theorem cap_le_one (l u η x : ℝ) : cap l u η x≤1 := min_le_left _ _
theorem cap_zero {l u η x : ℝ} (hη : 0<η) (hx : x≤l ∨ u≤x) : cap l u η x=0 := by
  have h : min (x-l) (u-x)≤0 := hx.elim (fun h=>(min_le_left _ _).trans (sub_nonpos.mpr h))
    (fun h=>(min_le_right _ _).trans (sub_nonpos.mpr h))
  unfold cap ramp
  rw [max_eq_left (div_nonpos_of_nonpos_of_nonneg h hη.le),min_eq_right zero_le_one]

theorem cap_eq_one {l u η x : ℝ} (hη : 0<η) (hl : l+η≤x) (hu : x≤u-η) :
    cap l u η x=1 := by
  have h : (1:ℝ)≤min (x-l) (u-x)/η := (le_div_iff₀ hη).mpr (by
    rw [one_mul]; exact le_min (by linarith) (by linarith))
  unfold cap ramp
  exact min_eq_left (h.trans (le_max_right _ _))

theorem taperReal_continuous (l u η t : ℝ) : Continuous (taperReal l u η t) := by
  unfold taperReal cap ramp wave
  fun_prop

noncomputable def taper (l u η t : ℝ) (hl : 0≤l) (hu : u≤1) (hη : 0<η) : C(T,ℂ) :=
  ⟨AddCircle.liftIco 1 0 (taperReal l u η t), AddCircle.liftIco_zero_continuous
    (by simp [taperReal,cap_zero hη (Or.inl hl),cap_zero hη (Or.inr hu)])
    (taperReal_continuous _ _ _ _).continuousOn⟩

theorem taper_coe {l u η t : ℝ} (hl : 0≤l) (hu : u≤1) (hη : 0<η)
    {x : ℝ} (hx : x∈Ico 0 1) :
    taper l u η t hl hu hη (x:T)=taperReal l u η t x := by
  change AddCircle.liftIco (1:ℝ) 0 (taperReal l u η t) (x:T) = _
  exact AddCircle.liftIco_zero_coe_apply hx

theorem taper_norm_le_one {l u η t : ℝ} (hl : 0≤l) (hu : u≤1) (hη : 0<η) (z : T) :
    ‖taper l u η t hl hu hη z‖≤1 := by
  let x := AddCircle.equivIco (1:ℝ) 0 z
  have hx : (x:ℝ)∈Ico 0 1 := by simpa using x.property
  have he : ((x:ℝ):T)=z := by exact AddCircle.coe_equivIco
  rw [←he,taper_coe hl hu hη hx,taperReal,norm_mul,Complex.norm_of_nonneg (cap_nonneg _ _ _ _),
    wave_norm,mul_one]
  exact cap_le_one _ _ _ _

theorem cap_local {l u η x y : ℝ} (hη : 0<η) :
    |cap l u η x-cap l u η y|≤|x-y|/η := by
  unfold cap ramp
  have hm := abs_min_sub_min_le_max (1:ℝ) (max 0 (min (x-l) (u-x)/η))
    1 (max 0 (min (y-l) (u-y)/η))
  simp only [sub_self,abs_zero,max_eq_right (a:=(0:ℝ)) (abs_nonneg _)] at hm
  refine hm.trans ?_
  have hk := abs_max_sub_max_le_max (0:ℝ) (min (x-l) (u-x)/η)
    0 (min (y-l) (u-y)/η)
  simp only [sub_self,abs_zero,max_eq_right (a:=(0:ℝ)) (abs_nonneg _)] at hk
  refine hk.trans ?_
  rw [←sub_div,abs_div,abs_of_pos hη]
  apply div_le_div_of_nonneg_right _ hη.le
  refine (abs_min_sub_min_le_max _ _ _ _).trans ?_
  rw [show x-l-(y-l)=x-y by ring,show u-x-(u-y)= -(x-y) by ring,abs_neg,max_self]

end GoldbachDot.HinzFejerArcTaper

end

section
namespace GoldbachDot.HinzFejerArcTaper
open Complex Set AddCircle
open HinzMitsuiShifted HinzMitsuiFiniteAngle
local instance : Fact (0<(1:ℝ)) := ⟨zero_lt_one⟩

theorem wave_chord (t x : ℝ) : ‖wave t x-1‖=2*|Real.sin (Real.pi*t*x)| := by
  let A := Real.pi*t*x
  let w := (A:ℂ)*I
  have hW : wave t x=exp w*exp w := by
    rw [←exp_add]
    unfold wave w A
    push_cast
    congr 1
    ring
  have hOne : exp w*exp (-w)=1 := by rw [←exp_add,add_neg_cancel,exp_zero]
  have hD : exp w-exp (-w) = 2*(Real.sin A:ℂ)*I := by
    unfold w
    rw [←neg_mul,exp_mul_I,exp_mul_I,Complex.cos_neg,Complex.sin_neg,←ofReal_sin]
    ring
  have hN : ‖exp w‖=1 := by simp [w,norm_exp,mul_re, ofReal_im]
  rw [hW,←hOne,←mul_sub,hD,norm_mul,hN,one_mul,norm_mul,norm_I,mul_one,norm_mul]
  rw [Complex.norm_real,Real.norm_eq_abs]; norm_num [A]

theorem wave_local (t x y : ℝ) :
    ‖wave t x-wave t y‖≤(2*Real.pi*|t|)*|x-y| := by
  have he : wave t x-wave t y=wave t y*(wave t (x-y)-1) := by
    rw [mul_sub,mul_one,←wave_add,show y+(x-y)=x by ring]
  rw [he,norm_mul,wave_norm,one_mul,wave_chord]
  have h := Real.abs_sin_le_abs (x:=Real.pi*t*(x-y))
  rw [abs_mul,abs_mul,abs_of_nonneg Real.pi_pos.le] at h
  nlinarith only [h]

theorem chord_lower {d : ℝ} (hd : |d|≤1/2) :
    4*|d|≤‖fourier (T:=1) 1 (d:T)-1‖ := by
  have hθ : |Real.pi*d|≤Real.pi/2 := by
    rw [abs_mul,abs_of_nonneg Real.pi_pos.le]
    have he := mul_le_mul_of_nonneg_left hd Real.pi_pos.le
    linarith
  have hs := Real.mul_abs_le_abs_sin hθ
  rw [abs_mul,abs_of_nonneg Real.pi_pos.le] at hs
  have he : (2/Real.pi)*(Real.pi*|d|)=2*|d| := by field_simp [Real.pi_ne_zero]
  rw [he] at hs
  have hw : fourier (T:=1) 1 (d:T)=wave 1 d := by
    rw [fourier_coe_apply,wave]
    norm_num
  rw [hw,wave_chord, mul_one]
  linarith

end GoldbachDot.HinzFejerArcTaper

end

section
namespace GoldbachDot.HinzFejerArcTaper
open Complex Set AddCircle
open HinzMitsuiShifted HinzMitsuiFiniteAngle
local instance : Fact (0<(1:ℝ)) := ⟨zero_lt_one⟩

noncomputable def taperRate (η t : ℝ) := 1/η+2*Real.pi*|t|

theorem taperReal_local {l u η t x y : ℝ} (hη : 0<η) :
    ‖taperReal l u η t x-taperReal l u η t y‖≤taperRate η t*|x-y| := by
  let A := taperReal l u η t
  let V := cap l u η
  let w := wave (-t)
  have he : A x-A y = ((V x:ℂ)-(V y:ℂ))*w x+(V y:ℂ)*(w x-w y) := by
    unfold A V w taperReal
    ring
  change ‖A x-A y‖≤_
  rw [he]
  calc
    _ ≤ ‖((V x:ℂ)-(V y:ℂ))*w x‖+‖(V y:ℂ)*(w x-w y)‖ := norm_add_le _ _
    _ ≤ |x-y|/η+(2*Real.pi*|t|)*|x-y| := by
      apply add_le_add
      · rw [norm_mul,show ‖w x‖=1 from wave_norm _ _,mul_one,←ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
        exact cap_local hη
      · rw [norm_mul,Complex.norm_of_nonneg (cap_nonneg _ _ _ _)]
        have hw := wave_local (-t) x y
        rw [abs_neg] at hw
        exact (mul_le_of_le_one_left (norm_nonneg _) (cap_le_one _ _ _ _)).trans hw
    _ = _ := by unfold taperRate; ring

theorem taper_endpoints {l u η t : ℝ} (hl : 0≤l) (hu : u≤1) (hη : 0<η) :
    taperReal l u η t 0=0 ∧ taperReal l u η t 1=0 := by
  constructor
  · simp [taperReal,cap_zero hη (Or.inl hl)]
  · simp [taperReal,cap_zero hη (Or.inr hu)]

theorem taper_circle_local {l u η t : ℝ} (hl : 0≤l) (hu : u≤1) (hη : 0<η) (x z : T) :
    ‖taper l u η t hl hu hη (x-z)-taper l u η t hl hu hη x‖≤
      (taperRate η t/4)*‖fourier (T:=1) 1 z-1‖ := by
  let a := AddCircle.equivIco (1:ℝ) 0 x
  let b := AddCircle.equivIco (1:ℝ) (-(1/2:ℝ)) z
  let U := taper l u η t hl hu hη
  let A := taperReal l u η t
  let K := taperRate η t
  let d : ℝ := b
  let v : ℝ := a
  have hx : v∈Ico 0 1 := by simpa [v,a] using a.property
  have hz : d∈Ico (-(1/2:ℝ)) (1/2) := by
    refine ⟨b.property.1,?_⟩
    have hb' := b.property.2
    change d< -(1/2:ℝ)+1 at hb'
    linarith
  have ha : (v:T)=x := AddCircle.coe_equivIco
  have hb : (d:T)=z := AddCircle.coe_equivIco
  have hc : (↑(v-d):T)=x-z := by rw [AddCircle.coe_sub,ha,hb]
  have hd : |d|≤1/2 := abs_le.mpr ⟨hz.1,hz.2.le⟩
  have hch := chord_lower hd
  rw [hb] at hch
  have hK : 0≤K := by unfold K taperRate; positivity [Real.pi_pos]
  have hU : U x=A v := by rw [←ha]; exact taper_coe hl hu hη hx
  have hEnds := taper_endpoints (t:=t) hl hu hη
  have hBound : ‖U (x-z)-U x‖≤K*|d| := by
    by_cases he₁ : v-d<0
    · have he : v-d+1∈Ico 0 1 := ⟨by linarith [hx.1,hz.2],by linarith⟩
      have he' : (↑(v-d+1):T)=x-z := (AddCircle.coe_add_period (1:ℝ) (v-d)).trans hc
      rw [hU,←he',show U (↑(v-d+1):T) = A (v-d+1) from taper_coe hl hu hη he]
      have h1 := taperReal_local (l:=l) (u:=u) (t:=t) (x:=v-d+1) (y:=1) hη
      have h0 := taperReal_local (l:=l) (u:=u) (t:=t) (x:=0) (y:=v) hη
      rw [hEnds.2,sub_zero] at h1
      rw [hEnds.1,zero_sub,norm_neg] at h0
      rw [show v-d+1-1=v-d by ring,abs_of_neg he₁] at h1
      rw [abs_of_nonpos (by linarith [hx.1] : (0:ℝ)-v≤0)] at h0
      have hd0 : 0≤d := by linarith [hx.1]
      rw [abs_of_nonneg hd0]
      exact (norm_sub_le _ _).trans (by change _≤K*d; nlinarith only [h1,h0])
    · by_cases he₂ : v-d<1
      · rw [hU,←hc,show U (↑(v-d):T)=A (v-d) from taper_coe hl hu hη ⟨le_of_not_gt he₁,he₂⟩]
        have h' := taperReal_local (l:=l) (u:=u) (t:=t) (x:=v-d) (y:=v) hη
        rw [show v-d-v= -d by ring,abs_neg] at h'
        exact h'
      · have he : v-d-1∈Ico 0 1 := ⟨by linarith,by linarith [hx.2,hz.1]⟩
        have he' : (↑(v-d-1):T)=x-z := by
          have h := AddCircle.coe_add_period (1:ℝ) (v-d-1)
          rw [show v-d-1+1=v-d by ring] at h
          exact h.symm.trans hc
        rw [hU,←he',show U (↑(v-d-1):T)=A (v-d-1) from taper_coe hl hu hη he]
        have h0 := taperReal_local (l:=l) (u:=u) (t:=t) (x:=v-d-1) (y:=0) hη
        have h1 := taperReal_local (l:=l) (u:=u) (t:=t) (x:=1) (y:=v) hη
        rw [hEnds.1,sub_zero] at h0
        rw [hEnds.2,zero_sub,norm_neg] at h1
        rw [sub_zero,abs_of_nonneg he.1] at h0
        rw [abs_of_nonneg (by linarith [hx.2] : (1:ℝ)-v≥0)] at h1
        have hd0 : d≤0 := by linarith [hx.2]
        rw [abs_of_nonpos hd0]
        exact (norm_sub_le _ _).trans (by change _≤K*(-d); nlinarith only [h0,h1])
  exact hBound.trans (by
    have h := mul_le_mul_of_nonneg_left hch (by positivity : 0≤K/4)
    change K*|d|≤K/4*_
    nlinarith only [h])

end GoldbachDot.HinzFejerArcTaper

end

section
namespace GoldbachDot.HinzFejerArcTaper
open Complex Set AddCircle
open HinzFejerKernel HinzMitsuiShifted HinzMitsuiFiniteAngle
open scoped Classical BigOperators

noncomputable def sharpTest (l u t x : ℝ) : ℂ :=
  if x∈Ico l u then wave (-t) x else 0

theorem taper_sharp_point {l u η t x : ℝ} (hl : 0≤l) (hu : u≤1) (hη : 0<η)
    (hx : x∈Ico 0 1) :
    ‖sharpTest l u t x-taper l u η t hl hu hη (x:T)‖ ≤
      if x∈Ico l (min u (l+η)) ∪ Ico (max l (u-η)) u then (1:ℝ) else 0 := by
  rw [taper_coe hl hu hη hx,taperReal]
  by_cases h : x∈Ico l u
  · rw [sharpTest,if_pos h]
    by_cases he : x∈Ico l (min u (l+η)) ∪ Ico (max l (u-η)) u
    · have hz : wave (-t) x-(cap l u η x:ℂ)*wave (-t) x =
          (1-(cap l u η x:ℂ))*wave (-t) x := by ring
      rw [if_pos he,hz,norm_mul,wave_norm,mul_one]
      rw [←ofReal_one,←ofReal_sub,Complex.norm_real,Real.norm_eq_abs,
        abs_of_nonneg (sub_nonneg.mpr (cap_le_one _ _ _ _))]
      linarith [cap_nonneg l u η x]
    · have hL : l+η≤x := by
        by_contra! hb
        exact he (Or.inl ⟨h.1, lt_min h.2 hb⟩)
      have hU : x≤u-η := by
        by_contra! hb
        exact he (Or.inr ⟨max_le h.1 hb.le,h.2⟩)
      rw [if_neg he,cap_eq_one hη hL hU]
      simp
  · rw [sharpTest,if_neg h]
    have hn : x≤l ∨ u≤x := by
      by_cases hb : x≤l
      · exact Or.inl hb
      · exact Or.inr (le_of_not_gt (fun hU=>h ⟨(lt_of_not_ge hb).le,hU⟩))
    rw [cap_zero hη hn]
    simp only [ofReal_zero,zero_mul,sub_zero,norm_zero]
    split_ifs <;> norm_num

theorem angular_sharp_sum {ι : Type*} (S : Finset ι) (w : ι→ℂ) (p : ι→ℝ) {N : ℕ}
    (hN : 0<N) {l u η t δ E M B : ℝ} (hl : 0≤l) (hu : u≤1) (hη : 0<η) (hδ : 0<δ)
    (hE : 0≤E) (hp : ∀ i∈S,p i∈Ico 0 1) (hM : (∑ i∈S,‖w i‖)≤M)
    (hmode : ∀ m : ℤ, |m|<(N:ℤ) → ‖∑ i∈S,w i*fourier (T:=1) m (p i:T)‖≤E)
    (hB : (∑ i∈S with p i∈Ico l (min u (l+η)) ∪ Ico (max l (u-η)) u,‖w i‖)≤B) :
    ‖∑ i∈S,w i*sharpTest l u t (p i)‖≤
      (N:ℝ)*E+M*((taperRate η t/4)*δ+8/((N:ℝ)*δ^2))+B := by
  let f := taper l u η t hl hu hη
  have hε : 0≤(taperRate η t/4)*δ := by unfold taperRate; positivity [Real.pi_pos]
  have hP := sum_taper_bound S w (fun i=>(p i:T)) hN f hδ zero_le_one hε hE
    (taper_norm_le_one hl hu hη) (fun x z hz => (taper_circle_local hl hu hη x z).trans
      (mul_le_mul_of_nonneg_left hz.le (by unfold taperRate; positivity [Real.pi_pos]))) hM hmode
  let G := fun i => w i*f (p i:T)
  let H := fun i => w i*(sharpTest l u t (p i)-f (p i:T))
  have he : (∑ i∈S,w i*sharpTest l u t (p i))=(∑ i∈S,G i)+(∑ i∈S,H i) := by
    rw [←Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun i _=>by unfold G H; ring)
  have hH : ‖∑ i∈S,H i‖≤B := by
    apply (norm_sum_le _ _).trans
    rw [Finset.sum_filter] at hB
    refine (Finset.sum_le_sum (fun i hi=>?_)).trans hB
    have h := taper_sharp_point (t:=t) hl hu hη (hp i hi)
    change ‖w i*(sharpTest l u t (p i)-f (p i:T))‖≤_
    rw [norm_mul]
    by_cases hb : p i∈Ico l (min u (l+η)) ∪ Ico (max l (u-η)) u
    · rw [if_pos hb] at h ⊢
      exact mul_le_of_le_one_right (norm_nonneg _) h
    · rw [if_neg hb] at h ⊢
      exact mul_nonpos_of_nonneg_of_nonpos (norm_nonneg _) h
  rw [he]
  exact (norm_add_le _ _).trans (add_le_add (by simpa [G] using hP) hH)

end GoldbachDot.HinzFejerArcTaper

end
