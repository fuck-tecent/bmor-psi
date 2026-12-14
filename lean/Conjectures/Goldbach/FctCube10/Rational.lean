import Mathlib.RingTheory.Localization.NumDen
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Conjectures.Goldbach.FctCube10.Split
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.RingTheory.Int.Basic
import Conjectures.Goldbach.FctCube10.Cubic
import Mathlib.Analysis.Normed.Group.Ultra
import Mathlib.NumberTheory.Padics.PadicIntegers
import Mathlib.Topology.Algebra.InfiniteSum.Nonarchimedean
import Mathlib.NumberTheory.Padics.ProperSpace
import Mathlib.RingTheory.Binomial
import Mathlib.Topology.Algebra.Polynomial

section
-- Cube10Fraction
namespace FctCube10.Fraction
variable {O K : Type*} [CommRing O] [IsDomain O] [IsPrincipalIdealRing O]
    [Field K] [Algebra O K] [IsFractionRing O K]
theorem reduced_pair (O : Type*) [CommRing O] [IsDomain O] [IsPrincipalIdealRing O]
    [Algebra O K] [IsFractionRing O K] (x : K) :
    ∃ A B : O, IsCoprime A B ∧ B ≠ 0 ∧ x*algebraMap O K B=algebraMap O K A := by
  refine ⟨IsFractionRing.num O x,IsFractionRing.den O x,
    (IsFractionRing.num_den_reduced O x).isCoprime,?_,?_⟩
  · exact mem_nonZeroDivisors_iff_ne_zero.mp (IsFractionRing.den O x).2
  · exact IsFractionRing.num_mul_den_eq_num_iff_eq.mpr rfl
theorem fraction_integral_square {t : O} {z : K} (h : z^2=algebraMap O K t) :
    ∃ w : O, w^2=t ∧ algebraMap O K w=z := by
  obtain ⟨A,B,hcop,hB,hz⟩ := reduced_pair O z
  have hB' : algebraMap O K B ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective O K)).mpr hB
  have hA : A^2=t*B^2 := by
    apply IsFractionRing.injective O K
    rw [map_pow,map_mul,map_pow,← hz,mul_pow,h]
  have hunit : IsUnit B := hcop.symm.pow_right.isUnit_of_dvd
    (show B ∣ A^2 by rw [hA]; exact dvd_mul_of_dvd_right (dvd_pow_self _ (by decide : 2≠0)) _)
  obtain ⟨w,hw⟩ := (show B ∣ A from hunit.dvd)
  have hw' : algebraMap O K w = z := by
    rw [hw,map_mul,mul_comm] at hz
    exact mul_left_cancel₀ hB' hz.symm
  refine ⟨w,?_,hw'⟩
  apply IsFractionRing.injective O K
  rw [map_pow,hw',h]
omit [IsPrincipalIdealRing O] in
theorem support_squarefree [DecompositionMonoid O] {A B a c d r w : O}
    (hAB : IsCoprime A B) (hd : Squarefree d) (hd0 : d≠0) (hr : r^2*d=A*B)
    (hw : w^2=d*(A^2+a*A*B+c*B^2)) : d ∣ c := by
  have hwd : d ∣ w := (hd.dvd_pow_iff_dvd (by decide : 2≠0)).mp ⟨_,hw⟩
  obtain ⟨h,hh⟩ := hwd
  have hT : d ∣ A^2+a*A*B+c*B^2 := by
    refine ⟨h^2,?_⟩
    apply mul_left_cancel₀ hd0
    rw [← hw,hh]
    ring
  have hTB : IsCoprime (A^2+a*A*B+c*B^2) B := by
    rw [show A^2+a*A*B+c*B^2=A^2+B*(a*A+c*B) by ring]
    exact hAB.pow_left.add_mul_left_left _
  have hdB : IsCoprime d B := hTB.of_isCoprime_of_dvd_left hT
  have hdA := hdB.dvd_of_dvd_mul_right (show d ∣ A*B by rw [← hr]; exact dvd_mul_left _ _)
  have hdA2 : d ∣ A^2 := hdA.trans (dvd_pow_self _ (by decide : 2≠0))
  have hda : d ∣ a*A*B := dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hdA a) _
  exact hdB.pow_right.dvd_of_dvd_mul_right ((dvd_add_right (dvd_add hdA2 hda)).mp hT)
theorem point_squareclass (a c : O) {x y : K} (hx : x≠0)
    (hy : y^2=x^3+algebraMap O K a*x^2+algebraMap O K c*x) :
    ∃ (d e : O) (r : K), Squarefree d ∧ d*e=c ∧ x=algebraMap O K d*r^2 := by
  let f := algebraMap O K
  have hf := IsFractionRing.injective O K
  obtain ⟨A,B,hAB,hB,hx'⟩ := reduced_pair O x
  have hB' : f B ≠ 0 := (map_ne_zero_iff _ hf).mpr hB
  have hA : A ≠ 0 := by
    intro h0
    rw [h0,map_zero] at hx'
    exact mul_ne_zero hx hB' hx'
  obtain ⟨r,d,hr,hd⟩ := exists_sq_mul_squarefree (A*B)
  have h0 : r^2*d≠0 := hr.symm ▸ mul_ne_zero hA hB
  have hd0 : d≠0 := right_ne_zero_of_mul h0
  have hr0 : r≠0 := by intro h; rw [h] at h0; simp at h0
  have hr' : f r ≠ 0 := (map_ne_zero_iff _ hf).mpr hr0
  have ht : (y*(f B)^2/f r)^2 = f (d*(A^2+a*A*B+c*B^2)) := by
    rw [div_pow]
    apply (div_eq_iff (pow_ne_zero 2 hr')).mpr
    calc
      _ = f ((A*B)*(A^2+a*A*B+c*B^2)) := by
        change x*f B=f A at hx'
        simp only [map_add,map_mul,map_pow,← hx']
        change y^2=x^3+f a*x^2+f c*x at hy
        linear_combination (f B)^4*hy
      _ = _ := by rw [← hr]; simp only [map_mul,map_pow]; ring
  obtain ⟨w,hw,_⟩ := fraction_integral_square ht
  obtain ⟨e,he⟩ := support_squarefree hAB hd hd0 hr hw
  refine ⟨d,e,f r/f B,hd,he.symm,?_⟩
  rw [div_pow,← mul_div_assoc]
  apply (eq_div_iff (pow_ne_zero 2 hB')).mpr
  have hs := congrArg f hr
  change x*f B=f A at hx'
  simp only [map_mul,map_pow,← hx'] at hs
  change x*(f B)^2=f d*(f r)^2
  linear_combination -hs
theorem fraction_curve_descent (a c : O) {x y : K} (hx : x≠0)
    (hy : y^2=x^3+algebraMap O K a*x^2+algebraMap O K c*x) :
    ∃ d e u v w : O, Squarefree d ∧ d*e=c ∧ IsCoprime u v ∧ v≠0 ∧ u≠0 ∧
      x=algebraMap O K d*(algebraMap O K u/algebraMap O K v)^2 ∧
      w^2=d*u^4+a*u^2*v^2+e*v^4 := by
  let f := algebraMap O K
  obtain ⟨d,e,r,hd,hde,hx'⟩ := point_squareclass a c hx hy
  obtain ⟨u,v,hp,hv,hr⟩ := reduced_pair O r
  have hv' : f v ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective O K)).mpr hv
  have hr' : r=f u/f v := (eq_div_iff hv').mpr hr
  have hu : u≠0 := by
    intro h
    rw [hr',h,map_zero,zero_div] at hx'
    exact hx (by simpa using hx')
  have hxv : x*(f v)^2=f d*(f u)^2 := by
    rw [hx',← show r*f v=f u from hr,mul_pow,mul_assoc]
  have hy' : y^2=x^3+f a*x^2+f d*f e*x := by
    rw [← hde,map_mul] at hy
    exact hy
  have ht : (y/x*f u*f v)^2=f (d*u^4+a*u^2*v^2+e*v^4) := by
    apply mul_left_cancel₀ (pow_ne_zero 2 hx)
    rw [← mul_pow,show x*(y/x*f u*f v)=y*f u*f v by field_simp]
    simp only [map_add,map_mul,map_pow]
    linear_combination (f u)^2*(f v)^2*hy'+x*(x*(f u)^2-f e*(f v)^2)*hxv
  obtain ⟨w,hw,_⟩ := fraction_integral_square ht
  exact ⟨d,e,u,v,w,hd,hde,hp,hv,hu,hx'.trans (by rw [hr']),hw⟩
end FctCube10.Fraction
end
section
-- Cube10Squareclass
namespace FctCube10
private theorem parity {u v : ℤ} (hc : IsCoprime u v) :
    (u : ZMod 32).val % 2=1 ∨ (v : ZMod 32).val % 2=1 := by
  have uu := ZMod.val_intCast (n:=32) u
  have vv := ZMod.val_intCast (n:=32) v
  change _ = u % (32:ℤ) at uu
  change _ = v % (32:ℤ) at vv
  have hh : ¬((2:ℤ) ∣ u ∧ (2:ℤ) ∣ v) := by
    rintro ⟨h1,h2⟩
    have hu := hc.isUnit_of_dvd' h1 h2
    norm_num [Int.isUnit_iff] at hu
  omega
set_option maxHeartbeats 12000000 in
private theorem local32 (a b : ZMod 32) (h : a.val % 2=1 ∨ b.val % 2=1) :
    let q := -a^4+50*a^2*b^2-125*b^4; q.val % 4 = 3 ∨ q=20 := by
  revert a b
  decide +kernel
private theorem noNegOne {u v w : ℤ} (hh : (u : ZMod 32).val % 2=1 ∨ (v : ZMod 32).val % 2=1)
    (he : w^2= -u^4+50*u^2*v^2-125*v^4) : False := by
  have h := congrArg (Int.cast : ℤ → ZMod 32) he
  push_cast at h
  have hm := local32 _ _ hh
  dsimp only at hm
  rw [← h] at hm
  exact (show ∀ z : ZMod 32, ¬ ((z^2).val % 4=3 ∨ z^2=20) by decide +kernel) _ hm
private theorem noNegFive {u v w : ℤ} (hc : IsCoprime u v)
    (he : w^2= -5*u^4+50*u^2*v^2-25*v^4) : False := by
  have h := parity hc
  have hp : ((5*v:ℤ) : ZMod 32).val % 2=1 ∨ (u : ZMod 32).val % 2=1 := by
    have hv := ZMod.val_intCast (n:=32) v
    have h5v := ZMod.val_intCast (n:=32) (5*v)
    change _ = v % (32:ℤ) at hv
    change _ = (5*v) % (32:ℤ) at h5v
    omega
  exact noNegOne (w := 5*w) hp (by linear_combination 25*he)
private theorem negImpossible {d e u v w A : ℤ}
    (hc : IsCoprime u v) (hv : v ≠ 0) (ha : A=50 ∨ A= -25) (hd : d= -1 ∨ d= -5)
    (hde : d*e=125) (he : w^2=d*u^4+A*u^2*v^2+e*v^4) : False := by
  rcases ha with rfl|rfl
  · rcases hd with rfl | rfl
    · have : e = -125 := by omega
      subst e
      exact noNegOne (w:=w) (parity hc) (by linear_combination he)
    · have : e = -25 := by omega
      subst e
      exact noNegFive (w:=w) hc (by linear_combination he)
  · have h1 : 0 < v^4 := by positivity
    have h2 : 0 ≤ u^4 := by positivity
    have h3 : 0 ≤ u^2*v^2 := by positivity
    rcases hd with rfl|rfl
    · have : e = -125 := by omega
      subst e
      linarith only [he,h1,h2,h3,sq_nonneg w]
    · have : e = -25 := by omega
      subst e
      linarith only [he,h1,h2,h3,sq_nonneg w]
theorem classifyPair {A : ℤ} {x y : ℚ} (ha : A = 50 ∨ A = -25) (hx : x ≠ 0)
    (he : y^2=x^3+(A:ℚ)*x^2+125*x) :
    (∃ r : ℚ, x=r^2) ∨ (∃ r : ℚ, x=5*r^2) := by
  have H : y^2=x^3+algebraMap ℤ ℚ A*x^2+algebraMap ℤ ℚ 125*x := by simpa using he
  obtain ⟨d,e,u,v,w,hs,hde,hc,hv,_,hex,heq⟩ := Fraction.fraction_curve_descent A 125 hx H
  have hd5 : d ∣ (5:ℤ) := hs.isRadical 3 _ (show d ∣ (5:ℤ)^3 from ⟨e, by norm_num [hde]⟩)
  have hd : d = 1 ∨ d = 5 ∨ d = -1 ∨ d = -5 := by
    have h := Int.le_of_dvd (by decide : (0:ℤ)<5) hd5
    have h' := Int.le_of_dvd (by decide : (0:ℤ)<5) (neg_dvd.mpr hd5)
    have hL : -5 ≤ d := by omega
    interval_cases d <;> first | decide | norm_num at hd5
  rcases hd with rfl|rfl|hd
  · exact Or.inl ⟨(u:ℚ)/v, by simpa using hex⟩
  · exact Or.inr ⟨(u:ℚ)/v, by simpa using hex⟩
  · exact (negImpossible hc hv ha hd hde heq).elim
theorem classify50 {x y : ℚ} (hx : x ≠ 0) (he : y^2=x^3+50*x^2+125*x) :
    (∃ r : ℚ, x=r^2) ∨ (∃ r : ℚ, x=5*r^2) :=
  classifyPair (A:=50) (y:=y) (Or.inl rfl) hx (by simpa using he)
theorem classifyN25 {x y : ℚ} (hx : x ≠ 0) (he : y^2=x^3-25*x^2+125*x) :
    (∃ r : ℚ, x=r^2) ∨ (∃ r : ℚ, x=5*r^2) :=
  classifyPair (A:= -25) (y:=y) (Or.inr rfl) hx (by simpa [sub_eq_add_neg] using he)
theorem positive50 {x y : ℚ} (hx : x ≠ 0) (he : y^2=x^3+50*x^2+125*x) : 0<x := by
  apply lt_of_le_of_ne _ hx.symm
  rcases classify50 hx he with ⟨r,hr⟩|⟨r,hr⟩ <;> rw [hr] <;> positivity
theorem positiveN25 {x y : ℚ} (hx : x ≠ 0) (he : y^2=x^3-25*x^2+125*x) : 0<x := by
  apply lt_of_le_of_ne _ hx.symm
  rcases classifyN25 hx he with ⟨r,hr⟩|⟨r,hr⟩ <;> rw [hr] <;> positivity
end FctCube10
end
section
-- Cube10QuarticElliptic
namespace FctCube10
def quinticQuot (x y : ℚ) : ℚ := x^4 - x^3*y + x^2*y^2 - x*y^3 + y^4
theorem quartic_to_elliptic {x y w : ℚ} (hn : x-y ≠ 0) (hs : x+y ≠ 0)
    (he : quinticQuot x y = 5*w^2) :
    ∃ X Y : ℚ, X ≠ 0 ∧ Y^2 = X^3+50*X^2+125*X := by
  let t := (x+y)/(x-y)
  let W := 4*w/(x-y)^2
  have hW : W^2 = 1+2*t^2+t^4/5 := by
    dsimp [W,t]
    field_simp [hn]
    unfold quinticQuot at he
    linear_combination -16*he
  refine ⟨5*t^2,25*t*W,mul_ne_zero (by norm_num) (pow_ne_zero _ (div_ne_zero hs hn)),?_⟩
  linear_combination 625*t^2*hW
theorem quartic_elliptic_counts :
    1 + (Finset.univ.filter (fun xy : ZMod 3 × ZMod 3 =>
      xy.2^2=xy.1^3+50*xy.1^2+125*xy.1)).card = 2 ∧
    1 + (Finset.univ.filter (fun xy : ZMod 11 × ZMod 11 =>
      xy.2^2=xy.1^3+50*xy.1^2+125*xy.1)).card = 16 := by decide
theorem dual_real_squareclass_pos {X Y : ℚ} (hX : X ≠ 0)
    (he : Y^2=X^3-100*X^2+2000*X) : 0<X := by
  by_contra hn
  have hxn : X < 0 := lt_of_le_of_ne (le_of_not_gt hn) hX
  have hn1 : X^3 < 0 := by
    rw [pow_succ]
    exact mul_neg_of_pos_of_neg (sq_pos_of_ne_zero hX) hxn
  nlinarith only [he,sq_nonneg Y,sq_nonneg X,hn1,hxn]
end FctCube10
end
section
-- Cube10QuarticIsogeny
namespace FctCube10
def IsoEq (A B x y : ℚ) : Prop := y^2=x^3+A*x^2+B*x
theorem iso_translate {A B X Y t : ℚ} (hX : X≠0) (he : IsoEq A B X Y)
    (h : t=B/X) : IsoEq A B t (B*Y/X^2) := by
  subst t
  unfold IsoEq at *
  field_simp [hX]
  linear_combination B^2*he
theorem lift_isogeny {A B r y : ℚ}
    (hB : B≠0) (hr : r≠0)
    (hy : IsoEq (-2*A) (A^2-4*B) (r^2) y) :
    ∃ x t : ℚ, x≠0 ∧ IsoEq A B x t ∧ t=r*x := by
  unfold IsoEq at *
  let D := y/r
  have hr2 : r^2≠0 := pow_ne_zero _ hr
  have hD : D^2=(r^2-A)^2-4*B := by
    dsimp [D]
    field_simp [hr]
    linear_combination hy
  let x := (r^2-A+D)/2
  have hx : x^2+(A-r^2)*x+B=0 := by
    dsimp [x]
    linear_combination hD/4
  have hxn : x≠0 := by intro e; simp [e,hB] at hx
  exact ⟨x,r*x,hxn,by linear_combination -x*hx,rfl⟩
def DoubleX (x y : ℚ) := (x^2-125)^2/(4*y^2)
private theorem no_y_zero {x y : ℚ} (hx : x≠0)
    (he : IsoEq 50 125 x y) : y≠0 := by
  intro hy
  unfold IsoEq at he
  have hq : x^2+50*x+125=0 := by
    have hh : x*(x^2+50*x+125)=0 := by rw [hy] at he; linear_combination -he
    exact (mul_eq_zero.mp hh).resolve_left hx
  have hsq : ((x+25)/10)^2=5 := by linear_combination hq/100
  have irr : Irrational (Real.sqrt 5) := by exact irrational_sqrt_natCast_iff.mpr (show ¬IsSquare (5:ℕ) from (show Nat.Prime 5 by decide).not_isSquare)
  have req : ((((x+25)/10 : ℚ)^2 : ℚ):ℝ) = 5 := by exact_mod_cast hsq
  have hr' : (|(((x+25)/10:ℚ):ℝ)|)^2 = 5 := by
    rw [sq_abs]
    push_cast at req ⊢
    exact req
  have habs : |(((x+25)/10:ℚ):ℝ)| = Real.sqrt 5 := by
    have e := Real.sq_sqrt (show 0 ≤ (5:ℝ) by norm_num)
    nlinarith only [hr',e,abs_nonneg (((x+25)/10:ℚ):ℝ), Real.sqrt_nonneg 5,
      mul_self_nonneg (|(((x+25)/10:ℚ):ℝ)| - Real.sqrt 5)]
  have notmem : Real.sqrt 5 ∉ Set.range Rat.cast := irr
  apply notmem
  refine ⟨|((x+25)/10:ℚ)|,?_⟩
  exact_mod_cast habs
theorem halving_square_class {X Y r : ℚ}
    (hr : r≠0) (hrX : X=r^2) (he : IsoEq 50 125 X Y)
    (classDual : ∀ x y : ℚ, x≠0 → IsoEq (-25) 125 x y →
      (∃ q : ℚ, x=q^2) ∨ (∃ q : ℚ, x=5*q^2)) :
    ∃ x y : ℚ, x≠0 ∧ IsoEq 50 125 x y ∧ X=DoubleX x y := by
  subst X
  obtain ⟨s,t,hs,ht,hrat⟩ := lift_isogeny (A:= -25) (B:=125) (by norm_num) hr
    (by convert he using 1 <;> norm_num)
  have obtainSquare : ∃ S T k : ℚ, S ≠ 0 ∧ S=k^2 ∧ IsoEq (-25) 125 S T ∧ (T/S)^2=r^2 := by
    rcases classDual s t hs ht with ⟨q,hq⟩|⟨q,hq⟩
    · refine ⟨s,t,q,hs,hq,ht,?_⟩
      rw [hrat]
      field_simp [hs]
    · have hq0 : q≠0 := by intro h; simp [h,hs] at hq
      refine ⟨125/s,125*t/s^2,5/q,div_ne_zero (by norm_num) hs,?_,iso_translate hs ht rfl,?_⟩
      · rw [hq]; field_simp [hq0]; ring
      · rw [hrat]; field_simp [hs]
  obtain ⟨S,T,k,hS,hk,hST,hRatio⟩ := obtainSquare
  have hkn : k≠0 := by intro e; simp [e,hS] at hk
  have htarg : IsoEq (-2*50) (50^2-4*125) ((2*k)^2) (8*T) := by
    unfold IsoEq at *
    rw [hk] at hST
    linear_combination 64*hST
  obtain ⟨x,y,hx,hy,er⟩ := lift_isogeny (A:=50) (B:=125) (by norm_num)
    (mul_ne_zero (by norm_num) hkn) htarg
  have hyn : y≠0 := no_y_zero hx hy
  have hz : x^2+(50-(2*k)^2)*x+125=0 := by
    apply mul_left_cancel₀ hx
    unfold IsoEq at hy
    rw [er] at hy
    linear_combination -hy
  have e : (x^2-125)^2=x^2*((((2*k)^2)-50)^2-500) := by
    linear_combination (x^2+((2*k)^2-50)*x+125)*hz
  have hfac : T^2=r^2*S^2 := by
    field_simp [hS] at hRatio
    simpa only [mul_comm] using hRatio
  rw [hk] at hfac
  have ht : (8*T)^2=((2*k)^2)*(((2*k)^2-50)^2-500) := by
    unfold IsoEq at htarg
    linear_combination htarg
  have ht' : ((2*k)^2)*((((2*k)^2)-50)^2-500-16*r^2*k^2)=0 := by
    linear_combination 64*hfac-ht
  have hdis := (mul_eq_zero.mp ht').resolve_left
    (pow_ne_zero _ (mul_ne_zero (by norm_num) hkn))
  exact ⟨x,y,hx,hy,by
    unfold DoubleX
    field_simp [hyn]
    rw [e,er]
    linear_combination -x^2*hdis⟩
end FctCube10
end
section
-- Cube10TwoAdic
namespace FctCube10
local instance : Fact (Nat.Prime 2) := ⟨by decide⟩
private theorem val_int_odd {n : ℤ} (hn : n % 2=1) : (padicValRat 2) (n:ℚ)=0 := by
  have hnd : ¬(2:ℤ)∣n := by omega
  rw [padicValRat.of_int,padicValInt.eq_zero_of_not_dvd (p:=2) hnd]
  rfl
private theorem v125 : (padicValRat 2) 125 = 0 := val_int_odd (n:=125) (by decide)
private theorem v2 : (padicValRat 2) 2 = 1 :=
  padicValRat.self (by decide : 1<2)
private theorem v50 : (padicValRat 2) 50 = 1 := by
  rw [show (50:ℚ)=2*25 by norm_num,padicValRat.mul (by norm_num) (by norm_num),v2]
  have h25 : (padicValRat 2) 25=0 := val_int_odd (n:=25) (by decide)
  rw [h25]; simp
private theorem v4 : (padicValRat 2) 4 = 2 := by
  rw [show (4:ℚ)=2^2 by norm_num,padicValRat.pow]
  change 2*(padicValRat 2) 2=2
  rw [v2]; norm_num
private theorem val_int_mod {n : ℤ} {k : ℕ}
    (hdiv : (2:ℤ)^k ∣ n) (hndiv : ¬(2:ℤ)^(k+1) ∣ n) :
    (padicValRat 2) (n:ℚ)=k := by
  have hn : n≠0 := by intro h; exact hndiv (h ▸ dvd_zero _)
  have h1 := (padicValInt_dvd_iff (p:=2) k n).mp hdiv
  have h2 := fun h : k+1≤padicValInt 2 n => hndiv ((padicValInt_dvd_iff (p:=2) (k+1) n).mpr (Or.inr h))
  rw [padicValRat.of_int]
  rcases h1 with h|h
  · exact (hn h).elim
  · have le : padicValInt 2 n ≤ k := by by_contra! H; exact h2 (by omega)
    omega
private theorem valConst {d : ℚ} (hd : d=1 ∨ d=5) : (padicValRat 2) d=0 := by
  rcases hd with rfl|rfl
  · simp
  · exact val_int_odd (n:=5) (by decide)
private theorem val_zero_numden_odd {r : ℚ} (hr : r≠0) (hV : (padicValRat 2) r=0) :
    r.num % 2=1 ∧ (r.den:ℤ) % 2=1 := by
  rw [padicValRat_def] at hV
  have he : padicValInt 2 r.num = multiplicity 2 r.den := by omega
  have hcn : Nat.Coprime r.num.natAbs r.den := r.reduced
  have hn := Rat.num_ne_zero.mpr hr
  have ha : ¬(2:ℤ)∣r.num := by
    intro h
    have hval : 1≤padicValInt 2 r.num := by
      rcases (padicValInt_dvd_iff (p:=2) 1 r.num).mp (by simpa using h) with t|t
      · exact (hn t).elim
      · exact t
    have hden : 2∣r.den := (dvd_iff_multiplicity_ne_zero r.den_ne_zero).mpr (by omega)
    exact (by decide : ¬(2:ℕ)∣1) (hcn.gcd_eq_one ▸ Nat.dvd_gcd ((Int.ofNat_dvd_left).mp h) hden)
  have hb : ¬(2:ℕ)∣r.den := by
    intro h
    have hh := one_le_multiplicity_of_dvd r.den_ne_zero h
    have hh' : padicValInt 2 r.num = 0 := padicValInt.eq_zero_of_not_dvd ha
    omega
  have hb' : ¬(2:ℤ)∣(r.den:ℤ) := by exact_mod_cast hb
  omega
private theorem val_unit_case {x : ℚ} (hx : x≠0) (hU : (padicValRat 2) x=0)
    (hc : (∃ q : ℚ, x=q^2) ∨ (∃ q : ℚ, x=5*q^2)) :
    (padicValRat 2) (x^2-125)=2 ∧ (padicValRat 2) (x^2+50*x+125)=4 := by
  have H : ∃ d : ℤ, (d=1 ∨ d=5) ∧ ∃ r : ℚ, x=(d:ℚ)*r^2 := by
    rcases hc with ⟨r,hr⟩|⟨r,hr⟩
    · exact ⟨1,Or.inl rfl,r,by simpa using hr⟩
    · exact ⟨5,Or.inr rfl,r,by simpa using hr⟩
  obtain ⟨d,hd,r,he⟩ := H
  have hr : r≠0 := by intro er; simp [er,hx] at he
  have hdn : (d:ℚ)≠0 := by rcases hd with rfl|rfl <;> norm_num
  have hV0 : (padicValRat 2) (d:ℚ)=0 := valConst (by exact_mod_cast hd)
  have hvr : (padicValRat 2) r=0 := by
    rw [he,padicValRat.mul hdn (pow_ne_zero _ hr),padicValRat.pow,hV0] at hU
    norm_num at hU
    omega
  obtain ⟨ha,hb⟩ := val_zero_numden_odd hr hvr
  let a := r.num
  let b : ℤ := r.den
  have hbn : (b:ℚ)≠0 := by dsimp [b]; exact_mod_cast r.den_ne_zero
  have hbV : (padicValRat 2) (b:ℚ)=0 := val_int_odd hb
  have xr : x=((d*a^2:ℤ):ℚ)/((b:ℚ)^2) := by
    rw [he,← r.num_div_den]
    push_cast
    field_simp
    simp [a,b]; ring
  let F := d^2*a^4-125*b^4
  let G := d^2*a^4+50*d*a^2*b^2+125*b^4
  have hF : F % 8 = 4 := by
    have hc : ∀ A B : ZMod 8, A.val % 2=1 → B.val % 2=1 →
      ((1:ZMod 8)^2*A^4-125*B^4).val=4 ∧ ((5:ZMod 8)^2*A^4-125*B^4).val=4 := by decide +kernel
    have ha' : (a:ZMod 8).val % 2=1 := by have E := ZMod.val_intCast (n:=8) a; change a % 2=1 at ha; omega
    have hb' : (b:ZMod 8).val % 2=1 := by have E := ZMod.val_intCast (n:=8) b; change b % 2=1 at hb; omega
    have e : (F:ZMod 8).val=4 := by
      rcases hd with rfl|rfl
      · simpa [F,a,b] using (hc (a:ZMod 8) b ha' hb').1
      · norm_num [F,a,b] at ⊢
        obtain h := (hc (a:ZMod 8) b ha' hb').2
        norm_num [a,b] at h
        exact h
    have ee := ZMod.val_intCast (n:=8) F
    omega
  have hG : G % 32 = 16 := by
    have hc : ∀ A B : ZMod 32, A.val % 2=1 → B.val % 2=1 →
      ((1:ZMod 32)^2*A^4+50*1*A^2*B^2+125*B^4).val=16 ∧
      ((5:ZMod 32)^2*A^4+50*5*A^2*B^2+125*B^4).val=16 := by decide +kernel
    have ha' : (a:ZMod 32).val % 2=1 := by have E := ZMod.val_intCast (n:=32) a; change a % 2=1 at ha; omega
    have hb' : (b:ZMod 32).val % 2=1 := by have E := ZMod.val_intCast (n:=32) b; change b % 2=1 at hb; omega
    have e : (G:ZMod 32).val=16 := by
      rcases hd with rfl|rfl
      · simpa [G,a,b] using (hc (a:ZMod 32) b ha' hb').1
      · norm_num [G,a,b] at ⊢
        obtain h := (hc (a:ZMod 32) b ha' hb').2
        norm_num [a,b] at h
        exact h
    have ee := ZMod.val_intCast (n:=32) G
    omega
  have EF : x^2-125=(F:ℚ)/(b:ℚ)^4 := by rw [xr]; dsimp [F]; push_cast; field_simp [hbn]
  have EG : x^2+50*x+125=(G:ℚ)/(b:ℚ)^4 := by rw [xr]; dsimp [G]; push_cast; field_simp [hbn]
  have hF0 : (F:ℚ)≠0 := by exact_mod_cast (show F≠0 by omega)
  have hG0 : (G:ℚ)≠0 := by exact_mod_cast (show G≠0 by omega)
  constructor
  · rw [EF,padicValRat.div hF0 (pow_ne_zero _ hbn),padicValRat.pow,hbV]
    have h := val_int_mod (n:=F) (k:=2) (by norm_num; omega) (by norm_num; omega)
    norm_num at h ⊢
    exact h
  · rw [EG,padicValRat.div hG0 (pow_ne_zero _ hbn),padicValRat.pow,hbV]
    have h := val_int_mod (n:=G) (k:=4) (by norm_num; omega) (by norm_num; omega)
    norm_num at h ⊢
    exact h
private theorem val_three {a b c : ℚ} (ha : a≠0)
    (h1 : (padicValRat 2) a < (padicValRat 2) b) (h2 : (padicValRat 2) a < (padicValRat 2) c) :
    (padicValRat 2) (a+b+c)=(padicValRat 2) a := by
  by_cases hz : b+c=0
  · rw [add_assoc,hz,add_zero]
  · have hh := padicValRat.lt_add_of_lt hz h1 h2
    have hn : a+(b+c) ≠ 0 := by
      intro h
      have e : a=-(b+c) := by linear_combination h
      rw [e,padicValRat.neg] at hh
      exact (lt_irrefl _ hh)
    rw [add_assoc,padicValRat.add_eq_of_lt hn ha hz hh]
theorem valuation_double {x y : ℚ} (hx : x≠0) (hy : y≠0) (he : IsoEq 50 125 x y)
    (hN : x^2-125≠0)
    (hC : (∃ q : ℚ, x=q^2) ∨ (∃ q : ℚ, x=5*q^2)) :
    (padicValRat 2) (DoubleX x y) = - |(padicValRat 2) x| - 2 := by
  have vnx : (padicValRat 2) (x^2)=2*(padicValRat 2) x := by rw [padicValRat.pow]; rfl
  have vmx : (padicValRat 2) (50*x) = 1+(padicValRat 2) x := by rw [padicValRat.mul (by norm_num) hx,v50]
  have vneg : (padicValRat 2) (-125) = 0 := by rw [padicValRat.neg,v125]
  have hQ : x^2+50*x+125 ≠ 0 := by
    intro H
    unfold IsoEq at he
    have hY : y^2=0 := by linear_combination he+x*H
    exact (pow_ne_zero _ hy) hY
  have hfac : y^2=x*(x^2+50*x+125) := by unfold IsoEq at he; linear_combination he
  have hvaly : (padicValRat 2) (y^2) = (padicValRat 2) x + (padicValRat 2) (x^2+50*x+125) := by
    rw [hfac,padicValRat.mul hx hQ]
  unfold DoubleX
  rw [padicValRat.div (pow_ne_zero _ hN) (mul_ne_zero (by norm_num) (pow_ne_zero _ hy)),
       padicValRat.pow (x^2-125),padicValRat.mul (by norm_num) (pow_ne_zero _ hy),v4,hvaly]
  rcases lt_trichotomy ((padicValRat 2) x) 0 with h|h|h
  · have VQ : (padicValRat 2) (x^2+50*x+125)=2*(padicValRat 2) x := by
      rw [← vnx]
      exact val_three (pow_ne_zero _ hx) (by rw [vnx,vmx]; omega) (by rw [vnx,v125]; omega)
    have VN : (padicValRat 2) (x^2-125)=2*(padicValRat 2) x := by
      rw [sub_eq_add_neg, ← vnx]
      exact padicValRat.add_eq_of_lt (by simpa [sub_eq_add_neg] using hN)
        (pow_ne_zero _ hx) (by norm_num) (by rw [vnx,vneg]; omega)
    rw [VQ,VN,abs_of_neg h]
    norm_num
    omega
  · obtain ⟨VN,VQ⟩ := val_unit_case hx h hC
    rw [VN,VQ,h]
    norm_num
  · have VQ : (padicValRat 2) (x^2+50*x+125)=0 := by
      rw [show x^2+50*x+125=125+x^2+50*x by ring,← v125]
      exact val_three (by norm_num) (by rw [v125,vnx]; omega) (by rw [v125,vmx]; omega)
    have VN : (padicValRat 2) (x^2-125)=0 := by
      rw [show x^2-125=(-125)+x^2 by ring, ← vneg]
      exact padicValRat.add_eq_of_lt (by convert hN using 1; ring)
        (by norm_num) (pow_ne_zero _ hx) (by rw [vnx,vneg]; omega)
    rw [VN,VQ,abs_of_pos h]
    omega
theorem rank0_elementary (classMain : ∀ x y : ℚ, x≠0 → IsoEq 50 125 x y →
    (∃ q : ℚ, x=q^2) ∨ (∃ q : ℚ, x=5*q^2))
    (classDual : ∀ x y : ℚ, x≠0 → IsoEq (-25) 125 x y →
    (∃ q : ℚ, x=q^2) ∨ (∃ q : ℚ, x=5*q^2)) :
    ∀ x y : ℚ, x≠0 → IsoEq 50 125 x y → False := by
  classical
  intro x y hx he
  let bad (n : ℕ) := ∃ x y : ℚ, x≠0 ∧ IsoEq 50 125 x y ∧ ((padicValRat 2) x).natAbs=n
  have existBad : ∃ n, bad n := ⟨((padicValRat 2) x).natAbs,x,y,hx,he,rfl⟩
  obtain ⟨a,b,ha,hb,hm⟩ := Nat.find_spec existBad
  have normalized : ∃ A B r : ℚ, r≠0 ∧ A=r^2 ∧ IsoEq 50 125 A B ∧
      ((padicValRat 2) A).natAbs=((padicValRat 2) a).natAbs := by
    rcases classMain a b ha hb with ⟨q,hq⟩|⟨q,hq⟩
    · exact ⟨a,b,q,by intro eq; simp [eq,ha] at hq,hq,hb,rfl⟩
    · have hq0 : q≠0 := by intro e; simp [e,ha] at hq
      refine ⟨125/a,125*b/a^2,5/q,div_ne_zero (by norm_num) hq0,?_,iso_translate ha hb rfl,?_⟩
      · rw [hq]; field_simp [hq0]; ring
      · rw [padicValRat.div (by norm_num) ha,v125,zero_sub,Int.natAbs_neg]
  obtain ⟨A,B,r,hr,hrA,hAB,habs⟩ := normalized
  obtain ⟨c,d,hc,hcd,hA⟩ := halving_square_class hr hrA hAB classDual
  have h0 : A ≠ 0 := by rw [hrA]; exact pow_ne_zero _ hr
  have hd : d≠0 := by
    intro e
    have hh := hA
    unfold DoubleX at hh
    simp [e] at hh
    exact h0 hh
  have hN : c^2-125≠0 := by
    intro e
    have hh := hA
    unfold DoubleX at hh
    simp [e] at hh
    exact h0 hh
  have hv := valuation_double hc hd hcd hN (classMain c d hc hcd)
  have hlt : ((padicValRat 2) c).natAbs < ((padicValRat 2) A).natAbs := by
    rw [hA,hv]
    have hneg : - |(padicValRat 2) c| - 2 < 0 := by linarith only [abs_nonneg ((padicValRat 2) c)]
    have hZ : |(padicValRat 2) c| < |- |(padicValRat 2) c| - 2| := by
      rw [abs_of_neg hneg]
      linarith
    exact_mod_cast (show (((padicValRat 2) c).natAbs:ℤ)<((- |(padicValRat 2) c| - 2).natAbs:ℤ) by simpa only [Int.natCast_natAbs] using hZ)
  have hmin : Nat.find existBad ≤ ((padicValRat 2) c).natAbs := Nat.find_min' existBad ⟨c,d,hc,hcd,rfl⟩
  omega
end FctCube10
end
section
-- Cube10TernaryExtract
namespace FctCube10
private theorem mod_three_quintic {x y z : ℤ} (hc : IsCoprime x y)
    (he : x^5+y^5=3*z^2) :
    x-y ≠ 0 ∧ ((x^4-x^3*y+x^2*y^2-x*y^3+y^4:ℤ):ZMod 3)=2 := by
  have hd : (x:ZMod 3)≠0 ∨ (y:ZMod 3)≠0 := by
    by_contra! h
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd, ZMod.intCast_zmod_eq_zero_iff_dvd] at h
    have e := hc.isUnit_of_dvd' h.1 h.2
    norm_num [Int.isUnit_iff] at e
  have eq := congrArg (Int.cast : ℤ → ZMod 3) he
  push_cast at eq
  rw [show (3:ZMod 3)=0 by decide, zero_mul] at eq
  have h := (show ∀ a b : ZMod 3, (a≠0 ∨ b≠0) → a^5+b^5=0 →
      a-b≠0 ∧ a^4-a^3*b+a^2*b^2-a*b^3+b^4=2 by decide +kernel) _ _ hd eq
  refine ⟨?_, by push_cast; exact h.2⟩
  intro e
  apply h.1
  simpa using congrArg (Int.cast : ℤ → ZMod 3) e
theorem ternary_extract {x y z : ℤ} (hc : IsCoprime x y) (hz : z ≠ 0)
    (he : x^5+y^5=3*z^2) :
    x-y ≠ 0 ∧ x+y ≠ 0 ∧ ∃ w : ℤ, x^4-x^3*y+x^2*y^2-x*y^3+y^4 = 5*w^2 := by
  let Q : ℤ := x^4-x^3*y+x^2*y^2-x*y^3+y^4
  obtain ⟨hdiff,hmod⟩ := mod_three_quintic hc he
  change (Q : ZMod 3) = 2 at hmod
  have hq3 : ¬(3:ℤ) ∣ Q := by
    intro h
    have h0 : (Q:ZMod 3)=0 := (ZMod.intCast_zmod_eq_zero_iff_dvd Q 3).mpr h
    exact (show (2:ZMod 3)≠0 by decide) (hmod.symm.trans h0)
  have hfac : Q*(x+y)=3*z^2 := by dsimp [Q]; linear_combination he
  have hs : x+y ≠ 0 := by intro h; simp [h,hz] at hfac
  have hpos : 0 < Q := by
    have hq : 16*Q = (x+y)^4+10*(x+y)^2*(x-y)^2+5*(x-y)^4 := by dsimp [Q]; ring
    have h : 0 < (x+y)^4+10*(x+y)^2*(x-y)^2+5*(x-y)^4 := by positivity
    linarith
  obtain ⟨r,d,hr,hd⟩ := exists_sq_mul_squarefree Q
  have hr0 : r ≠ 0 := by intro h; simp [h] at hr; exact hpos.ne hr
  have hdpos : 0<d := pos_of_mul_pos_right (by rw [hr]; exact hpos) (sq_nonneg r)
  have dsq : IsSquare (d * (3*(x+y))) := by
    apply IsSquare.of_mul_right (pow_ne_zero 2 hr0) _ (IsSquare.sq r)
    exact (isSquare_iff_exists_sq _).mpr ⟨3*z, by
      rw [show d * (3*(x+y)) * r^2 = 3 * ((r^2*d)*(x+y)) by ring, hr, hfac]
      ring⟩
  obtain ⟨t,ht⟩ := (isSquare_iff_exists_sq _).mp dsq
  obtain ⟨k,hk⟩ := hd.isRadical 2 t ⟨_,ht.symm⟩
  have hd3s : d ∣ 3*(x+y) := by
    refine ⟨k^2,?_⟩
    apply mul_left_cancel₀ hd.ne_zero
    rw [ht,hk]
    ring
  have hdQ : d ∣ Q := hr ▸ dvd_mul_left d (r^2)
  have hp3 : Prime (3:ℤ) := Int.prime_iff_natAbs_prime.mpr (by decide)
  have hds : d ∣ x+y :=
    (hp3.coprime_iff_not_dvd.mpr (fun h => hq3 (h.trans hdQ))).symm.dvd_of_dvd_mul_left hd3s
  have hdx : IsCoprime d x := by
    exact (hc.symm.add_mul_left_left 1 |>.of_isCoprime_of_dvd_left (by simpa [add_comm] using hds))
  have hd5 : d∣5 := by
    apply (hdx.pow_right (n:=4)).dvd_of_dvd_mul_right
    convert dvd_add hdQ (dvd_mul_of_dvd_left hds (4*x^3-3*x^2*y+2*x*y^2-y^3)) using 1
    dsimp [Q]
    ring
  have hdne : d ≠ 1 := by
    intro e
    rw [← hr,e,mul_one] at hmod
    push_cast at hmod
    exact (show ∀ a : ZMod 3, a^2≠2 by decide +kernel) r hmod
  have hdle := Int.le_of_dvd (by decide : (0:ℤ)<5) hd5
  have hde : d=5 := by
    interval_cases d <;> first | rfl | contradiction
  exact ⟨hdiff,hs,r,by change Q=5*r^2; rw [← hr,hde,mul_comm]⟩
theorem ternary_to_elliptic {x y z : ℤ} (hc : IsCoprime x y) (hz : z ≠ 0)
    (he : x^5+y^5=3*z^2) : ∃ X Y : ℚ, X ≠ 0 ∧ Y^2 = X^3+50*X^2+125*X := by
  obtain ⟨hd,hs,w,hq⟩ := ternary_extract hc hz he
  apply quartic_to_elliptic (x:=x) (y:=y) (w:=w)
  · exact_mod_cast hd
  · exact_mod_cast hs
  · unfold quinticQuot
    exact_mod_cast hq
end FctCube10
end
section
-- Cube10TernaryBridge
namespace FctCube10
def TernaryFiveThree : Prop :=
  ∀ A B C : ℤ, A ≠ 0 → B ≠ 0 → C ≠ 0 →
    IsCoprime A B → IsCoprime A C → IsCoprime B C → A^5+B^5 = 3*C^2 → False
private theorem remaining_coprime {A B C : ℤ} (hA : A ≠ 0)
    (h : IsCoprime A B) (he : A^5+B^5=3*C^2) : IsCoprime A C := by
  apply isCoprime_of_irreducible_dvd (fun h => hA h.1)
  intro p hp pA pC
  have hd : p ∣ B^5 := by
    have h₁ := dvd_mul_of_dvd_right (dvd_pow pC (by decide : 2 ≠ 0)) (3:ℤ)
    have h₂ := dvd_pow pA (by decide : 5 ≠ 0)
    convert dvd_sub h₁ h₂ using 1
    linear_combination he
  exact hp.not_isUnit (h.isUnit_of_dvd' pA (hp.prime.dvd_of_dvd_pow hd))
private theorem ternary_impl {A B C : ℤ} (hT : TernaryFiveThree)
    (hA : A ≠ 0) (hB : B ≠ 0) (hC : C ≠ 0)
    (hc : IsCoprime A B) (he : A^5+B^5=3*C^2) : False := by
  exact hT A B C hA hB hC hc (remaining_coprime hA hc he)
    (remaining_coprime hB hc.symm (by simpa only [add_comm] using he)) he
theorem sum_no3_via_ternary (hT : TernaryFiveThree) {u v z : ℤ}
    (hc : IsCoprime u v) (h3 : ¬(3:ℤ)∣v) (hu : u ≠ 0) (hv : v ≠ 0) (hz : z ≠ 0)
    (he : z^5=v*(3*u^2-v^2)) : False := by
  obtain ⟨a,b,ha,eq,prod,cop⟩ := sum_no3 hc h3 hv he
  have hb : b ≠ 0 := by intro e; simp [e,hz] at prod
  exact ternary_impl hT hb (pow_ne_zero _ ha) hu (cop.pow_left.symm)
    (by exact (show b^5+(a^2)^5=3*u^2 by linear_combination -eq))
theorem odd_no3_via_ternary (hT : TernaryFiveThree) {x y z : ℤ}
    (hx : x ≠ 0) (hz : z ≠ 0) (hc : IsCoprime x z)
    (ho : y % 2=1) (h3 : ¬(3:ℤ)∣z) (he : x^2+y^3=z^10) : False := by
  obtain ⟨u,v,hc,hu,hv,e1,e2,eq⟩ := cube_split_odd hc ho he
  obtain ⟨a,b,ha,h1,h2,cop⟩ := case1_extract hc hu hv hz h3 eq
  let C := (u+v)/2
  have hC : u+v=2*C := by dsimp [C]; omega
  have hCn : C ≠ 0 := by
    intro E
    have V : v = -u := by omega
    rw [V] at e2
    have ex : 2*x=0 := by linear_combination e1+e2
    exact hx (by omega)
  have hb : b ≠ 0 := by
    intro e
    simp [e] at h2
    nlinarith [sq_nonneg (u+v), sq_nonneg (u-v), sq_pos_of_ne_zero (show u+v≠0 by omega)]
  have hEq : b^5+(-(a^2))^5=3*C^2 := by
    have id : 4*(u^2+u*v+v^2) = 3*(u+v)^2+(u-v)^2 := by ring
    rw [h1,h2,hC] at id
    nlinarith only [id]
  exact ternary_impl hT hb (neg_ne_zero.mpr (pow_ne_zero _ ha)) hCn
    ((cop.pow_left (m := 2)).symm.of_isCoprime_of_dvd_right ⟨-1, by ring⟩) hEq
end FctCube10
end
section
-- Cube10FrontierTwo
namespace FctCube10
theorem difference_reduced_frontier (hT : TernaryFiveThree)
    (h3 : LeafCut (-(3^7))) (hE : TwistedEven) : Difference := by
  intro a b c ha hb hac hab hbc h
  by_cases hc : c=0
  · simp [hc]
  by_cases hy : b % 2=0
  · obtain ⟨u,v,huv,hu,hyv,he,h3c⟩ := cube_split_even hab hac hbc hy h
    apply hE u v c (by intro e; simp [e] at hyv; exact hb hyv)
      (by intro e; simp [e] at hyv; exact hb hyv) huv hu h3c he
  · have hbo : b % 2=1 := by omega
    by_cases Hd : (3:ℤ)∣c
    · obtain ⟨X,Y,E⟩ := odd_three_reduces_to_genus2 hc hac hbo Hd h
      exact (h3 X Y (by simpa [sub_eq_add_neg] using E)).elim
    · exact (odd_no3_via_ternary hT ha hc hac hbo Hd h).elim
theorem sum_reduced_frontier (hT : TernaryFiveThree) (h3 : LeafCut (3^7)) : Sum := by
  intro x y z hx hz hxz hxy hyz he
  exfalso
  obtain ⟨u,v,hc,hu,hv⟩ := gaussian_primitive_cube hxy hyz hxz he
  have un : u≠0 := by intro e; simp [e,hx] at hu
  have vn : v≠0 := by intro e; simp [e,hz] at hv
  by_cases h : (3:ℤ)∣v
  · obtain ⟨a,b,ha,eq,_⟩ := sum_three hc h vn hv
    have qa : (a:ℚ)≠0 := by exact_mod_cast ha
    have E : (u:ℚ)^2=(b:ℚ)^5+3^7*(a:ℚ)^10 := by exact_mod_cast eq
    apply h3 ((b:ℚ)/(a:ℚ)^2) ((u:ℚ)/(a:ℚ)^5)
    field_simp [qa]
    linear_combination E
  · exact sum_no3_via_ternary hT hc h un vn hz hv
theorem three_remaining (hT : TernaryFiveThree)
    (hN : LeafCut (-(3^7))) (hB : LeafCut (3^7)) (hE : TwistedEven) :
    ∀ a b c : ℕ, 1<a → 1<b → 1<c → a.Coprime b → a.Coprime c → b.Coprime c →
      ¬ Orient a b c := by
  intro a b c ha hb hc hab hac hbc
  exact rule_out (difference_reduced_frontier hT hN hE) (sum_reduced_frontier hT hB) ha hb hc hab hac hbc
end FctCube10
end
section
-- Cube10TwoBranches
namespace FctCube10
theorem closed_ternary_five_three : TernaryFiveThree := by
  intro x y z _ _ hz hxy _ _ he
  obtain ⟨X,Y,hX,hY⟩ := ternary_to_elliptic hxy hz he
  exact rank0_elementary (fun X Y => classify50 (x:=X) (y:=Y))
    (fun X Y h e => classifyN25 (x:=X) (y:=Y) h (by simpa [IsoEq,sub_eq_add_neg,neg_mul] using e)) X Y hX hY
theorem difference_non3_odd_closed {x y z : ℤ}
    (hx : x≠0) (hz : z≠0) (hc : IsCoprime x z)
    (ho : y % 2=1) (h3 : ¬(3:ℤ)∣z) (he : x^2+y^3=z^10) : False :=
  odd_no3_via_ternary closed_ternary_five_three hx hz hc ho h3 he
theorem sum_gaussian_non3_closed {u v z : ℤ}
    (hc : IsCoprime u v) (h3 : ¬(3:ℤ)∣v) (hu : u≠0) (hv : v≠0)
    (hz : z≠0) (he : z^5=v*(3*u^2-v^2)) : False :=
  sum_no3_via_ternary closed_ternary_five_three hc h3 hu hv hz he
theorem exact_reduction_to_three (hN : LeafCut (-(3^7))) (hB : LeafCut (3^7))
    (hE : TwistedEven) :
    ∀ a b c : ℕ, 1<a → 1<b → 1<c → a.Coprime b → a.Coprime c → b.Coprime c →
      ¬ Orient a b c :=
  three_remaining closed_ternary_five_three hN hB hE
end FctCube10
end
section
-- C10CubicFinal
namespace FctCube10
theorem even_of_y_table (h : PureCubic.TableComplete) : TwistedEven := by
  intro u v z _ hv hc hu hz he
  have h' := PureCubic.finish_even h hv hc hu hz he
  rcases h'.2 with rfl|rfl <;> decide
end FctCube10
end
section
-- Cube10ThreeFrozen
namespace FctCube10
def frozenCube10 : Prop := by
  classical
  exact
    let cut := fun (j k : ℕ) =>
      ∀ x y z : ℕ, 1 < x → 1 < y → 1 < z → Nat.Coprime x y → Nat.Coprime x z → Nat.Coprime y z →
      (x^2+y^j=z^k ∨ x^2+z^k=y^j ∨ y^j+z^k=x^2) →
      max (x^2) (max (y^j) (z^k)) ≤ 902576261010649
    cut 3 10
theorem frozen_reduced (hN : LeafCut (-(3^7))) (hP : LeafCut (3^7))
    (hE : TwistedEven) : frozenCube10 := by
  intro a b c ha hb hc hab hac hbc he
  exact (exact_reduction_to_three hN hP hE a b c ha hb hc hab hac hbc he).elim
theorem frozen_reduced_geometric (hN : LeafCut (-(3^7))) (hP : LeafCut (3^7))
    (hTable : PureCubic.TableComplete) : frozenCube10 :=
  frozen_reduced hN hP (even_of_y_table hTable)
end FctCube10
end
section
-- C10DyadicDenom
namespace FctCube10.PureCubic.Five.Dyadic
open Filter Topology
local instance : Fact (Nat.Prime 2) := ⟨by decide⟩
private theorem big (k : ℕ) (hk : 4 ≤ k) : 6*k+5 < 2^(k+1) := by
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ k hk ih => rw [pow_succ];omega
private theorem qbound {n k : ℕ} (hn : 0<n) (hk:k≤n/3) (he:¬2^(n/3-k+1)∣n) :
    ‖(2:ℚ_[2])^(n/3)/(n:ℚ_[2])‖ ≤ ((1:ℝ)/2)^k := by
  let q := (2:ℚ)^(n/3)/(n:ℚ)
  have hq : q ≠ 0 := by unfold q;positivity
  have hqc : (q : ℚ_[2]) ≠ 0 := by exact_mod_cast hq
  have ee : ((2:ℚ_[2])^(n/3)/(n:ℚ_[2])) = (q:ℚ_[2]) := by unfold q;push_cast;rfl
  have H : multiplicity 2 n ≤ n/3-k := by
    by_contra! h
    exact he ((multiplicity_dvd_iff_le (ne_of_gt hn)).mpr (by omega))
  have hv : (k:ℤ)≤padicValRat 2 q := by
    unfold q
    rw [padicValRat.div (pow_ne_zero _ (by norm_num)) (by positivity),padicValRat.pow,padicValRat.of_nat]
    have eq : padicValRat 2 (2:ℚ)=1 := padicValRat.self (by decide : 1<2)
    rw [eq,mul_one]; omega
  rw [ee]
  calc
    _ = (2:ℝ)^(-padicValRat 2 q) := by
      rw [Padic.norm_eq_zpow_neg_valuation hqc,Padic.valuation_ratCast];rfl
    _ ≤ (2:ℝ)^(-(k:ℤ)) := zpow_le_zpow_right₀ (by norm_num) (neg_le_neg hv)
    _ = _ := by rw [zpow_neg,zpow_natCast,one_div,inv_pow]
theorem quotient_decay (n : ℕ) (hn : 24≤n) :
    ‖(2:ℚ_[2])^(n/3)/(n:ℚ_[2])‖ ≤ ((1:ℝ)/2)^(n/6) := by
  apply qbound (by omega) (by omega)
  intro hd
  have h := Nat.le_of_dvd (by omega : 0<n) hd
  have hl := big (n/6) (by omega)
  have hl' : 2^(n/6+1) ≤ (2:ℕ)^(n/3-n/6+1) := Nat.pow_le_pow_right (by decide) (by omega)
  omega
theorem quotient_small (n : ℕ) (hn : 5≤n) (he:n≠8) :
    ‖(2:ℚ_[2])^(n/3)/(n:ℚ_[2])‖ ≤ 1/2 := by
  by_cases h : 24≤n
  · apply (quotient_decay n h).trans
    simpa using pow_le_pow_of_le_one (show (0:ℝ)≤1/2 by norm_num) (by norm_num)
      (show 1≤n/6 by omega)
  have hf : ¬2^(n/3-1+1)∣n := by interval_cases n <;> first | decide | omega
  simpa using qbound (k:=1) (n:=n) (by omega) (by omega) hf
theorem quotient_tendsto :
    Tendsto (fun n:ℕ => (2:ℚ_[2])^(n/3)/(n:ℚ_[2])) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have he : Tendsto (fun n : ℕ => n/6) atTop atTop := by
    refine tendsto_atTop_atTop.mpr fun b => ⟨6*b,?_⟩
    intro a ha
    omega
  have h := (tendsto_pow_atTop_nhds_zero_of_lt_one (show (0:ℝ)≤1/2 by norm_num)
    (show (1:ℝ)/2<1 by norm_num)).comp he
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
    (Eventually.of_forall fun _ => norm_nonneg _)
    (eventually_atTop.mpr ⟨24,quotient_decay⟩)
end FctCube10.PureCubic.Five.Dyadic
end
section
-- C10DyadicCoeff
namespace FctCube10.PureCubic.Five.Dyadic
open Filter Topology IsUltrametricDist Polynomial
noncomputable section
local instance : Fact (Nat.Prime 2) := ⟨by decide⟩
set_option maxHeartbeats 1500000 in
private theorem dp (x : ℚ_[2]) (n : ℕ) :
    (descPochhammer ℤ (n+1)).smeval x =
      (descPochhammer ℤ n).smeval x * (x - n) := by
  rw [descPochhammer_succ_right, smeval_mul,smeval_sub,smeval_X,smeval_natCast]
  simp
set_option maxHeartbeats 1500000 in
private theorem dc (n : ℕ) :
    Continuous (fun x : ℚ_[2] => (descPochhammer ℤ n).smeval x) := by
  induction n with
  | zero => simp [smeval_one];exact continuous_const
  | succ n ih => simp only [dp]; exact ih.mul (continuous_id.sub continuous_const)
set_option maxHeartbeats 1500000 in
private theorem norm_nat (n : ℕ) : ‖(n:ℚ_[2])‖ ≤ 1 := by
  simpa using Padic.norm_int_le_one (p:=2) (n:ℤ)
set_option maxHeartbeats 1500000 in
theorem choose_le_one {x : ℚ_[2]} (hx : ‖x‖ ≤ 1) (n : ℕ) :
    ‖Ring.choose x n‖ ≤ 1 := by
  have hc : Continuous (fun y : ℤ_[2] => Ring.choose (y:ℚ_[2]) n) := by
    simp only [Ring.choose_eq_smul,smul_eq_mul]
    exact continuous_const.mul ((dc n).comp continuous_subtype_val)
  refine PadicInt.denseRange_natCast.induction_on
    (p := fun y : ℤ_[2] => ‖Ring.choose (y:ℚ_[2]) n‖ ≤ 1)
    (⟨x,hx⟩ : ℤ_[2]) (isClosed_le hc.norm continuous_const) ?_
  intro k
  simp only [PadicInt.coe_natCast, Ring.choose_natCast]
  exact norm_nat _
set_option maxHeartbeats 1500000 in
theorem n5 : ‖(5:ℚ_[2])‖ = 1 := by
  simpa using (Padic.norm_natCast_eq_one_iff (p:=2) (n:=5)).mpr (by decide)
set_option maxHeartbeats 1500000 in
def g (n : ℕ) : ℚ_[2] := (-1)^n * ∑ k ∈ Finset.range (n/3+1),
    Ring.choose (2/5:ℚ_[2]) (n-3*k) * Ring.choose (-4/5:ℚ_[2]) k
set_option maxHeartbeats 1500000 in
theorem g_le_one (n : ℕ) : ‖g n‖ ≤ 1 := by
  have h2 : ‖(2/5:ℚ_[2])‖ ≤ 1 := by
    rw [norm_div,n5,div_one];simpa using norm_nat 2
  have h4 : ‖(-4/5:ℚ_[2])‖ ≤ 1 := by
    rw [norm_div,n5,div_one,norm_neg];simpa using norm_nat 4
  rw [g, norm_mul,norm_pow,norm_neg,norm_one,one_pow,one_mul]
  generalize Finset.range _ = s
  induction s using Finset.induction_on with
  | empty => simp
  | @insert k s h ih =>
    rw [Finset.sum_insert h]
    apply (norm_add_le_max _ _).trans
    rw [norm_mul];exact max_le ((mul_le_of_le_one_right (norm_nonneg _)
      (choose_le_one h4 _)).trans (choose_le_one h2 _)) ih
set_option maxHeartbeats 1500000 in
def C (n : ℕ) : ℚ_[2] := (2:ℚ_[2])^(n/3)/(n:ℚ_[2])*g (n-1)
set_option maxHeartbeats 1500000 in
theorem tendsto_C : Tendsto C atTop (𝓝 0) := by
  exact squeeze_zero_norm (a:=fun n : ℕ => ‖(2:ℚ_[2])^(n/3)/(n:ℚ_[2])‖)
    (by intro n;rw [C,norm_mul];exact mul_le_of_le_one_right (norm_nonneg _) (g_le_one _))
    (tendsto_zero_iff_norm_tendsto_zero.mp quotient_tendsto)
set_option maxHeartbeats 1500000 in
theorem C1 : C 1 = 1 := by norm_num [C,g,Finset.sum_range_succ]
set_option maxHeartbeats 1500000 in
theorem C2 : C 2 = -1/5 := by norm_num [C,g,Finset.sum_range_succ]
set_option maxHeartbeats 1500000 in
theorem C4 : C 4 = 46/125 := by
  norm_num [C,g,Finset.sum_range_succ,Ring.choose_eq_smul,Nat.factorial,smul_eq_mul,
    smeval_one,dp _ 2,dp _ 1,dp _ 0]
set_option maxHeartbeats 1500000 in
theorem C8 : C 8 = -66338/390625 := by
  norm_num [C,g,Finset.sum_range_succ,Ring.choose_eq_smul,Nat.factorial,smul_eq_mul,
    smeval_one,dp _ 6,dp _ 5,dp _ 4,dp _ 3,dp _ 2,dp _ 1,dp _ 0]
set_option maxHeartbeats 1500000 in
private theorem twice (n : ℕ) : ‖(2 : ℚ_[2]) * n‖ ≤ 1/2 := by
  have e : ‖(2 : ℚ_[2])‖ = 1/2 := by simpa [one_div] using Padic.norm_p (p:=2)
  rw [norm_mul]
  exact (mul_le_of_le_one_right (norm_nonneg _) (norm_nat n)).trans e.le
set_option maxHeartbeats 1500000 in
theorem C_small (n : ℕ) (h : 4≤n) : ‖C n‖ ≤ 1/2 := by
  by_cases h4 : n=4
  · rw [h4,C4,show (46:ℚ_[2])/125=2*(23:ℕ)/(5:ℚ_[2])^3 by norm_num,
      norm_div,norm_pow,n5,one_pow,div_one]; exact twice 23
  by_cases h8 : n=8
  · rw [h8,C8,show (-66338:ℚ_[2])/390625= -(2*(33169:ℕ))/(5:ℚ_[2])^8 by norm_num,
      norm_div,norm_pow,n5,one_pow,div_one,norm_neg]; exact twice 33169
  rw [C,norm_mul]
  exact (mul_le_of_le_one_right (norm_nonneg _) (g_le_one _)).trans
    (quotient_small n (by omega) h8)
end
end FctCube10.PureCubic.Five.Dyadic
end
section
-- C10DyadicSeries
namespace FctCube10.PureCubic.Five.Dyadic
open Filter Topology IsUltrametricDist
noncomputable section
local instance : Fact (Nat.Prime 2) := ⟨by decide⟩
variable {x y : ℚ_[2]}
set_option maxHeartbeats 1200000 in
theorem pow_lip (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) (n : ℕ) : ‖x^n-y^n‖ ≤ ‖x-y‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show x^(n+1)-y^(n+1)=x^n*(x-y)+(x^n-y^n)*y by ring]
    apply (norm_add_le_max _ _).trans; apply max_le <;> rw [norm_mul]
    · exact mul_le_of_le_one_left (norm_nonneg _) (by rw [norm_pow];exact pow_le_one₀ (norm_nonneg _) hx)
    · exact (mul_le_of_le_one_right (norm_nonneg _) hy).trans ih
set_option maxHeartbeats 1200000 in
def F (j : ℕ) (x : ℚ_[2]) := ∑' m : ℕ, C (3*m+j+1)*x^(3*m+j)
set_option maxHeartbeats 1200000 in
def row (x : ℚ_[2]) := (x * F 0 x, x * F 1 x)
set_option maxHeartbeats 1200000 in
def tail (j : ℕ) (x : ℚ_[2]) := ∑' m : ℕ, C (3*(m+1)+j+1)*x^(3*(m+1)+j)
set_option maxHeartbeats 1200000 in
theorem summable (hx : ‖x‖ ≤ 1) (j k : ℕ) :
    Summable (fun m:ℕ => C (3*(m+k)+j+1)*x^(3*(m+k)+j)) := by
  rw [NonarchimedeanAddGroup.summable_iff_tendsto_cofinite_zero, Nat.cofinite_eq_atTop]
  have ht : Tendsto (fun m:ℕ => 3*(m+k)+j+1) atTop atTop := by
    refine tendsto_atTop_atTop.mpr fun b => ⟨b,?_⟩; intro m hm;omega
  apply squeeze_zero_norm (a:=fun m:ℕ => ‖C (3*(m+k)+j+1)‖)
  · intro m;rw [norm_mul,norm_pow]
    exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hx)
  exact tendsto_zero_iff_norm_tendsto_zero.mp (tendsto_C.comp ht)
set_option maxHeartbeats 1200000 in
theorem F_split (hx : ‖x‖ ≤ 1) (j : ℕ) : F j x = C (j+1)*x^j + tail j x := by
  simpa only [F,tail,Nat.add_zero, Nat.mul_zero, Nat.zero_add] using (summable hx j 0).tsum_eq_zero_add
set_option maxHeartbeats 1200000 in
theorem norm_tail (hx : ‖x‖ ≤ 1) (j : ℕ) : ‖tail j x‖ ≤ 1/2 := by
  unfold tail
  apply (norm_tsum_le _).trans
  apply ciSup_le;intro m
  rw [norm_mul,norm_pow]
  exact (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hx)).trans
    (C_small _ (by omega))
set_option maxHeartbeats 1200000 in
theorem tail_lip (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) (j : ℕ) :
    ‖tail j x-tail j y‖ ≤ 1/2*‖x-y‖ := by
  unfold tail
  rw [← (summable hx j 1).tsum_sub (summable hy j 1)]
  apply (norm_tsum_le _).trans
  apply ciSup_le; intro m
  rw [← mul_sub,norm_mul]
  exact mul_le_mul (C_small _ (by omega)) (pow_lip hx hy _) (norm_nonneg _) (by norm_num)
set_option maxHeartbeats 1200000 in
theorem F0 (hx:‖x‖ ≤ 1) : F 0 x=1+tail 0 x := by
  rw [F_split hx, pow_zero,mul_one,C1]
set_option maxHeartbeats 1200000 in
theorem F1 (hx:‖x‖ ≤ 1) : F 1 x=(-1/5)*x+tail 1 x := by
  rw [F_split hx, pow_one,C2]
set_option maxHeartbeats 1200000 in
theorem norm_F0 (hx:‖x‖ ≤ 1) : ‖F 0 x‖ = 1 := by
  have h : ‖tail 0 x‖ < ‖(1:ℚ_[2])‖ := by rw [norm_one];linarith [norm_tail hx 0]
  rw [F0 hx, norm_add_eq_max_of_norm_ne_norm h.ne',max_eq_left h.le,norm_one]
set_option maxHeartbeats 1200000 in
theorem norm_F1 (hx:‖x‖ ≤ 1) : ‖F 1 x‖ ≤ 1 := by
  rw [F1 hx]
  apply (norm_add_le_max _ _).trans
  rw [norm_mul,norm_div,norm_neg,norm_one,n5,div_one,one_mul]
  exact max_le hx ((norm_tail hx 1).trans (by norm_num))
set_option maxHeartbeats 1200000 in
theorem F0_lip (hx:‖x‖ ≤ 1) (hy:‖y‖ ≤ 1) : ‖F 0 x-F 0 y‖ ≤ 1/2*‖x-y‖ := by
  rw [F0 hx,F0 hy,add_sub_add_left_eq_sub];exact tail_lip hx hy 0
set_option maxHeartbeats 1200000 in
theorem F1_iso (hx:‖x‖ ≤ 1) (hy:‖y‖ ≤ 1) : ‖F 1 x-F 1 y‖=‖x-y‖ := by
  by_cases he : x=y
  · simp [he]
  have h1 : ‖(-1/5:ℚ_[2])*(x-y)‖=‖x-y‖ := by
    rw [norm_mul,norm_div,norm_neg,norm_one,n5,div_one,one_mul]
  have h2 : ‖tail 1 x-tail 1 y‖ < ‖(-1/5:ℚ_[2])*(x-y)‖ := by
    rw [h1];linarith [tail_lip hx hy 1,norm_pos_iff.mpr (sub_ne_zero.mpr he)]
  rw [F1 hx,F1 hy,add_sub_add_comm,← mul_sub,norm_add_eq_max_of_norm_ne_norm h2.ne',
    max_eq_left h2.le,h1]
set_option maxHeartbeats 1200000 in
theorem slope_injective (hx:‖x‖ ≤ 1) (hy:‖y‖ ≤ 1) (h : F 0 x*F 1 y=F 1 x*F 0 y) :
    x=y := by
  have h' : (F 1 x-F 1 y)*F 0 y=(F 0 x-F 0 y)*F 1 y := by linear_combination -h
  have ht := congrArg norm h'
  rw [norm_mul,norm_F0 hy,mul_one,F1_iso hx hy,norm_mul] at ht
  have hu := (mul_le_of_le_one_right (norm_nonneg (F 0 x-F 0 y)) (norm_F1 hy)).trans (F0_lip hx hy)
  exact sub_eq_zero.mp (norm_eq_zero.mp (by linarith [norm_nonneg (x-y)]))
set_option maxHeartbeats 1200000 in
theorem classify (hx:‖x‖ ≤ 1) (hy:‖y‖ ≤ 1) (yn : y≠0)
    (h : (row x).1*(row y).2=(row x).2*(row y).1) : x=0 ∨ x=y := by
  by_cases xn : x=0
  · exact Or.inl xn
  right;apply slope_injective hx hy
  apply mul_left_cancel₀ (mul_ne_zero xn yn)
  simp only [row] at h
  linear_combination h
end
end FctCube10.PureCubic.Five.Dyadic
end
