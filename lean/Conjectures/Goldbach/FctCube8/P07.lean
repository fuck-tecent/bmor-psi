import Conjectures.Goldbach.FctCube8.P06
import Mathlib.Algebra.Field.ZMod
import Conjectures.Goldbach.FctCube8.P04

/- Bruin03Duo -/
section Bundled_Bruin03Duo

namespace FctCube8.Bruin03.Cross
open FctCube8.Cubic

structure Duo (R : Type) where
  a : R
  c : R

theorem Duo.ext {R : Type} {x y : Duo R} (ha : x.a=y.a) (hc : x.c=y.c) : x=y := by
  cases x; cases y; simp_all

namespace Duo
variable {R : Type} [CommRing R]

def add (X Y : Duo R) : Duo R := ⟨X.a+Y.a, X.c+Y.c⟩
def sub (X Y : Duo R) : Duo R := ⟨X.a-Y.a, X.c-Y.c⟩
def scale (r : R) (X : Duo R) : Duo R := ⟨r*X.a,r*X.c⟩
def mul (b : R) (X Y : Duo R) : Duo R :=
  ⟨X.a*Y.a-b^2*X.c*Y.c, X.a*Y.c+X.c*Y.a-b*X.c*Y.c⟩
def nrm (b : R) (X : Duo R) : R := X.a^2-b*X.a*X.c+b^2*X.c^2
def image (b : R) (p : Cubic) : Duo R := ⟨(p.a:R)-b^2*p.c,(p.b:R)-b*p.c⟩

theorem nrm_mul (b : R) (X Y : Duo R) :
    nrm b (mul b X Y) = nrm b X * nrm b Y := by
  unfold nrm mul; dsimp; ring

theorem nrm_scale (b r : R) (X : Duo R) :
    nrm b (scale r X) = r^2 * nrm b X := by
  unfold nrm scale; dsimp; ring

theorem image_add (b : R) (p q : Cubic) :
    image b (p+q) = add (image b p) (image b q) := by
  apply Duo.ext <;> simp [image,add] <;> ring

theorem image_sub (b : R) (p q : Cubic) :
    image b (p-q) = sub (image b p) (image b q) := by
  apply Duo.ext <;> simp [image,sub] <;> ring

theorem image_mul (b : R) (hb : b^3=2) (p q : Cubic) :
    image b (p*q) = mul b (image b p) (image b q) := by
  apply Duo.ext <;> simp only [image,mul,mul_a,mul_b,mul_c,Int.cast_add,Int.cast_mul,Int.cast_ofNat]
  · linear_combination (-(p.b:R)*q.c-(p.c:R)*q.b)*hb
  · linear_combination (-(p.c:R)*q.c)*hb

theorem image_scalar_mul (b : R) (p : Cubic) (y : ℤ) :
    image b (p*scalar y) = scale (y:R) (image b p) := by
  apply Duo.ext <;> simp [image,scale,scalar] <;> ring

theorem image_sqr (b : R) (hb : b^3=2) (p : Cubic) :
    image b (p^2) = mul b (image b p) (image b p) := by rw [sq,image_mul _ hb]

theorem nrm_image (b : R) (hb : b^3=2) (p : Cubic) :
    nrm b (image b p) = atRoot b (adj p) := by
  simp only [image,nrm,atRoot,adj,Int.cast_sub,Int.cast_mul,Int.cast_pow,
    Int.cast_ofNat]
  linear_combination (b*(p.c:R)^2-(p.b:R)*p.c)*hb

theorem scale_scale (b r : R) (X : Duo R) : scale b (scale r X) = scale (b*r) X := by
  apply Duo.ext <;> simp [scale,mul_assoc]

theorem crossed (b : R) (M X D : Duo R)
    (he : mul b D D=scale 36 (sub (mul b X X) (mul b M M))) :
    mul b (add (scale 6 (add X M)) D) (add (scale 6 (add X M)) D) =
    scale 12 (mul b (add (scale 6 X) D) (add X M)) := by
  have h1 := congrArg Duo.a he
  have h2 := congrArg Duo.c he
  apply Duo.ext <;> simp only [mul,add,scale,sub] at *
  · linear_combination h1
  · linear_combination h2

theorem cross_norm (b : R) (M X D : Duo R)
    (he : mul b D D=scale 36 (sub (mul b X X) (mul b M M))) :
    nrm b (add (scale 6 (add X M)) D)^2 =
    12^2 * nrm b (add (scale 6 X) D) * nrm b (add X M) := by
  rw [sq,←nrm_mul,crossed b M X D he,nrm_scale,nrm_mul,mul_assoc]

theorem scale_sqr (b r : R) (X : Duo R) :
    mul b (scale r X) (scale r X) = scale (r^2) (mul b X X) := by
  apply Duo.ext <;> simp only [mul,scale] <;> ring

theorem scale_diff (b : R) (hb : b^3=2) {X M d : Cubic} {y : ℤ}
    (h : M^2=X^2-d*(scalar y)^2)
    (D : Duo R) (hD : mul b D D = scale 36 (image b d)) :
    mul b (scale (y:R) D) (scale (y:R) D)=
      scale 36 (sub (mul b (image b X) (image b X)) (mul b (image b M) (image b M))) := by
  rw [scale_sqr,hD,←image_sqr _ hb,←image_sqr _ hb,←image_sub,h,sub_sub_cancel,
    sq (scalar y),←mul_assoc,image_scalar_mul,image_scalar_mul]
  apply Duo.ext <;> simp only [scale] <;> ring

end Duo
open Duo

variable {R : Type} [Field R]

theorem cross_image (b t : R) (hb : b^3=2) (ht : t^2=b-1) (h72 : (72:R)≠0)
    {M h d : Cubic} {x y : ℤ}
    (hd : (norm d:R)≠0) (hd' : norm (2*d) ∣ 6^5)
    (hx : IsCoprime x y) (hy : (y:R)≠0)
    (hp : M^2=(scalar x+h*scalar y)^2-d*(scalar y)^2)
    (D : Duo R) (hD : mul b D D = scale 36 (image b d))
    (L : R) (hL : nrm b (add (scale 6 (image b (scalar x+h*scalar y))) (scale (y:R) D)) = 36*L) :
    IsSquare L := by
  obtain ⟨hpair,hne⟩ := pair_lift b t hb ht hd hd' hx hy hp
  have hr := cross_norm b (image b M) (image b (scalar x+h*scalar y)) (scale (y:R) D)
      (scale_diff b hb hp D hD)
  rw [hL,←image_add,nrm_image b hb] at hr
  let P := atRoot b (adj (scalar x+h*scalar y+M))
  have h72p : IsSquare (72^2*P) := IsSquare.mul (IsSquare.sq _) hpair
  have h72p' : 72^2*P ≠ 0 := mul_ne_zero (pow_ne_zero _ h72) hne
  have hprod : IsSquare (L*(72^2*P)) := by
    apply (isSquare_iff_exists_sq _).mpr
    refine ⟨_,(hr.trans ?_).symm⟩
    unfold P; ring
  have hh := hprod.div h72p
  rw [mul_div_cancel_right₀ _ h72p'] at hh
  exact hh

end FctCube8.Bruin03.Cross

end Bundled_Bruin03Duo

/- Bruin03Delta -/
section Bundled_Bruin03Delta

namespace FctCube8.Bruin03.Cross
open FctCube8.Cubic Duo
variable {R : Type} [CommRing R]

set_option maxHeartbeats 900000 in
def delta7 (b t w : R) : Duo R :=
  ⟨(-2*b^2 - 2*b + 2*t - 2)*w,(b^2 + 2*b + t*(-4*b^2 - 6*b - 6) + 2)*w⟩

set_option maxHeartbeats 900000 in
theorem discrim7 (b t w : R) (hb : b^3=2) (ht : t^2=b-1) (hw : w^2=D7 b t) :
    mul b (delta7 b t w) (delta7 b t w) = scale 36 (image b d7) := by
  unfold D7 at hw
  apply Duo.ext <;> norm_num [mul,delta7,scale,image,d7]
  · linear_combination (-b^6 - 4*b^5 - 4*b^4 + 8*b^2 + 8*b + t^2*(-16*b^6 - 48*b^5 - 84*b^4 - 72*b^3 - 36*b^2 + 4) + t*(8*b^6 + 28*b^5 + 52*b^4 + 48*b^3 + 16*b^2 - 8*b - 8) + 4)*hw +
    (-288*b^8 - 600*b^7 - 612*b^6 + 480*b^5 + 1284*b^4 + 1272*b^3 + 300*b^2 - 168*b + t*(96*b^8 + 288*b^7 + 312*b^6 - 144*b^5 - 792*b^4 - 864*b^3 - 456*b^2 + 48) - 96)*ht +
    (-288*b^6 - 327*b^5 - 54*b^4 + 528*b^3 + 222*b^2 + t*(96*b^6 + 318*b^5 + 324*b^4 + 24*b^3 - 276*b^2 - 144*b) + 60)*hb
  · linear_combination (-b^5 - 8*b^4 - 20*b^3 - 28*b^2 - 20*b + t^2*(-16*b^5 - 48*b^4 - 84*b^3 - 88*b^2 - 60*b - 24) + t*(8*b^5 + 44*b^4 + 92*b^3 + 116*b^2 + 80*b + 32) - 8)*hw +
    (-288*b^7 - 696*b^6 - 852*b^5 + 24*b^4 + 1308*b^3 + 1920*b^2 + 1392*b + t*(96*b^7 + 288*b^6 + 312*b^5 - 48*b^4 - 648*b^3 - 912*b^2 - 720*b - 288) + 384)*ht +
    (-288*b^5 - 423*b^4 - 258*b^3 + 144*b^2 + 378*b + t*(96*b^5 + 318*b^4 + 588*b^3 + 528*b^2 + 192*b - 96) + 300)*hb

set_option maxHeartbeats 900000 in
theorem line7 (b t w x y : R) (hb : b^3=2) (ht : t^2=b-1) (hw : w^2=D7 b t) :
    nrm b (add (scale 6 (⟨x+(1 - b^2)*y,(1 - b)*y⟩ : Duo R))
      (scale y (delta7 b t w))) = 36*L7 b t w x y := by
  unfold D7 at hw
  simp only [nrm,add,scale,delta7,L7,U7,V7]
  linear_combination (y^2*(16*b^6*t^2 - 8*b^6*t + b^6 + 48*b^5*t^2 - 36*b^5*t + 6*b^5 + 84*b^4*t^2 - 72*b^4*t + 18*b^4 + 80*b^3*t^2 - 82*b^3*t + 26*b^3 + 48*b^2*t^2 - 60*b^2*t + 24*b^2 + 12*b*t^2 - 24*b*t + 12*b + 4*t^2 - 8*t + 4))*hw +
    (y^2*(-96*b^8*t + 288*b^8 - 288*b^7*t + 648*b^7 - 312*b^6*t + 732*b^6 + 96*b^5*t - 252*b^5 + 720*b^4*t - 1224*b^4 + 888*b^3*t - 1524*b^3 + 552*b^2*t - 828*b^2 + 144*b*t - 360*b + 48*t - 96))*ht +
    (x*(24*t*w*y - 6*w*y) + y^2*(-96*b^6*t + 288*b^6 - 318*b^5*t + 375*b^5 - 456*b^4*t + 156*b^4 - 312*b^3*t - 246*b^3 + 24*b^2*t*w - 30*b^2*t - 6*b^2*w - 156*b^2 - 12*b*t*w - 96*b*t + 12*b*w - 60*b - 12*t*w + 30*w - 84))*hb

set_option maxHeartbeats 900000 in
theorem int_line7 (b t w : R) (x y : ℤ) (hb : b^3=2) (ht : t^2=b-1) (hw : w^2=D7 b t) :
    nrm b (add (scale 6 (image b (scalar x+h7*scalar y)))
      (scale (y:R) (delta7 b t w))) = 36*L7 b t w (x:R) (y:R) := by
  rw [←line7 b t w _ _ hb ht hw]
  have h : image b (scalar x+h7*scalar y) =
      (⟨(x:R)+(1 - b^2)*(y:R),(1 - b)*(y:R)⟩ : Duo R) := by
    apply Duo.ext <;> simp [image,scalar,h7] <;> ring
  rw [h]

set_option maxHeartbeats 900000 in
def delta9 (b t w : R) : Duo R :=
  ⟨(2*b^2 + 2*b + t*(4*b^2 + 4*b + 6) + 6)*w,(3*b^2 + 4*b + t*(6*b^2 + 8*b + 8) + 4)*w⟩

set_option maxHeartbeats 900000 in
theorem discrim9 (b t w : R) (hb : b^3=2) (ht : t^2=b-1) (hw : w^2=D9 b t) :
    mul b (delta9 b t w) (delta9 b t w) = scale 36 (image b d9) := by
  unfold D9 at hw
  apply Duo.ext <;> norm_num [mul,delta9,scale,image,d9]
  · linear_combination (-9*b^6 - 24*b^5 - 36*b^4 - 24*b^3 + 12*b^2 + 24*b + t^2*(-36*b^6 - 96*b^5 - 144*b^4 - 96*b^3 + 48*b + 36) + t*(-36*b^6 - 96*b^5 - 144*b^4 - 96*b^3 + 24*b^2 + 72*b + 72) + 36)*hw +
    (-108*b^8 - 504*b^7 - 1440*b^6 - 2304*b^5 - 2160*b^4 - 576*b^3 + 1476*b^2 + 1800*b + t*(-216*b^8 - 1008*b^7 - 2880*b^6 - 4608*b^5 - 4608*b^4 - 2016*b^3 + 792*b^2 + 1584*b + 864) + 1296)*ht +
    (-108*b^6 - 369*b^5 - 810*b^4 - 720*b^3 - 18*b^2 + 504*b + t*(-216*b^6 - 738*b^5 - 1620*b^4 - 1440*b^3 - 324*b^2 + 504*b + 432) + 756)*hb
  · linear_combination (-9*b^5 - 12*b^4 - 12*b^3 + 36*b^2 + 48*b + t^2*(-36*b^5 - 48*b^4 - 48*b^3 + 72*b^2 + 96*b + 96) + t*(-36*b^5 - 48*b^4 - 48*b^3 + 108*b^2 + 144*b + 144) + 48)*hw +
    (-108*b^7 - 360*b^6 - 864*b^5 - 432*b^4 + 864*b^3 + 3456*b^2 + 3456*b + t*(-216*b^7 - 720*b^6 - 1728*b^5 - 1296*b^4 + 288*b^3 + 3456*b^2 + 3456*b + 2304) + 2304)*ht +
    (-108*b^5 - 225*b^4 - 414*b^3 + 432*b^2 + 954*b + t*(-216*b^5 - 450*b^4 - 828*b^3 + 432*b^2 + 1008*b + 1440) + 1548)*hb

set_option maxHeartbeats 900000 in
theorem line9 (b t w x y : R) (hb : b^3=2) (ht : t^2=b-1) (hw : w^2=D9 b t) :
    nrm b (add (scale 6 (⟨x+(b^2 - 1)*y,(b + 1)*y⟩ : Duo R))
      (scale y (delta9 b t w))) = 36*L9 b t w x y := by
  unfold D9 at hw
  simp only [nrm,add,scale,delta9,L9,U9,V9]
  linear_combination (y^2*(36*b^6*t^2 + 36*b^6*t + 9*b^6 + 72*b^5*t^2 + 72*b^5*t + 18*b^5 + 120*b^4*t^2 + 120*b^4*t + 30*b^4 + 60*b^3*t^2 + 42*b^3*t + 6*b^3 + 48*b^2*t^2 + 48*b^2*t + 12*b^2 + 36*t^2 + 72*t + 36))*hw +
    (y^2*(216*b^8*t + 108*b^8 + 864*b^7*t + 432*b^7 + 2448*b^6*t + 1224*b^6 + 3528*b^5*t + 1656*b^5 + 3888*b^4*t + 1728*b^4 + 2016*b^3*t + 576*b^3 + 1368*b^2*t + 900*b^2 + 432*b*t + 648*b + 864*t + 1296))*ht +
    (x*(-36*t*w*y - 18*w*y) + y^2*(216*b^6*t + 108*b^6 + 594*b^5*t + 297*b^5 + 1368*b^4*t + 684*b^4 + 900*b^3*t + 342*b^3 + 36*b^2*t*w + 666*b^2*t + 18*b^2*w + 252*b^2 + 144*b*t*w - 108*b*t + 72*b*w - 180*b + 180*t*w + 648*t + 90*w + 900))*hb

set_option maxHeartbeats 900000 in
theorem int_line9 (b t w : R) (x y : ℤ) (hb : b^3=2) (ht : t^2=b-1) (hw : w^2=D9 b t) :
    nrm b (add (scale 6 (image b (scalar x+h9*scalar y)))
      (scale (y:R) (delta9 b t w))) = 36*L9 b t w (x:R) (y:R) := by
  rw [←line9 b t w _ _ hb ht hw]
  have h : image b (scalar x+h9*scalar y) =
      (⟨(x:R)+(b^2 - 1)*(y:R),(b + 1)*(y:R)⟩ : Duo R) := by
    apply Duo.ext <;> simp [image,scalar,h9] <;> ring
  rw [h]
end FctCube8.Bruin03.Cross

end Bundled_Bruin03Delta

/- Bruin03Lift -/
section Bundled_Bruin03Lift

namespace FctCube8.Bruin03.Cross
open FctCube8.Cubic

variable {R : Type} [Field R]

theorem cross7 (b t w : R) (hb : b^3=2) (ht : t^2=b-1) (hw : w^2=D7 b t)
    (h72 : (72:R)≠0) (h108 : (108:R)≠0)
    {x y : ℤ} {p : Cubic} (hx : IsCoprime x y) (hp : T7 x y=p^2) :
    IsSquare (L7 b t w (x:R) (y:R)) := by
  by_cases hy : (y:R)=0
  · simpa [L7,U7,V7,hy] using (IsSquare.sq (x:R))
  · exact cross_image b t hb ht h72 (by rw [norm_d7,Int.cast_ofNat];exact h108)
      support_d7 hx hy (m7_sq hp) (delta7 b t w) (discrim7 b t w hb ht hw)
      _ (int_line7 b t w x y hb ht hw)

theorem cross9 (b t w : R) (hb : b^3=2) (ht : t^2=b-1) (hw : w^2=D9 b t)
    (h72 : (72:R)≠0) (h972 : (972:R)≠0)
    {x y : ℤ} {p : Cubic} (hx : IsCoprime x y) (h3 : ¬(3:ℤ)∣y)
    (hp : T9 x y=p^2) :
    IsSquare (L9 b t w (3*(x:R)) (y:R)) := by
  by_cases hy : (y:R)=0
  · simpa [L9,U9,V9,hy] using (IsSquare.sq (3*(x:R)))
  · have p3 : Prime (3:ℤ) := by decide
    have hxy := ((p3.irreducible.isCoprime_or_dvd y).resolve_right h3).mul_left hx
    have h := cross_image b t hb ht h72 (by rw [norm_d9,Int.cast_ofNat];exact h972)
      support_d9 hxy hy (m9_sq hp) (delta9 b t w) (discrim9 b t w hb ht hw)
      _ (int_line9 b t w (3*x) y hb ht hw)
    simpa only [Int.cast_mul,Int.cast_ofNat] using h

theorem lift7 (b t w : R) (hb : b^3=2) (ht : t^2=b-1) (hw : w^2=D7 b t)
    (h72 : (72:R)≠0) (h108 : (108:R)≠0)
    {x y : ℤ} {p : Cubic} (hx : IsCoprime x y) (hp : T7 x y=p^2) :
    IsSquare (Cover7 b t w (x:R) (y:R)) := by
  unfold Cover7
  rw [naturalSquare7 b hb hp]
  exact (IsSquare.sq _).mul (cross7 b t w hb ht hw h72 h108 hx hp)

theorem lift9 (b t w : R) (hb : b^3=2) (ht : t^2=b-1) (hw : w^2=D9 b t)
    (h72 : (72:R)≠0) (h972 : (972:R)≠0)
    {x y : ℤ} {p : Cubic} (hx : IsCoprime x y) (h3 : ¬(3:ℤ)∣y)
    (hp : T9 x y=p^2) :
    IsSquare (Cover9 b t w (3*(x:R)) (y:R)) := by
  unfold Cover9
  rw [naturalSquare9 b hb hp]
  exact (IsSquare.sq _).mul (cross9 b t w hb ht hw h72 h972 hx h3 hp)

theorem lift7_zero [CharZero R] (b t w : R) (hb : b^3=2) (ht : t^2=b-1) (hw : w^2=D7 b t)
    {x y : ℤ} {p : Cubic} (hx : IsCoprime x y) (hp : T7 x y=p^2) :
    IsSquare (Cover7 b t w (x:R) (y:R)) :=
  lift7 b t w hb ht hw (by norm_num) (by norm_num) hx hp

theorem lift9_zero [CharZero R] (b t w : R) (hb : b^3=2) (ht : t^2=b-1) (hw : w^2=D9 b t)
    {x y : ℤ} {p : Cubic} (hx : IsCoprime x y) (h3 : ¬(3:ℤ)∣y)
    (hp : T9 x y=p^2) :
    IsSquare (Cover9 b t w (3*(x:R)) (y:R)) :=
  lift9 b t w hb ht hw (by norm_num) (by norm_num) hx h3 hp

end FctCube8.Bruin03.Cross

end Bundled_Bruin03Lift

/- Bruin03Local31 -/
section Bundled_Bruin03Local31

namespace FctCube8.Bruin03.Cross
open FctCube8.Cubic

namespace Sieve31

abbrev F := ZMod 31
local instance : Fact (Nat.Prime 31) := ⟨by decide⟩

def mark (a : F) : Prop := a^16=a
instance (a : F) : Decidable (mark a) := inferInstanceAs (Decidable (a^16=a))

theorem square_mark {a : F} (ha : IsSquare a) : mark a := by
  obtain ⟨s,rfl⟩ := ha
  have h : ∀ u : F, mark (u*u) := by decide +kernel
  exact h _

theorem normalise (Q : F → F → F)
    (he : ∀ r v : F, Q (r*v) v=Q r 1*v^2)
    {x y : F} (hy : y≠0) (hx : IsSquare (Q x y)) : mark (Q (x/y) 1) := by
  have hj := he (x/y) y
  rw [div_mul_cancel₀ _ hy] at hj
  rw [hj] at hx
  have h := hx.div (IsSquare.sq y)
  rw [mul_div_cancel_right₀ _ (pow_ne_zero 2 hy)] at h
  exact square_mark h

set_option maxHeartbeats 800000 in
theorem list7 : ∀ X : F,
    mark (Q7 4 X 1) → mark (Q7 7 X 1) → mark (Q7 20 X 1) →
    mark (L7 20 9 12 X 1) → X=16 := by decide +kernel

set_option maxHeartbeats 800000 in
theorem list9 : ∀ X : F,
    mark (Q9 4 X 1) → mark (Q9 7 X 1) → mark (Q9 20 X 1) →
    mark (L9 20 9 13 X 1) → X=20 := by decide +kernel

set_option maxHeartbeats 800000 in
theorem local7 {x y : ℤ} {p : Cubic} (hx : IsCoprime x y) (hp : T7 x y=p^2) :
    (31:ℤ) ∣ y ∨ (31:ℤ) ∣ (2*x-y) := by
  by_cases hy : (y:F)=0
  · exact Or.inl ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hy)
  have h (b : F) (hb : b^3=2) : mark (Q7 b ((x:F)/y) 1) := by
    refine normalise (Q7 b) (by intros;unfold Q7;ring) hy ?_
    rw [naturalSquare7 _ hb hp]
    exact IsSquare.sq _
  have hl := cross7 (20:F) 9 12 (by decide) (by decide) (by decide) (by decide)
    (by decide) hx hp
  have hl' := normalise (L7 20 9 12) (by intros;unfold L7 U7 V7;ring) hy hl
  have hh := list7 _ (h 4 (by decide)) (h 7 (by decide)) (h 20 (by decide)) hl'
  have hm := (div_eq_iff hy).mp hh
  right
  change (↑(31:ℕ):ℤ) ∣ _
  rw [←ZMod.intCast_zmod_eq_zero_iff_dvd,Int.cast_sub,Int.cast_mul,Int.cast_ofNat,hm,
    ←mul_assoc,show (2:F)*16=1 by decide,one_mul,sub_self]

set_option maxHeartbeats 800000 in
theorem local9 {x y : ℤ} {p : Cubic} (hx : IsCoprime x y) (h3 : ¬(3:ℤ)∣y)
    (hp : T9 x y=p^2) : (31:ℤ) ∣ y ∨ (31:ℤ) ∣ (2*x-3*y) := by
  by_cases hy : (y:F)=0
  · exact Or.inl ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hy)
  have h (b : F) (hb : b^3=2) : mark (Q9 b (3*(x:F)/y) 1) := by
    refine normalise (Q9 b) (by intros;unfold Q9;ring) hy ?_
    rw [naturalSquare9 _ hb hp]
    exact IsSquare.sq _
  have hl := cross9 (20:F) 9 13 (by decide) (by decide) (by decide) (by decide)
    (by decide) hx h3 hp
  have hl' := normalise (L9 20 9 13) (by intros;unfold L9 U9 V9;ring) hy hl
  have hh := list9 _ (h 4 (by decide)) (h 7 (by decide)) (h 20 (by decide)) hl'
  have hm := (div_eq_iff hy).mp hh
  have he : 2*(x:F) = 3*(y:F) := by
    calc
      _ = 11*(3*(x:F)) := by rw [←mul_assoc,show (11:F)*3=2 by decide]
      _ = _ := by rw [hm,←mul_assoc,show (11:F)*20=3 by decide]
  right
  change (↑(31:ℕ):ℤ) ∣ _
  rw [←ZMod.intCast_zmod_eq_zero_iff_dvd,Int.cast_sub,Int.cast_mul,Int.cast_mul,
    Int.cast_ofNat,Int.cast_ofNat,he,sub_self]

end Sieve31
end FctCube8.Bruin03.Cross

end Bundled_Bruin03Local31

/- Bruin03Discs -/
section Bundled_Bruin03Discs

namespace FctCube8.Bruin03.Cross
open FctCube8.Cubic FctCube8.Cert

def Lifted7 (x y : ℤ) : Prop :=
  ∀ (R : Type) [Field R] [CharZero R] (b t w : R), b^3=2 → t^2=b-1 → w^2=D7 b t →
    IsSquare (Q7 b (x:R) (y:R)) ∧ IsSquare (L7 b t w (x:R) (y:R)) ∧
    IsSquare (Cover7 b t w (x:R) (y:R))

def Lifted9 (x y : ℤ) : Prop :=
  ∀ (R : Type) [Field R] [CharZero R] (b t w : R), b^3=2 → t^2=b-1 → w^2=D9 b t →
    IsSquare (Q9 b (3*(x:R)) (y:R)) ∧ IsSquare (L9 b t w (3*(x:R)) (y:R)) ∧
    IsSquare (Cover9 b t w (3*(x:R)) (y:R))

theorem all_lifts7 {x y : ℤ} {p : Cubic} (hx : IsCoprime x y) (hp : T7 x y=p^2) :
    Lifted7 x y := by
  intro R _ _ b t w hb ht hw
  refine ⟨?_,cross7 b t w hb ht hw (by norm_num) (by norm_num) hx hp,
    lift7_zero b t w hb ht hw hx hp⟩
  rw [naturalSquare7 _ hb hp]
  exact IsSquare.sq _

theorem all_lifts9 {x y : ℤ} {p : Cubic} (hx : IsCoprime x y) (h3 : ¬(3:ℤ)∣y)
    (hp : T9 x y=p^2) : Lifted9 x y := by
  intro R _ _ b t w hb ht hw
  refine ⟨?_,cross9 b t w hb ht hw (by norm_num) (by norm_num) hx h3 hp,
    lift9_zero b t w hb ht hw hx h3 hp⟩
  rw [naturalSquare9 _ hb hp]
  exact IsSquare.sq _

def Disc7 : Prop :=
  ∀ x y : ℤ, IsCoprime x y → Lifted7 x y →
   ((31:ℤ) ∣ y → y=0) ∧ ((31:ℤ) ∣ (2*x-y) → 2*x=y)

def Disc9 : Prop :=
  ∀ x y : ℤ, IsCoprime x y → Lifted9 x y →
   ((31:ℤ) ∣ y → y=0) ∧ ((31:ℤ) ∣ (2*x-3*y) → 2*x=3*y)

theorem empty7_discs (e7 : Disc7) {a b z : ℤ}
    (hab : IsCoprime a b) (ha2 : IsCoprime a 2) (hz : 1<z)
    (h : Branch7 a b z) : False := by
  obtain ⟨s,t,p,rfl,rfl,he,_,hp⟩ := square7 (by omega) hab ha2 h
  obtain ⟨hcp,_,h3⟩ := primitive7_conditions hab ha2
  obtain ⟨hi,hf⟩ := e7 s t hcp (all_lifts7 hcp hp)
  rcases Sieve31.local7 hcp hp with h|h
  · have ht := hi h
    subst t
    have hu := Int.isUnit_iff.mp (hcp.isUnit_of_dvd' (dvd_refl _) (dvd_zero _))
    rcases hu with rfl|rfl <;> norm_num [C7,Sextic.ev] at he <;> omega
  · exact h3 ⟨s,by have hs := hf h; omega⟩

theorem fixed9_discs (e9 : Disc9) {a b z : ℤ}
    (hab : IsCoprime a b) (ha2 : IsCoprime a 2) (hz : 1<z)
    (h : Branch9 a b z) : a= -237 ∧ b=203 ∧ z=43 := by
  obtain ⟨s,t,p,rfl,rfl,he,_,hp⟩ := square9 (by omega) hab ha2 h
  obtain ⟨hcp,_,h3⟩ := primitive9_conditions hab ha2
  obtain ⟨hi,hf⟩ := e9 s t hcp (all_lifts9 hcp h3 hp)
  have hs : 2*s=3*t := by
    rcases Sieve31.local9 hcp h3 hp with h|h
    · exact (h3 (by rw [hi h];exact dvd_zero _)).elim
    · exact hf h
  have hu := Int.isUnit_iff.mp (hcp.isUnit_of_dvd' (show s-t ∣ s from ⟨3,by omega⟩)
    (show s-t ∣ t from ⟨2,by omega⟩))
  rcases (show (s=3 ∧ t=2) ∨ (s= -3 ∧ t= -2) by omega) with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
    norm_num [A9z,B9z,H9] at he ⊢ <;>
    nlinarith only [he,hz]

theorem cube_pair_discs (e7 : Disc7) (e9 : Disc9)
    {a b z : ℤ} (hab : IsCoprime a b) (ha2 : IsCoprime a 2)
    (hz : 1<z) (hv : -2*(a*b) ≠ 0) (he : a^3+2*b^3=z^4) :
    a= -237 ∧ b=203 ∧ z=43 := by
  obtain ⟨A,B,C,hn,h⟩ := cubic_split_complete (by omega) hab ha2 he
  rcases h with ⟨ha,hb,he⟩ | ⟨ha,hb,he⟩
  · exact (primitive5_empty exclude_C5 hab ha2 hv (by omega) ha hb hn
      (untwisted_conic hab ha2 ha hb he)).elim
  · rcases twisted_conic hab ha hb he with h7 | h9
    · exact (empty7_discs e7 hab ha2 hz (branch7 (by omega) ha hb hn h7)).elim
    · exact fixed9_discs e9 hab ha2 hz (branch9 (by omega) ha hb hn h9)

theorem classification_discs (e7 : Disc7) (e9 : Disc9) : FctCube8.Class2003 := by
  intro x v z hx hv hz hxv hxz hvz he
  obtain ⟨a,b,hab,ha,hm,_,hv'⟩ := even_param hx hz hxz he
  obtain ⟨rfl,rfl,hz'⟩ := cube_pair_discs e7 e9 hab ha (by omega) (by rw [←hv'];omega) hm
  have hez : z=43 := by omega
  have hev : v=96222 := by norm_num at hv'; exact hv'
  subst z v
  refine ⟨Nat.pow_left_injective (n:=2) (by decide) ?_, rfl, rfl⟩
  have hx2 : (x : ℤ)^2 = 30042907^2 := by norm_num at he ⊢;exact he.symm
  exact_mod_cast hx2

end FctCube8.Bruin03.Cross

end Bundled_Bruin03Discs

/- FctCube8Remaining -/
section Bundled_FctCube8Remaining

namespace FctCube8

theorem cube8_of_remaining_discs (c7 : Bruin03.Cross.Disc7)
    (c9 : Bruin03.Cross.Disc9) :
    ∀ x y z : ℕ, 1 < x → 1 < y → 1 < z →
      Nat.Coprime x y → Nat.Coprime x z → Nat.Coprime y z →
      (x^2+y^3=z^8 ∨ x^2+z^8=y^3 ∨ y^3+z^8=x^2) →
      max (x^2) (max (y^3) (z^8)) ≤ 902576261010649 :=
  cutoff_from_classification K4.class1999 (Bruin03.Cross.classification_discs c7 c9)

end FctCube8

end Bundled_FctCube8Remaining
