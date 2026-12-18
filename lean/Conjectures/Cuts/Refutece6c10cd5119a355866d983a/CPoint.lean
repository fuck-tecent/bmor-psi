import Conjectures.Cuts.Refutece6c10cd5119a355866d983a.CGeom
import Conjectures.Cuts.Refutece6c10cd5119a355866d983a.CFinite

/-
Adapted from helpscott/erdos-672-lean d0ccc2c54899f5123578501929eca24dfcf9ae2e
(Next672 and Step672; parts adapt openai/math d8a83e95f2784780115951f4e26343f0de305676, Apache-2.0,
and herakles-dev/erdos672-four-squares-lean 68adec55180c6103ac5511a5c91c84b25a5044f9, Apache-2.0).
SPDX-License-Identifier: Apache-2.0
Changes for Goldbach: port to v4.36.0, merge modules, use the accepted Oai14Beal modules.
-/

section

noncomputable section
namespace Next672.C150
variable {u v w x y z a r : ℤ} {t f : ℝ}

set_option maxHeartbeats 3400000 in
set_option maxRecDepth 100000 in
lemma norm_real (t3 : t^3=45) (f3 : f^3=75) (tf : t*f=15) (x y z : ℤ) :
    lin t f x y z * pair t f x y z = ((norm3 x y z:ℤ):ℝ) := by
  unfold lin pair norm3
  push_cast
  linear_combination (y:ℝ)^3*t3 + (z:ℝ)^3*f3 - 3*x*y*z*tf

set_option maxHeartbeats 3400000 in
set_option maxRecDepth 100000 in
lemma lin_rel (t2 : t^2=3*f) (f2 : f^2=5*t) (tf : t*f=15)
    (q : Rel a r u v w x y z) :
    ((a:ℝ)-r*t)*lin t f x y z = (lin t f u v w)^2 := by
  have e1 : (a:ℝ)*x-15*r*z=(u:ℝ)^2+30*v*w := by exact_mod_cast q.1
  have e2 : (a:ℝ)*y-r*x=2*u*v+5*w^2 := by exact_mod_cast q.2.1
  have e3 : (a:ℝ)*z-3*r*y=2*u*w+3*v^2 := by exact_mod_cast q.2.2
  unfold lin
  linear_combination e1+t*e2+f*e3-((r:ℝ)*y+(v:ℝ)^2)*t2-
    ((r:ℝ)*z+2*v*w)*tf-(w:ℝ)^2*f2

set_option maxHeartbeats 3400000 in
set_option maxRecDepth 100000 in
lemma scalar_bd {L p v : ℝ} (a : 0≤L) (b : L≤9) (s : p≤27^2)
    (d : (3*v-L)^2≤4*p) : -21≤v ∧ v≤21 := by
  constructor
  · nlinarith [sq_nonneg (3*v-L+54)]
  · nlinarith [sq_nonneg (3*v-L-54)]

set_option maxHeartbeats 3400000 in
set_option maxRecDepth 100000 in
lemma band_of_pair (lt : 3.556<t) (ut : t<3.557) (lf : 4.217<f) (uf : f<4.218)
    (p1 : 0≤lin t f x y z) (p2 : lin t f x y z≤9) (p3 : pair t f x y z≤27^2) :
    Band x y z := by
  have e1 := scalar_bd (v:=(x:ℝ)) p1 p2 p3 (by
    unfold lin pair
    nlinarith [sq_nonneg (t*y-f*z)])
  have e2 := scalar_bd (v:=t*y) p1 p2 p3 (by
    unfold lin pair
    nlinarith [sq_nonneg ((x:ℝ)-f*z)])
  have e3 := scalar_bd (v:=f*z) p1 p2 p3 (by
    unfold lin pair
    nlinarith [sq_nonneg ((x:ℝ)-t*y)])
  have e1i : -21≤x ∧ x≤21 := by exact_mod_cast e1
  have e2i : -5≤y ∧ y≤5 := by
    constructor
    · by_contra! h
      have b : (y:ℝ)≤ -6 := by exact_mod_cast (show y≤ -6 by omega)
      nlinarith
    · by_contra! h
      have b : (6:ℝ) ≤ y := by exact_mod_cast (show 6≤y by omega)
      nlinarith
  have e3i : -4≤z ∧ z≤4 := by
    constructor
    · by_contra! h
      have b : (z:ℝ)≤ -5 := by exact_mod_cast (show z≤ -5 by omega)
      nlinarith
    · by_contra! h
      have b : (5:ℝ) ≤ z := by exact_mod_cast (show 5≤z by omega)
      nlinarith
  have yt : -5≤(y:ℝ) ∧ (y:ℝ)≤5 := by exact_mod_cast e2i
  have zt : -4≤(z:ℝ) ∧ (z:ℝ)≤4 := by exact_mod_cast e3i
  have dy : |(3557-1000*t)*(y:ℝ)| ≤ 5 := by
    rw [abs_mul]
    exact le_trans (mul_le_mul (by rw [abs_le];constructor <;> linarith : |3557-1000*t| ≤ 1)
      (abs_le.mpr yt) (abs_nonneg _) (by norm_num)) (by norm_num)
  have dz : |(4217-1000*f)*(z:ℝ)| ≤ 4 := by
    rw [abs_mul]
    exact le_trans (mul_le_mul (by rw [abs_le];constructor <;> linarith : |4217-1000*f| ≤ 1)
      (abs_le.mpr zt) (abs_nonneg _) (by norm_num)) (by norm_num)
  rw [abs_le] at dy dz
  unfold lin at p1 p2
  have e : -10≤1000*(x:ℝ)+3557*y+4217*z ∧ 1000*(x:ℝ)+3557*y+4217*z≤9010 :=
    ⟨by linarith only [p1,dy,dz],by linarith only [p2,dy,dz]⟩
  exact ⟨e1i.1,e1i.2,e2i.1,e2i.2,e3i.1,e3i.2,by exact_mod_cast e⟩

set_option maxHeartbeats 3400000 in
set_option maxRecDepth 100000 in
theorem small_square (lt : 3.556<t) (ut : t<3.557) (lf : 4.217<f) (uf : f<4.218)
    (t3 : t^3=45) (t2 : t^2=3*f) (f2 : f^2=5*t) (tf : t*f=15)
    (pa : 0 < (a:ℝ)-r*t) (pb : 0 < (a:ℝ)^2+a*r*t+(r*t)^2)
    (e : Tiny t f a r u v w) (q : Rel a r u v w x y z)
    (sh : Shape a r) {C : ℤ} (nc : C≠0) (ee : a^3-45*r^3=C^2) :
    IsSq x y z := by
  have f3 : f^3=75 := by linear_combination f*f2 + 5*tf
  have nz := norm_ne _ _ _ e.1
  have n := rel_norm q
  have ne : norm3 x y z ≠ 0 := by
    intro h
    rw [h,mul_zero] at n
    exact pow_ne_zero 2 nz n.symm
  have realn : ((a:ℝ)^3-45*r^3)*((norm3 x y z:ℤ):ℝ)=((norm3 u v w:ℤ):ℝ)^2 := by
    exact_mod_cast n
  rw [←norm_real t3 f3 tf,←norm_real t3 f3 tf,mul_pow] at realn
  have de : (a:ℝ)^3-45*r^3=(a-r*t)*((a:ℝ)^2+a*r*t+(r*t)^2) := by
    linear_combination (r:ℝ)^3*t3
  have eq := lin_rel t2 f2 tf q
  have p1 : 0≤lin t f x y z := nonneg_of_mul_nonneg_right (eq.symm ▸ sq_nonneg _) pa
  have p2 : lin t f x y z ≤ 9 := by
    apply le_of_mul_le_mul_left _ pa
    rw [eq,mul_comm _ (9:ℝ)]
    exact e.2.1
  have lin_ne : lin t f u v w ≠ 0 := by
    intro h
    have k := norm_real t3 f3 tf u v w
    rw [h,zero_mul] at k
    exact nz (by exact_mod_cast k.symm)
  have pr : ((a:ℝ)^2+a*r*t+(r*t)^2)*pair t f x y z=(pair t f u v w)^2 := by
    apply mul_left_cancel₀ (pow_ne_zero 2 lin_ne)
    rw [←realn,←eq,de]
    ring
  have p3 : pair t f x y z ≤ 27^2 := by
    apply le_of_mul_le_mul_left _ pb
    rw [pr,mul_comm _ ((27:ℝ)^2)]
    exact e.2.2
  obtain ⟨m,_,me⟩ := norm_quot_square nc ee q
  exact square_factor (band_of_pair lt ut lf uf p1 p2 p3) sh q me ne
end Next672.C150
end

end

section

noncomputable section
namespace Next672.C150

set_option maxHeartbeats 3400000 in
set_option maxRecDepth 100000 in
structure Point where
  a : ℤ
  b : ℤ
  c : ℤ
  ha : 0<a
  hb : 0<b
  co : IsCoprime a b
  eq : a^3-151875*b^6=c^2

set_option maxHeartbeats 3400000 in
set_option maxRecDepth 100000 in
lemma p5 : Prime (5:ℤ) := Int.prime_iff_natAbs_prime.mpr (by decide)

namespace Point
variable (P : Point)

set_option maxHeartbeats 3400000 in
set_option maxRecDepth 100000 in
lemma not_three : ¬ 3 ∣ P.a := by
  intro h
  have e := P.eq
  obtain ⟨i,hi⟩ := h
  rw [hi] at e
  have ct : 3 ∣ P.c := Int.prime_three.dvd_of_dvd_pow
    (show 3 ∣ P.c^2 by rw [←e,mul_pow];norm_num;omega)
  obtain ⟨j,hj⟩ := ct
  rw [hj] at e
  have e1 : 3*i^3-16875*P.b^6=j^2 := by linarith only [e]
  obtain ⟨k,rfl⟩ := Int.prime_three.dvd_of_dvd_pow (show 3 ∣ j^2 by omega)
  have e2 : i^3-5625*P.b^6=3*k^2 := by linarith only [e1]
  obtain ⟨l,rfl⟩ := Int.prime_three.dvd_of_dvd_pow (show 3 ∣ i^3 by omega)
  have e3 : 9*l^3-1875*P.b^6=k^2 := by linarith only [e2]
  obtain ⟨m,rfl⟩ := Int.prime_three.dvd_of_dvd_pow (show 3 ∣ k^2 by omega)
  have e4 : 3*l^3-625*P.b^6=3*m^2 := by linarith only [e3]
  have d := Int.prime_three.dvd_of_dvd_pow (show 3 ∣ P.b^6 by omega)
  exact Int.prime_three.not_isUnit (P.co.isUnit_of_dvd' ⟨_,hi⟩ d)

set_option maxHeartbeats 3400000 in
set_option maxRecDepth 100000 in
lemma c_three : ¬3 ∣ P.c := by
  intro h
  have u := dvd_pow_self P.c (by decide : 2≠0)
  apply P.not_three
  apply Int.prime_three.dvd_of_dvd_pow (n:=3)
  have := h.trans u
  have := P.eq
  omega

set_option maxHeartbeats 3400000 in
set_option maxRecDepth 100000 in
lemma c_ne : P.c≠0 := by intro h;exact P.c_three (by rw [h];simp)

set_option maxHeartbeats 3400000 in
set_option maxRecDepth 100000 in
lemma five_bad (h : 5 ∣ P.c) : 25 ∣ P.a ∧ ∃ D : ℤ, P.c=25*D ∧ ¬5 ∣ D := by
  have e := P.eq
  obtain ⟨j,hj⟩ := h
  rw [hj,mul_pow] at e
  norm_num at e
  have ha := p5.dvd_of_dvd_pow (show 5 ∣ P.a^3 by omega)
  obtain ⟨i,hi⟩ := ha
  rw [hi] at e
  have e1 : 5*i^3-6075*P.b^6=j^2 := by linarith only [e]
  obtain ⟨D,rfl⟩ := p5.dvd_of_dvd_pow (show 5 ∣ j^2 by omega)
  have e2 : i^3-1215*P.b^6=5*D^2 := by linarith only [e1]
  obtain ⟨l,rfl⟩ := p5.dvd_of_dvd_pow (show 5 ∣ i^3 by omega)
  refine ⟨⟨l,by omega⟩,D,by omega,?_⟩
  rintro ⟨m,rfl⟩
  have e3 : 25*l^3-243*P.b^6=25*m^2 := by linarith only [e2]
  have d := p5.dvd_of_dvd_pow (show 5 ∣ P.b^6 by omega)
  exact p5.not_isUnit (P.co.isUnit_of_dvd' ⟨_,hi⟩ d)

set_option maxHeartbeats 3400000 in
set_option maxRecDepth 100000 in
lemma cop_cb : IsCoprime P.c P.b := by
  have s : IsCoprime P.b (P.c*P.c) := by
    rw [←sq,←P.eq,show P.a^3-151875*P.b^6=P.a^3+P.b*(-151875*P.b^5) by ring]
    exact P.co.symm.pow_right.add_mul_left_right _
  exact s.of_mul_right_left.symm

set_option maxHeartbeats 3400000 in
set_option maxRecDepth 100000 in
def Split (h D : ℤ) : Prop :=
  (h=1 ∨ (h=5 ∧ 25 ∣ P.a)) ∧ P.c=h^2*D ∧
  IsCoprime D 3 ∧ IsCoprime D 5 ∧ IsCoprime D P.b

set_option maxHeartbeats 3400000 in
set_option maxRecDepth 100000 in
lemma split_point : ∃ h D, P.Split h D := by
  have t : IsCoprime P.c 3 := (Int.prime_three.coprime_iff_not_dvd.mpr P.c_three).symm
  by_cases h : 5 ∣ P.c
  · obtain ⟨ha,D,e,d⟩ := P.five_bad h
    have b := P.cop_cb
    rw [e] at t b
    exact ⟨5,D,.inr ⟨rfl,ha⟩,by norm_num;exact e,t.of_mul_left_right,
      (p5.coprime_iff_not_dvd.mpr d).symm,b.of_mul_left_right⟩
  · exact ⟨1,P.c,.inl rfl,by simp,t,(p5.coprime_iff_not_dvd.mpr h).symm,P.cop_cb⟩

namespace Split
variable {P} {h D : ℤ} (e : P.Split h D)
include e
set_option maxHeartbeats 3400000 in
set_option maxRecDepth 100000 in
lemma dn : D≠0 := by
  intro z
  exact P.c_ne (by rw [e.2.1,z,mul_zero])

set_option maxHeartbeats 3400000 in
set_option maxRecDepth 100000 in
lemma hn : h≠0 := by have := e.1;omega
set_option maxHeartbeats 3400000 in
set_option maxRecDepth 100000 in
lemma h4 : h^4≤625 := by rcases e.1 with rfl|⟨rfl,_⟩ <;> decide
set_option maxHeartbeats 3400000 in
set_option maxRecDepth 100000 in
lemma dc : IsCoprime D 151875 := by
  rw [show (151875:ℤ)=3^5*5^4 by decide]
  exact e.2.2.1.pow_right.mul_right e.2.2.2.1.pow_right

set_option maxHeartbeats 3400000 in
set_option maxRecDepth 100000 in
lemma da : IsCoprime D P.a := by
  have s : IsCoprime D (P.a*P.a*P.a) := by
    rw [←sq,←pow_succ,show P.a^3=151875*P.b^6+D*(h^4*D) by
      have m := P.eq
      rw [e.2.1] at m
      linarith only [m]]
    exact (e.dc.mul_right e.2.2.2.2.pow_right).add_mul_left_right _
  exact s.of_mul_right_right

set_option maxHeartbeats 3400000 in
set_option maxRecDepth 100000 in
lemma co : IsCoprime D (3*(15*P.b^2)^2*h) := by
  have c3 := e.2.2.1
  have c5 := e.2.2.2.1
  have c15 : IsCoprime D 15 := by rw [show (15:ℤ)=3*5 by decide];exact c3.mul_right c5
  have ch : IsCoprime D h := by
    rcases e.1 with rfl|⟨rfl,_⟩
    · exact isCoprime_one_right
    · exact c5
  exact (c3.mul_right (c15.mul_right e.2.2.2.2.pow_right).pow_right).mul_right ch
end Split
end Point
end Next672.C150
end

end
