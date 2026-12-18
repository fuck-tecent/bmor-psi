import Conjectures.Cuts.Refutece6c10cd5119a355866d983a.KFormal

/-
Adapted from helpscott/erdos-672-lean d0ccc2c54899f5123578501929eca24dfcf9ae2e
(Next672 and Step672; parts adapt openai/math d8a83e95f2784780115951f4e26343f0de305676, Apache-2.0,
and herakles-dev/erdos672-four-squares-lean 68adec55180c6103ac5511a5c91c84b25a5044f9, Apache-2.0).
SPDX-License-Identifier: Apache-2.0
Changes for Goldbach: port to v4.36.0, merge modules, use the accepted Oai14Beal modules.
-/

section

noncomputable section
namespace Next672.K6
open NumberField Module
open scoped NumberField nonZeroDivisors

variable {x y u v h t U V : M} {d k : ℤ}
set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
def Pull (x U : M) : Prop := 9*x*U^2=U^3-36*U^2+324*U-972

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
lemma lift_eq (z : h^3+6*h^2+12*h+3*x*h+6=0) (s : t^2=(h+2)^2+4*x)
    (m : h≠0) : Pull x (-18/h) ∧ Deq (-18/h) (27*t/h) := by
  have q : 3*h*t^2+h^3+12*h^2+36*h+24=0 := by rw [s];linear_combination 4*z
  constructor
  · unfold Pull
    field_simp
    linear_combination 972*z
  · unfold Deq
    rw [mul_pow w,w2]
    field_simp
    linear_combination 243*q

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
lemma Deep.lift (g : Deep x y d) : ∃ U V : M, U≠0 ∧ bar U=U ∧ bar V=V ∧
    Pull x U ∧ Deq U V := by
  obtain ⟨u,hu,fu,e⟩ := g.cube.fixed (g.eq.nz g.nx) (al_fixed g.fx g.fy) (map_one _)
  rw [one_mul] at e
  let v := x/u
  have fv : bar v=v := by simp [v,g.fx,fu]
  have uv : u*v=x := by unfold v;rw [mul_div_cancel₀ _ hu]
  have eq : y-(3*x+1)=v^3 := by
    apply mul_left_cancel₀ (g.eq.nz g.nx)
    rw [g.eq.prod,e,←mul_pow,uv]
  have p : (u-v)^3+3*x*(u-v)=6*x+2 := by
    unfold al at e
    linear_combination eq - e -3*(u-v)*uv
  let h:=u-v-2
  have z : h^3+6*h^2+12*h+3*x*h+6=0 := by unfold h;linear_combination p
  have m : h≠0 := by intro q;rw [q] at z;norm_num at z
  have s : (u+v)^2=(h+2)^2+4*x := by unfold h;linear_combination 4*uv
  refine ⟨-18/h,27*(u+v)/h,div_ne_zero (by norm_num) m,?_,?_,lift_eq z s m⟩ <;>
    simp [h,fu,fv,map_ofNat]

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
lemma v36 : R3.V 36 12 := by rw [show (36:M)=6^2 by ring];exact v6.pow 2
set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
lemma v324 : R3.V 324 24 := by rw [show (324:M)=162*2 by ring];exact v162.mulU u2
set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
lemma v972 : R3.V 972 30 := by rw [show (972:M)=243*4 by ring];exact v243.mulU u4

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
lemma Pull.diff (g : Pull x U) (v : R3.V U k) (l : k≤8) :
    R3.G (9*x-U) (k+4) := by
  have e : (9*x-U)*U^2= -36*U^2+324*U-972 := by unfold Pull at g;linear_combination g
  have s : R3.G ((9*x-U)*U^2) (3*k+4) := by
    rw [e]
    exact ((v36.neg.g.mul' (v.g.pow 2) (by norm_num;omega)).add
      (v324.g.mul' v.g (by omega))).sub (v972.g.mono (by omega))
  have a := s.div' (v.pow 2) (by norm_num;omega : k+4≤3*k+4-↑(2:ℕ)*k)
  rwa [mul_div_cancel_right₀ _ (pow_ne_zero _ v.ne)] at a

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
def normX (x : M) (d : ℤ) := x*θ^(2*d)

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
theorem Pull.leading (h : Deep x y d) (g : Pull x U) (v : R3.V U k) (l : k≤8) :
    k=4*(3-d) ∧ R3.Cong 4 (normX x d) (U/θ^(2*(3-d))) := by
  have a : R3.Cong (k+4) (9*x) U := g.diff v l
  have e := (a.val v (by omega)).unq (v9.mul h.vx)
  have t : k=4*(3-d) := by omega
  refine ⟨t,?_⟩
  have b := a.g.div' (zθ (2*(3-d))) (by omega : (4:ℤ)≤k+4-2*(2*(3-d)))
  rw [sub_div] at b
  have z : 9*x/θ^(2*(3-d))=normX x d := by
    rw [normX,mul_comm (9:M),mul_div_assoc,show (9:M)=θ^(6:ℤ) by
      rw [show (6:ℤ)=↑(3:ℕ)*(2:ℤ) by decide,zpow_mul,zpow_natCast,θ3];norm_num,
      zθ_div,show 6-2*(3-d)=2*d by ring]
  rw [z] at b
  exact b

end Next672.K6
end

end

section

noncomputable section
namespace Next672.K6
open NumberField Module
open scoped NumberField nonZeroDivisors

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
def dr := (-2:M)+3*(θ^2-θ)
set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
def di := 2*θ-3
set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
theorem delta_eq : delta=dr+w*di := by
  unfold delta dr di H π₁ π₂ ε ζ w θ
  linear_combination (ρ^9/32-ρ^8/16+ρ^7/4-13*ρ^6/32+3*ρ^5/4-ρ^4+
    31*ρ^3/32-15*ρ^2/16+21/32)*ρ6

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
theorem dr_c : R3.Cong 6 dr 1 := by
  rw [Place.Cong,show dr-1=3*(θ^2-θ-1) by unfold dr;ring]
  exact v3.g.mul_reg ((((regθ _).pow _).sub (regθ _)).sub R3.r1)
set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
theorem di_c : R3.Cong 6 di (-θ) := by
  rw [Place.Cong,show di- -θ=3*(θ-1) by unfold di;ring]
  exact v3.g.mul_reg ((regθ _).sub R3.r1)
set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
theorem dr_f : bar dr=dr := by simp [dr,map_ofNat]
set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
theorem di_f : bar di=di := by simp [di,map_ofNat]
set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
theorem delta_u : R3.U delta := ((unitζ _).mul (unitε _)).mul Hu3

variable {x y a b z c d u v I J : M}

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
theorem unit_split (h : R3.U z) : ∃ a b : M, R3.U a ∧ R3.Reg b ∧ bar a=a ∧ bar b=b ∧
    z=a+ρ*b := by
  let A:=(z+bar z)/2
  let B:=(z-bar z)/(2*ρ)
  have ca : R3.Cong 1 A z := by
    rw [Place.Cong,show A-z=(bar z-z)/2 by unfold A;ring]
    exact (ue3 h).g.div_u u2
  have rb : R3.Reg B := ((ue3 h).symm.g.div (vr.Umul u2)).reg (by decide)
  refine ⟨A,B,ca.unit h (by decide),rb,?_,?_,?_⟩
  · simp [A,map_ofNat];ring
  · simp [B,map_ofNat];ring
  · unfold A B
    have := ρne
    field_simp
    ring

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
def re3 (a b : M) := a^3-3*θ*a*b^2
set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
def im3 (a b : M) := b^3-θ^2*a^2*b
set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
lemma cube_split (a b : M) : (a+ρ*b)^3 = re3 a b + w * im3 a b := by
  unfold re3 im3 w θ
  linear_combination ρ*a^2*b*ρ6
set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
lemma im_recover (fu : bar u=u) (fv : bar v=v) (fx : bar x=x) (fy : bar y=y)
    (e : u+w*v=x+w*y) : v=y := by
  have g := congrArg bar e
  simp only [map_add,map_mul,barw,fu,fv,fx,fy] at g
  apply mul_left_cancel₀ (mul_ne_zero (show (2:M)≠0 by norm_num) wne)
  linear_combination e-g
set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
lemma cube_parts (fa : bar a=a) (fb : bar b=b) :
    bar (re3 a b)=re3 a b ∧ bar (im3 a b)=im3 a b := by
  simp [re3,im3,map_ofNat,fa,fb]

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
def Tiny (x : M) := x=0 ∨ x=1 ∨ x= -1

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
lemma re3_c (ha : R3.U a) (hb : R3.Reg b) (fa : bar a=a) :
    ∃ A : M, (A=1 ∨ A= -1) ∧ R3.Cong 6 (re3 a b) A := by
  have e : R3.Cong 6 (re3 a b) (a^3) := by
    rw [Place.Cong,re3,sub_right_comm,sub_self,zero_sub]
    exact (((v3.g.mul_reg (regθ _)).mul_reg ha.reg).mul_reg (hb.pow _)).neg
  rcases sign_cube ha fa with f|f
  · exact ⟨1,.inl rfl,e.trans f⟩
  · exact ⟨-1,.inr rfl,e.trans f⟩

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
lemma nearOne (ha : R3.U a) (fa : bar a=a) : R3.Cong 2 (a^2) 1 := by
  rcases sign_fixed ha fa with f|f
  · exact f.cube_plus (by decide) 2
  · simpa only [show (-1:M)^2=1 by ring] using f.pow ha.reg R3.r1.neg 2

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
lemma im3_c (ha : R3.U a) (hb : R3.Reg b) (fa : bar a=a) (fb : bar b=b) :
    ∃ B, Tiny B ∧ R3.Cong 6 (im3 a b) (B*(1-θ^2)) := by
  have choose : ∃ B, Tiny B ∧ R3.Cong 2 b B ∧ R3.Cong 6 (b^3) B := by
    rcases fixed_cases hb fb with h|h
    · exact ⟨0,.inl rfl,by simpa [Place.Cong] using h,
        by simpa [Place.Cong] using h.pow' 3 (by decide : (6:ℤ)≤↑(3:ℕ)*2)⟩
    rcases sign_fixed h fb with g|g
    · exact ⟨1,.inr (.inl rfl),g,by simpa using c3_high g R3.r1⟩
    · exact ⟨-1,.inr (.inr rfl),g,by
        simpa only [show (-1:M)^3= -1 by ring] using c3_high g R3.r1.neg⟩
  obtain ⟨B,hB,h,f⟩ := choose
  have j := (nearOne ha fa).mul h R3.r1 hb
  rw [one_mul] at j
  refine ⟨B,hB,?_⟩
  rw [Place.Cong,show im3 a b-B*(1-θ^2)=(b^3-B)-θ^2*(a^2*b-B) by unfold im3;ring]
  exact f.g.sub ((vθ.g.pow 2).mul' j.g (by decide))

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
lemma im_class (hv : bar v=v) (hi : bar I=I) (hc : bar c=c) (hd : bar d=d)
    (cd : R3.Cong 6 c 1) (dj : R3.Cong 6 d J) (rj : R3.Reg J)
    (hz : R3.U z) (e : v+w*I=(c+w*d)*z^3) :
    ∃ A B : M, (A=1 ∨ A= -1) ∧ Tiny B ∧ R3.Cong 6 I (B*(1-θ^2)+J*A) := by
  obtain ⟨a,b,ha,hb,fa,fb,rfl⟩ := unit_split hz
  rw [cube_split,show (c+w*d)*(re3 a b+w*im3 a b)=
      (c*re3 a b-3*d*im3 a b)+w*(c*im3 a b+d*re3 a b) by
        linear_combination (d*im3 a b)*w2] at e
  obtain ⟨fr,fi⟩ := cube_parts fa fb
  have k := im_recover hv hi (by simp [map_ofNat,hc,hd,fr,fi])
    (by simp [hc,hd,fr,fi]) e
  obtain ⟨A,g,l⟩ := re3_c ha hb fa
  obtain ⟨B,t,s⟩ := im3_c ha hb fa fb
  have ri : R3.Reg (im3 a b) :=
    (hb.pow 3).sub ((((regθ _).pow 2).mul (ha.reg.pow 2)).mul hb)
  have rr : R3.Reg (re3 a b) := (ha.reg.pow 3).sub
    ((((v3.g.reg (by decide)).mul (regθ _)).mul ha.reg).mul (hb.pow 2))
  refine ⟨_,_,g,t,?_⟩
  rw [k]
  simpa using (cd.mul s R3.r1 ri).add (dj.mul l rj rr)

end Next672.K6
end

end
