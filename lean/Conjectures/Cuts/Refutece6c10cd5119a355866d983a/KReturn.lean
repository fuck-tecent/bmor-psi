import Conjectures.Cuts.Refutece6c10cd5119a355866d983a.KImag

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
variable {v I x y u B T z : M}

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
lemma Tiny.reg (h : Tiny x) : R3.Reg x := by
  rcases h with rfl|rfl|rfl
  · exact R3.r0
  · exact R3.r1
  · exact R3.r1.neg
set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
lemma Tiny.zero (h : Tiny x) (d : R3.G x 1) : x=0 := by
  rcases h with rfl|rfl|rfl
  · rfl
  · exact (R3.u1.not_g d).elim
  · exact (R3.u1.neg.not_g d).elim
set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
lemma Tiny.neg (h : Tiny x) (d : R3.Cong 1 x (-1)) : x= -1 := by
  rcases h with rfl|rfl|rfl
  · exact (R3.u1.not_g (by simpa [Place.Cong] using d)).elim
  · have g := d.g
    rw [show (1:M)- -1=2 by ring] at g
    exact (u2.not_g g).elim
  · rfl
set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
lemma Tiny.sign (h : Tiny x) (d : x≠0) : x=1 ∨ x= -1 := Or.resolve_left h d

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
lemma cb_alt (hu : u≠0)
    (e : (v+w*I)*(v-w*I)=u^3)
    (g : ∃ i : Fin 3,Cb (v+w*I) (delta^i.val)) :
    Cb (v+w*I) 1 ∨ Cb (v+w*I) delta ∨ Cb (-v+w*I) delta := by
  obtain ⟨i,h⟩ := g
  fin_cases i
  · exact .inl (by simpa using h)
  · exact .inr (.inl (by simpa using h))
  · change Cb (v+w*I) (delta^2) at h
    have p : Cb ((v-w*I)*delta^2) (delta*delta^2) := by
      apply ((h.symm.left (v-w*I))).trans
      rw [mul_comm (v-w*I),e,←pow_succ']
      exact (Cb.cube hu).trans (Cb.cube delta_ne).symm
    have b := (p.cancel (pow_ne_zero _ delta_ne)).neg
    rw [show -(v-w*I)= -v+w*I by ring] at b
    exact .inr (.inr b)

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
lemma read_delta (hv : bar v=v) (hi : bar I=I)
    (nz : R3.U (v+w*I)) (g : Cb (v+w*I) delta) :
    ∃ B T, Tiny B ∧ Tiny T ∧ R3.Cong 6 I (B*(1-θ^2)+T*θ) ∧ T≠0 := by
  obtain ⟨z,hz,e⟩ := g.rep nz.v delta_u.v
  rw [delta_eq] at e
  obtain ⟨A,B,a,b,r⟩ := im_class hv hi dr_f di_f dr_c di_c (regθ R3).neg hz e
  rw [show -θ*A= -A*θ by ring] at r
  exact ⟨B,-A,b,by rcases a with rfl|rfl <;> simp [Tiny],r,
    by rcases a with rfl|rfl <;> norm_num⟩

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
theorem digits (hv : bar v=v) (hi : bar I=I) (hu : R3.U u)
    (e : (v+w*I)*(v-w*I)=u^3)
    (g : ∃ i : Fin 3,Cb (v+w*I) (delta^i.val)) (nz : R3.U (v+w*I)) :
    ∃ B T, Tiny B ∧ Tiny T ∧ R3.Cong 6 I (B*(1-θ^2)+T*θ) ∧ (T=0 → Cb (v+w*I) 1) := by
  rcases cb_alt hu.ne e g with d|d|d
  · obtain ⟨z,hz,r⟩ := d.rep nz.v R3.u1.v
    rw [show (1:M)=1+w*0 by ring] at r
    obtain ⟨A,B,_,b,f⟩ := im_class hv hi (map_one _) (map_zero _) (.refl ..)
      (.refl ..) R3.r0 hz r
    exact ⟨B,0,b,.inl rfl,by simpa using f,fun _ => d⟩
  · obtain ⟨B,T,b,t,r,n⟩ := read_delta hv hi nz d
    exact ⟨_,_,b,t,r,fun z => (n z).elim⟩
  · have k : R3.U (-v+w*I) := by
      convert (nz.bar st3).neg using 1
      rw [map_add,map_mul,hv,barw,hi];ring
    obtain ⟨B,T,b,t,r,n⟩ := read_delta (by rw [map_neg,hv]) hi k d
    exact ⟨_,_,b,t,r,fun z => (n z).elim⟩

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
lemma read_base (hB : Tiny B) (hT : Tiny T)
    (e : R3.Cong 6 I (B*(1-θ^2)+T*θ)) : R3.Cong 1 I B := by
  apply (e.mono (by decide)).trans
  rw [Place.Cong,show B*(1-θ^2)+T*θ-B=T*θ-B*θ^2 by ring]
  exact ((hT.reg.mul_g vθ.g).mono (by decide)).sub (hB.reg.mul_g (vθ.g.pow' _ (by decide)))

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
lemma digits_high (hB : Tiny B) (hT : Tiny T) (e : R3.Cong 6 I (B*(1-θ^2)+T*θ))
    (g : R3.G I 4) : T=0 := by
  have b : B=0 := hB.zero (by
    have s := read_base hB hT e
    simpa using (g.mono (by decide : (1:ℤ)≤4)).sub s.g)
  rw [b,zero_mul,zero_add] at e
  apply hT.zero
  have a : R3.G (T*θ) 4 := by simpa using g.sub (e.g.mono (by decide))
  simpa [mul_div_cancel_right₀ _ θne] using a.div' vθ (by decide : (1:ℤ)≤4-2)

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
lemma digits_low (hB : Tiny B) (hT : Tiny T) (hu : R3.U u)
    (g : I=θ*u-1) (e : R3.Cong 6 I (B*(1-θ^2)+T*θ))
    (s : (v+w*I)*(v-w*I)=u^3) : R3.Cong 4 u (1+θ) := by
  have a : R3.Cong 1 I (-1) := by
    rw [g,Place.Cong,show θ*u-1- -1=θ*u by ring]
    exact (vθ.g.mul_reg hu.reg).mono (by decide : (1:ℤ)≤2)
  have b := hB.neg ((read_base hB hT e).symm.trans a)
  have r : R3.Cong 4 u (T+θ) := by
    have h := e.g
    rw [g,b,show θ*u-1-(-1*(1-θ^2)+T*θ)=(u-(T+θ))*θ by ring] at h
    have f := h.div' vθ (by decide : (4:ℤ)≤6-2)
    rwa [mul_div_cancel_right₀ _ θne] at f
  have y := (r.mono (by decide : (1:ℤ)≤4)).trans (Place.Cong.Gadd (vθ.g.mono (by decide)) T)
  have p : T≠0 := (y.symm.unit hu (by decide)).ne
  rcases hT.sign p with d|d
  · rwa [d] at r
  · rw [d] at y
    have u3 := y.pow hu.reg R3.r1.neg 3
    rw [show (-1:M)^3= -1 by ring] at u3
    have w1 : R3.Cong 1 (v^2) (u^3) := by
      rw [Place.Cong,←s,show v^2-(v+w*I)*(v-w*I)= -3*I^2 by linear_combination I^2*w2]
      exact (v3.neg.g.mul_reg ((a.reg (by decide) R3.r1.neg).pow _)).mono (by decide)
    have t := w1.trans u3
    exact (C6_neg (sq_unit (t.unit R3.u1.neg (by decide))) t).elim

end Next672.K6
end

end

section

noncomputable section
namespace Next672.K6
open NumberField Module
open scoped NumberField nonZeroDivisors

variable {U V x y : M} {d k : ℤ}

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
theorem Deep.level (h : Deep x y d) : R3.Cong 4 (normX x d) (1+θ) ∨
    ∃ U V, U≠0 ∧ bar U=U ∧ bar V=V ∧ Deq U V ∧ R3.V U (4*(3-d)) ∧
      R3.Cong 4 (normX x d) (U/θ^(2*(3-d))) ∧ Cb (be U V) 1 := by
  obtain ⟨U,V,hn,fu,fv,g,t⟩ := h.lift
  obtain ⟨k,v,r⟩ := t.valuations hn fu fv st3
  have m := t.small fu fv v
  obtain ⟨e,lead⟩ := g.leading h v (by omega)
  let s:=3-d
  let z:=θ^s
  let u:=U/θ^(2*s)
  let b:=V/z^3
  let I:=(3*U-9)/z^3
  have nz : z≠0 := zθ_ne _
  have vz : R3.V z (2*s) := zθ _
  have hu : R3.U u := Place.U.of_v ((v.div (zθ (2*s))).congr (by unfold s;omega))
  have fb : bar b=b := by simp [b,z,fv]
  have fi : bar I=I := by simp [I,z,fu,map_ofNat]
  have a : b+w*I=be U V/z^3 := by unfold b I be;ring
  have ab : (b+w*I)*(b-w*I)=u^3 := by
    have p : θ^(2*s)=z^2 := by unfold z;rw [zθ_pow];congr 1;ring
    rw [a,show b-w*I=(V-w*(3*U-9))/z^3 by unfold b I;ring,div_mul_div_comm,
      t.prod,show u=U/z^2 by rw [←p],div_pow]
    ring
  have hb : R3.U (b+w*I) := by
    rw [a];exact Place.U.of_v ((r.div (vz.pow 3)).congr (by unfold s;norm_num;omega))
  have cb : Cb (b+w*I) (be U V) := by
    rw [a,div_eq_mul_inv,←inv_pow]
    exact Cb.drop (inv_ne_zero nz) _
  obtain ⟨i,bi⟩ := t.beta hn fu fv
  obtain ⟨B,T,hB,hT,j,f⟩ := digits fb fi hu ab ⟨i,cb.trans bi⟩ hb
  by_cases l : d=1
  · left
    refine lead.trans (digits_low hB hT hu ?_ j ab)
    have l' : s=2 := by unfold s;omega
    have p : z=θ^2 := by unfold z;rw [l'];norm_num
    have q : θ^(2*s)=θ^4 := by rw [l'];norm_num
    change I=θ*u-1
    unfold I u
    rw [p,q]
    have kn:=θne
    field_simp
    linear_combination (θ^3+3-U)*θ3
  · right
    have p := h.pos
    have l' : s≤1 := by unfold s;omega
    have g' : R3.G I 4 := by
      have f' : R3.G (3*U-9) (4+6*s) :=
        ((v3.g.mul v.g).mono (by unfold s;omega)).sub (v9.g.mono (by omega))
      exact f'.div' (vz.pow 3) (by norm_num;omega)
    exact ⟨U,V,hn,fu,fv,t,v.congr e,lead,cb.symm.trans (f (digits_high hB hT j g'))⟩

end Next672.K6
end

end

section

noncomputable section
namespace Next672.K6
open NumberField Module
open scoped NumberField nonZeroDivisors
variable {U V a b x y z : M}

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
lemma fixed_cube_inj (fx : bar x=x) (fy : bar y=y) (ny : y≠0) (e : x^3=y^3) : x=y := by
  have h : (x-y)*(x^2+x*y+y^2)=0 := by linear_combination e
  rcases mul_eq_zero.mp h with p|p
  · exact sub_eq_zero.mp p
  have f : bar ((2*x+y)/y)=(2*x+y)/y := by simp [map_ofNat,fx,fy]
  have g : ((2*x+y)/y)^2= -3 := by field_simp;linear_combination 4*p
  exact (by decide : ¬(4:ℤ)∣6) (square_four f (by rw [g];exact v3.neg)) |>.elim

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
structure RootPair (U a b : M) : Prop where
  fa : bar a=a
  fb : bar b=b
  norm : a^2+3*b^2=U
  im : (b-1)*U=4*b^3-3

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
lemma Deq.pair (h : Deq U V) (hn : U≠0) (fu : bar U=U) (fv : bar V=V)
    (c : Cb (be U V) 1) : ∃ a b, RootPair U a b := by
  obtain ⟨z,_,e⟩ := c
  rw [one_mul] at e
  have n : z*bar z=U := by
    apply fixed_cube_inj (by simp [mul_comm]) fu hn
    rw [mul_pow,←map_pow,←e,h.product fu fv]
  let a:=(z+bar z)/2
  let b:=(z-bar z)/(2*w)
  have fa : bar a=a := by simp [a,map_ofNat];ring
  have fb : bar b=b := by simp [b,map_ofNat];ring
  have sz : z=a+w*b := by unfold a b;have := wne;field_simp;ring
  have bs : bar z=a-w*b := by
    rw [sz,map_add,fa,map_mul,barw,fb];ring
  have rn : a^2+3*b^2=U := by
    rw [bs,sz] at n
    linear_combination n+b^2*w2
  have eq : V+w*(3*U-9)=(a^3-9*a*b^2)+w*(3*a^2*b-3*b^3) := by
    change be U V=_
    rw [e,sz]
    linear_combination (3*a*b^2+w*b^3)*w2
  have p := im_recover fv (by simp [fu,map_ofNat]) (by simp [fa,fb,map_ofNat])
    (by simp [fa,fb,map_ofNat]) eq
  exact ⟨a,b,fa,fb,rn,by linear_combination -p/3-b*rn⟩

namespace RootPair
set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
lemma ne (h : RootPair U a b) : b-1≠0 := by
  intro e;have g:=h.im;rw [sub_eq_zero.mp e] at g;norm_num at g

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
lemma neg (h : RootPair U a b) : RootPair U (-a) b :=
  ⟨by rw [map_neg,h.fa],h.fb,by simpa using h.norm,h.im⟩

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
lemma turn (h : RootPair U a b) : RootPair U ((-a-3*b)/2) ((a-b)/2) := by
  refine ⟨by simp [h.fa,h.fb,map_ofNat],by simp [h.fa,h.fb,map_ofNat],?_,?_⟩
  · linear_combination h.norm
  · linear_combination h.im-(a-3*b)*h.norm/2

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
def back (b : M) := 1/(b-1)
set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
lemma nonzero (h : RootPair U a b) : back b≠0 := div_ne_zero one_ne_zero h.ne
set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
lemma fixed (h : RootPair U a b) : bar (back b)=back b := by simp [back,h.fb]

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
lemma point (h : RootPair U a b) : Eeq (back b) (a*back b) := by
  have n := h.ne
  unfold Eeq back
  field_simp
  linear_combination h.im+(b-1)*h.norm

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
def Push (U X : M) := U*X^2=X^3+12*X^2+12*X+4

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
lemma push (h : RootPair U a b) : Push U (back b) := by
  have n := h.ne
  unfold Push back
  field_simp
  linear_combination h.im
end RootPair

end Next672.K6
end

end
