import Conjectures.Cuts.Refutece6c10cd5119a355866d983a.KReturn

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

namespace RootPair
variable {U V x y a b : M} {d : ℤ}

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
lemma choose (h : RootPair U a b) (l : R3.G (back b) 2) (e : R3.Cong 6 (a*back b) 1) :
    ¬R3.Reg (back ((a-b)/2)) := by
  let X:=back b
  have nz : X≠0 := h.nonzero
  have s : X*b=X+1 := by unfold X back;have n:=h.ne;field_simp;ring
  have u : R3.U (al X (a*X)) := by
    have g : R3.Cong 6 (al X (a*X)) (1+1) :=
      e.add (Place.Cong.addG (v3.g.mul_reg (l.reg (by decide))) 1)
    rw [show (1:M)+1=2 by ring] at g
    exact g.unit u2 (by decide)
  have p : ((a-b)/2-1)*(2*al X (a*X))=X^2 := by
    apply mul_right_cancel₀ nz
    have r : al X (a*X)*(a*X-(3*X+1))=X^3 := h.point.prod
    linear_combination r-al X (a*X)*s
  have f : R3.G ((a-b)/2-1) 1 := by
    have v := u2.mul u
    have q := (l.pow' 2 (by decide : (1:ℤ)≤↑(2:ℕ)*2)).div_u v
    change R3.G (X^2/(2*al X (a*X))) 1 at q
    rwa [←p,mul_div_cancel_right₀ _ v.ne] at q
  intro t
  have j := f.mul_reg t
  rw [back,mul_one_div,div_self h.turn.ne] at j
  exact R3.u1.not_g j

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
theorem outer (h : RootPair U a b) :
    ∃ X Y d, Deep X Y d ∧ Push U X := by
  suffices g : ∃ A B, RootPair U A B ∧ ¬R3.Reg (back B) by
    obtain ⟨A,B,t,r⟩ := g
    have f : bar (A*back B)=A*back B := by rw [map_mul,t.fa,t.fixed]
    obtain ⟨d,hd,vx,vy⟩ := t.point.outside t.fixed f r
    exact ⟨_,_,d,⟨t.point,t.fixed,f,hd,vx,vy⟩,t.push⟩
  by_cases l : R3.Reg (back b)
  · have f : bar (a*back b)=a*back b := by rw [map_mul,h.fa,h.fixed]
    obtain ⟨u,v⟩ := h.point.integral h.fixed f l
    rcases v with q|q
    · exact ⟨_,_,h.turn,h.choose u q⟩
    · exact ⟨_,_,h.neg.turn,h.neg.choose u (by simpa using q.neg)⟩
  exact ⟨_,_,h,l⟩

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
lemma v12 : R3.V 12 6 := by rw [show (12:M)=3*4 by ring];exact v3.mulU u4
set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
lemma Push.compare (h : Deep x y d) (g : Push U x) :
    R3.V U (-4*d) ∧ R3.Cong 4 (U/θ^(2*(-d))) (normX x d) := by
  have l := h.pos
  have e : (U-x)*x^2=12*x^2+12*x+4 := by unfold Push at g;linear_combination g
  have f : R3.G ((U-x)*x^2) (-12*d+4) := by
    rw [e]
    exact ((v12.g.mul' (h.vx.g.pow 2) (by norm_num;omega)).add
      (v12.g.mul' h.vx.g (by omega))).add (u4.reg.g.mono (by omega))
  have c : R3.Cong (-4*d+4) U x := by
    have a := f.div' (h.vx.pow 2) (by norm_num;omega :
      -4*d+4≤ -12*d+4-↑(2:ℕ)*(-4*d))
    rwa [mul_div_cancel_right₀ _ (pow_ne_zero _ h.nx)] at a
  refine ⟨c.val h.vx (by omega),?_⟩
  have j := c.g.mul' (zθ (2*d)).g (by omega : (4:ℤ)≤ -4*d+4+2*(2*d))
  rw [sub_mul] at j
  rw [mul_neg,zpow_neg,div_inv_eq_mul]
  exact j

end RootPair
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
private theorem down (n : ℕ) : ∀ {x y : M} {d : ℤ}, d≤(n:ℤ) → Deep x y d →
    R3.Cong 4 (normX x d) (1+θ) := by
  induction n with
  | zero =>
    intro x y d le h
    have := h.pos
    omega
  | succ n ih =>
    intro x y d le h
    rcases h.level with c|⟨U,V,nz,fu,fv,r,v,l,c⟩
    · exact c
    obtain ⟨a,b,p⟩ := r.pair nz fu fv c
    obtain ⟨X,Y,k,t,e⟩ := p.outer
    obtain ⟨q,u⟩ := e.compare t
    have f := q.unq v
    rw [show 3-d= -k by omega] at l
    exact l.trans (u.trans (ih (by omega) t))

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
theorem Deep.digits {x y : M} {d : ℤ} (h : Deep x y d) :
    R3.Cong 4 (normX x d) (1+θ) := down d.toNat (by omega) h

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
theorem Deep.forbid {x y : M} {d : ℤ} (h : Deep x y d) :
    ¬R3.Cong 4 (normX x d) (1-θ) := by
  intro f
  have g := (h.digits.symm.trans f).g
  rw [show (1:M)+θ-(1-θ)=2*θ by ring] at g
  have := (vθ.Umul u2).le g
  omega
end Next672.K6
end

end

section

noncomputable section
namespace Next672.K6
open NumberField Module
open scoped NumberField nonZeroDivisors
variable {X Y A B m z : M} {d : ℤ}

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
lemma chord (p : Eeq X Y) (q : Eeq A B) (n : X-A≠0) (e : m*(X-A)=Y+B) :
    Eeq (m^2-9-X-A) (-Y-m*(m^2-9-X-A-X)) := by
  unfold Eeq at *
  have h : m*(Y-B)=X^2+X*A+A^2+9*(X+A)+6 := by
    apply mul_right_cancel₀ n
    linear_combination (Y-B)*e+p-q
  linear_combination p+(m^2-9-X-A-X)*(h-m*e)

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
lemma near_neg : R3.U (1-θ) := Place.U.of_v (R3.u1.v.sub vθ.g (by decide))
set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
lemma near_pos : R3.U (1+θ) := R3.u1.addG vθ.g (by decide)
set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
lemma near_mul : R3.Cong 4 ((1+θ)*(1-θ)) 1 := by
  rw [Place.Cong,show (1+θ)*(1-θ)-1= -(θ^2) by ring]
  exact (vθ.g.pow 2).neg

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
lemma norm_forbid (p : Eeq X Y) (fx : bar X=X) (fy : bar Y=Y)
    (hd : 0<d) (c : R3.Cong 4 (normX X d) (1-θ)) : False := by
  have r := c.unit near_neg (by decide)
  have n : X≠0 := left_ne_zero_of_mul r.ne
  have v := R3.val n
  have e := (v.mul (zθ (2*d))).unq r.v
  obtain ⟨k,hk,u,w⟩ := p.outside fx fy (fun s => by have := v.le s.g;omega)
  have a := v.unq u
  rw [show k=d by omega] at u w
  exact (show Deep X Y d from ⟨p,fx,fy,hd,u,w⟩).forbid c

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
theorem separation (p : Eeq X Y) (q : Eeq A B)
    (fx : bar X=X) (fy : bar Y=Y) (fa : bar A=A) (fb : bar B=B)
    (rx : R3.Reg X) (ra : R3.Reg A)
    (cy : R3.Cong 6 Y 1) (cb : R3.Cong 6 B 1)
    (hd : 0<d) (l : X-A=z*θ^d) (cz : R3.Cong 4 (z^2) (1+θ)) : False := by
  have uz := sq_unit (cz.unit near_pos (by decide))
  have n : X-A≠0 := by rw [l];exact mul_ne_zero uz.ne (zθ_ne _)
  let m:=(Y+B)/(X-A)
  have fm : bar m=m := by simp [m,fx,fy,fa,fb]
  have g : m*(X-A)=Y+B := div_mul_cancel₀ _ n
  have a := chord p q n g
  apply norm_forbid a (by simp [fm,map_ofNat,fx,fa]) (by simp [fm,map_ofNat,fx,fy,fa]) hd
  have t : R3.Cong 4 ((Y+B)^2) 1 := by
    have u := cy.add cb
    rw [show (1:M)+1=2 by ring] at u
    apply ((u.pow (u.reg (by decide) u2.reg) u2.reg 2).mono (by decide)).trans
    rw [Place.Cong,show (2:M)^2-1=3 by ring]
    exact v3.g.mono (by decide)
  have c : R3.Cong 4 ((m*θ^d)^2) (1-θ) := by
    apply Place.Cong.mul_cancel (z:=z^2) _ (uz.pow 2)
    rw [←mul_pow,mul_assoc,mul_comm (θ^d),←l,g,mul_comm (1-θ)]
    exact t.trans (((cz.right near_neg.reg).trans near_mul).symm)
  apply Place.Cong.trans _ c
  rw [Place.Cong,normX,mul_pow m,zθ_pow,show d*↑(2:ℕ)=2*d by norm_num;ring,
    show (m^2-9-X-A)*θ^(2*d)-m^2*θ^(2*d)= -(9+X+A)*θ^(2*d) by ring]
  exact (((v9.g.reg (by decide)).add rx).add ra).neg.mul_g ((zθ _).g.mono (by omega))
end Next672.K6
end

end

section

noncomputable section
namespace Next672.K6
open NumberField Module
open scoped NumberField nonZeroDivisors

variable {x y u : M} {k : ℤ}
set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
def ex (x : M) := x*θ/(x-θ)^2

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
lemma ex_unit (g : R3.Cong 4 x 2) : R3.U (x-θ) :=
  Place.U.of_v ((g.unit u2 (by decide)).v.sub vθ.g (by decide))

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
lemma ex_reg (g : R3.Cong 4 x 2) : R3.Reg (ex x) := by
  unfold ex
  rw [div_eq_mul_inv]
  exact ((g.reg (by decide) u2.reg).mul (regθ R3)).mul ((ex_unit g).pow 2).inv.reg

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
lemma ex_fixed (f : bar x=x) : bar (ex x)=ex x := by simp [ex,f]

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
lemma sextic_image (g : R3.Cong 4 x 2) (fx : bar x=x) (fy : bar y=y)
    (e : y^2=x^6-3*x^3+9) :
    ∃ Y, Eeq (ex x) Y ∧ bar Y=Y ∧ R3.Cong 6 Y 1 := by
  let Y:=y/(x-θ)^3
  have f : bar Y=Y := by simp [Y,fx,fy]
  have p : Eeq (ex x) Y := by
    have n := (ex_unit g).ne
    unfold Eeq Y ex
    field_simp
    linear_combination e+(x^3-3-θ^3)*θ3
  rcases (p.integral (ex_fixed fx) f (ex_reg g)).2 with c|c
  · exact ⟨_,p,f,c⟩
  · exact ⟨_,p.neg,by rw [map_neg,f],by simpa using c.neg⟩

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
lemma xp (g : R3.Cong 4 x 2) : R3.Cong 4 (x-θ) (-(1+θ)) := by
  apply (g.sub (.refl _ _ θ)).trans
  rw [Place.Cong,show (2:M)-θ- -(1+θ)=3 by ring]
  exact v3.g.mono (by decide)

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
lemma xq (g : R3.Cong 4 x 2) : R3.Cong 4 ((θ^2-2*x)^2) 1 := by
  have p : R3.Cong 4 (θ^2-2*x) (-1) := by
    apply ((Place.Cong.refl _ _ (θ^2)).sub (g.left u2.reg)).trans
    rw [Place.Cong,show θ^2-2*2- -1=θ^2-3 by ring]
    exact (vθ.g.pow 2).sub (v3.g.mono (by decide))
  simpa only [show (-1:M)^2=1 by ring] using p.pow (p.reg (by decide) R3.r1.neg) R3.r1.neg 2

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
lemma np_cube : R3.Cong 4 ((1+θ)^3) 1 := by
  rw [Place.Cong,show (1+θ)^3-1=3*(θ+θ^2)+θ^3 by ring]
  exact ((v3.g.mul_reg ((regθ R3).add ((regθ R3).pow 2))).mono (by decide)).add
    (vθ.g.pow' 3 (by decide))

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
lemma xden (g : R3.Cong 4 x 2) :
    R3.Cong 4 (((x-θ)^2*(2-θ)^2)^2*(1+θ)) 1 := by
  have t : R3.Cong 4 (2:M) 2 := .refl ..
  have a := (xp g).pow (ex_unit g).reg near_pos.neg.reg 2
  have b := (xp t).pow (ex_unit t).reg near_pos.neg.reg 2
  have c := a.mul b (near_pos.neg.reg.pow 2) ((ex_unit t).reg.pow 2)
  have r := (near_pos.neg.reg.pow 2).mul (near_pos.neg.reg.pow 2)
  apply ((c.pow (c.reg (by decide) r) r 2).right near_pos.reg).trans
  rw [show ((-(1+θ))^2*(-(1+θ))^2)^2*(1+θ)=((1+θ)^3)^3 by ring]
  exact np_cube.cube_plus (by decide) 3

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
lemma ex_gap (g : R3.Cong 4 x 2) (e : x-2=u*θ^k) (c : R3.Cong 4 (u^2) 1) :
    ∃ z, ex x-ex 2=z*θ^(k+1) ∧ R3.Cong 4 (z^2) (1+θ) := by
  have h := ex_unit g
  have t := ex_unit (show R3.Cong 4 2 2 from .refl ..)
  let D:=(x-θ)^2*(2-θ)^2
  have v : R3.U D := (h.pow 2).mul (t.pow 2)
  let z:=u*(θ^2-2*x)/D
  refine ⟨z,?_,?_⟩
  · have := h.ne;have := t.ne
    unfold ex z D
    rw [zpow_add₀ θne,zpow_one]
    field_simp
    linear_combination θ*(θ^2-2*x)*e
  · apply Place.Cong.mul_cancel (z:=D^2) _ (v.pow 2)
    rw [←mul_pow,show z*D=u*(θ^2-2*x) by unfold z;rw [div_mul_cancel₀ _ v.ne],
      mul_pow,mul_comm (1+θ)]
    exact (c.mul_one (xq g) (by decide)).trans (xden g).symm

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
theorem sextic_gap (g : R3.Cong 4 x 2) (fx : bar x=x) (fy : bar y=y)
    (p : y^2=x^6-3*x^3+9) (hk : 0≤k) (e : x-2=u*θ^k)
    (c : R3.Cong 4 (u^2) 1) : False := by
  have t : R3.Cong 4 (2:M) 2 := .refl ..
  have f : bar 2=2 := by simp [map_ofNat]
  obtain ⟨Y,hY,fY,cY⟩ := sextic_image g fx fy p
  obtain ⟨B,hB,fB,cB⟩ := sextic_image t f (y:=7) (by simp [map_ofNat]) (by norm_num)
  obtain ⟨z,l,d⟩ := ex_gap g e c
  exact separation hY hB (ex_fixed fx) fY (ex_fixed f) fB (ex_reg g) (ex_reg t) cY cB
    (by omega) l d

end Next672.K6
end

end
