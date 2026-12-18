import Conjectures.Cuts.Refutece6c10cd5119a355866d983a.KClasses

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

variable {P : Place} {x y z u v : M} {n m : ℤ}

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
lemma pow_v (k : ℕ) (hk : k≠0) (e : P.V (x^k) n) :
    ∃ b : ℤ, P.V x b ∧ k*b=n := by
  have nz : x≠0 := by intro h;apply e.ne;rw [h,zero_pow hk]
  exact ⟨_,P.val nz,((P.val nz).pow k).unq e⟩
set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
lemma pow_g (k : ℕ) (_hk : k≠0) (e : P.G (x^k) n) (l : ∀ b : ℤ, n≤k*b → m≤b) :
    P.G x m := by
  by_cases z : x=0
  · rw [z];exact P.g0 _
  have v:=P.val z
  exact v.g.mono (l _ ((v.pow k).le e))
set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
lemma square_four (f : bar y=y) (h : R3.V (y^2) n) : (4:ℤ)∣n := by
  obtain ⟨b,v,e⟩ := pow_v 2 (by decide) h
  obtain ⟨r,hr⟩ := even_fixed v f
  norm_num at e
  omega
set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
lemma V_sqReg (h : P.Reg (x^2)) : P.Reg x :=
  (pow_g 2 (by decide) h.g (m:=0) (by intro b u;norm_num at u;omega)).reg le_rfl
set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
lemma sq_unit (h : P.U (x^2)) : P.U x := by
  obtain ⟨b,v,e⟩ := pow_v 2 (by decide) h.v
  apply Place.U.of_v
  exact v.congr (by norm_num at e;omega)
set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
lemma v6 : R3.V 6 6 := by rw [show (6:M)=3*2 by ring];exact v3.mulU u2
set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
lemma v9 : R3.V 9 12 := by rw [show (9:M)=3*3 by ring];exact v3.mul v3
set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
lemma vw : R3.V w 3 := vr.pow 3
set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
lemma v27 : R3.V 27 18 := by rw [show (27:M)=3^3 by ring];exact v3.pow 3
set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
lemma C6_neg (h : R3.U x) : ¬R3.Cong 1 (x^2) (-1) := by
  have g : R3.Cong 1 (x^2) 1 := by
    rcases sign3 h with r|r
    · exact r.cube_plus (by decide) _
    · simpa only [show (-1:M)^2=1 by ring] using r.pow h.reg R3.r1.neg 2
  intro e
  have d := (g.symm.trans e).g
  rw [show (1:M)- -1=2 by ring] at d
  exact u2.not_g d

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
lemma sign_sq (h : Sign 6 (y^2)) : Sign 6 y := by
  have u := sq_unit (h.unit (by decide))
  rcases h with e|e
  · have h1 := e.g
    rw [show y^2-1=(y-1)*(y+1) by ring] at h1
    rcases sign3 u with g|g
    · have k : R3.U (y+1) := by rw [show y+1=2+(y-1) by ring];exact u2.addG g.g (by decide)
      exact .inl (by simpa [Place.Cong,mul_div_cancel_right₀ _ k.ne] using h1.div_u k)
    · have k : R3.U (y-1) := by rw [show y-1= -2+(y- -1) by ring];exact u2.neg.addG g.g (by decide)
      have d := h1.div_u k
      rw [mul_div_cancel_left₀ _ k.ne] at d
      exact .inr (by simpa [Place.Cong] using d)
  · exact (C6_neg u (e.mono (by decide))).elim

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
lemma fixed_cases (h : R3.Reg x) (fx : bar x=x) : R3.G x 2 ∨ R3.U x := by
  rcases h.cases with l|l
  · exact .inl (raise_fixed l fx (by decide))
  · exact .inr l

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
lemma sing_zero (h : y^2=3-9*z+6*z^2+z^3) (fy : bar y=y) (g : R3.G z 4) : False := by
  have v : R3.V (y^2) 6 := by
    rw [h]
    exact ((v3.sub (v9.g.mul g) (by decide)).add (v6.g.mul (g.pow 2)) (by decide)).add
      (g.pow 3) (by decide)
  exact (by decide : ¬(4:ℤ)∣6) (square_four fy v)

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
lemma sing_unit (h : y^2=3-9*z+6*z^2+z^3) (fy : bar y=y) (fz : bar z=z)
    (g : R3.V z 2) : False := by
  have q := Place.U.of_v (g.div vθ)
  have e : 3*(z/θ)^3=z^3 := by
    rw [div_pow,θ3];field_simp
  rcases sign_cube q (by rw [map_div₀,fz,barθ]) with u|u
  · have c := v3.g.mul u.g
    rw [mul_sub,e,mul_one] at c
    have v : R3.V (y^2) 6 := by
      rw [h,show (3:M)-9*z+6*z^2+z^3=6+(z^3-3)-9*z+6*z^2 by ring]
      exact ((v6.add c (by decide)).sub (v9.g.mul g.g) (by decide)).add
        (v6.g.mul (g.g.pow 2)) (by decide)
    exact (by decide : ¬(4:ℤ)∣6) (square_four fy v)
  · have c := v3.g.mul u.g
    rw [mul_sub,e,mul_neg,mul_one] at c
    have v : R3.V (y^2) 10 := by
      rw [h,show (3:M)-9*z+6*z^2+z^3=6*z^2+(z^3- -3)-9*z by ring]
      exact (((v6.mul (g.pow 2)).congr (by decide : (6:ℤ)+↑(2:ℕ)*2=10)).add c
        (by decide)).sub (v9.g.mul g.g) (by decide)
    exact (by decide : ¬(4:ℤ)∣10) (square_four fy v)

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
lemma nonsing (h : Eeq x y) (fx : bar x=x) (fy : bar y=y) (l : R3.Cong 2 x (-1)) : False := by
  let z:=x- -1
  have f : bar z=z := by simp [z,fx]
  have e : y^2=3-9*z+6*z^2+z^3 := by rw [h];unfold z;ring
  by_cases g : R3.G z 3
  · exact sing_zero e fy (raise_fixed g f (by decide))
  exact sing_unit e fy f (Place.exact_of l.g g)

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
lemma Eeq.integral (h : Eeq x y) (fx : bar x=x) (fy : bar y=y) (l : R3.Reg x) :
    R3.G x 2 ∧ Sign 6 y := by
  have c : R3.Cong 6 ((3*x+1)^2) 1 :=
    (Place.Cong.addG (v3.g.mul_reg l) 1).cube_plus (by decide) 2
  rcases fixed_cases l fx with u|u
  · refine ⟨u,sign_sq (.inl ?_)⟩
    rw [h];exact (Place.Cong.addG (u.pow' 3 (by decide)) _).trans c
  rcases sign_fixed u fx with g|g
  · have e : R3.Cong 1 (y^2) (-1) := by
      rw [h]
      have p := (g.cube_plus (by decide) 3).mono (by decide : (1:ℤ)≤2)
      apply (p.add (c.mono (by decide))).trans
      rw [Place.Cong,show (1:M)+1- -1=3 by ring]
      exact v3.g.mono (by decide)
    exact (C6_neg (sq_unit (e.unit R3.u1.neg (by decide))) e).elim
  · exact (nonsing h fx fy g).elim

end Next672.K6
end

end

section

noncomputable section
namespace Next672.K6
open NumberField Module
open scoped NumberField nonZeroDivisors

variable {P : Place} {x y z A B : M} {n : ℤ}

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
lemma negative_val (e : y^2=x^3+(A*x+B)^2) (a : P.Reg A) (b : P.Reg B)
    (v : P.V x n) (l : n<0) : ∃ d : ℤ, 0<d ∧ P.V x (-2*d) ∧ P.V y (-3*d) := by
  have r : P.G (A*x+B) n := (a.mul_g v.g).add (b.g.mono l.le)
  have k : P.V (y^2) (3*n) := by
    rw [e]
    exact ((v.pow 3).congr (by norm_num)).add (r.pow 2) (by norm_num;omega)
  obtain ⟨m,w,u⟩ := pow_v 2 (by decide) k
  norm_num at u
  exact ⟨n-m,by omega,v.congr (by omega),w.congr (by omega)⟩

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
lemma Eeq.outside (h : Eeq x y) (_fx : bar x=x) (fy : bar y=y) (r : ¬R3.Reg x) :
    ∃ d : ℤ, 0<d ∧ R3.V x (-4*d) ∧ R3.V y (-6*d) := by
  have nx : x≠0 := fun e => r (e.symm ▸ R3.r0)
  have v := R3.val nx
  have l : R3.ord x<0 := by by_contra! u;exact r (v.g.reg u)
  obtain ⟨d,u,a,b⟩ := negative_val (A:=3) (B:=1) h (v3.g.reg (by decide)) R3.r1 v l
  obtain ⟨k,hk⟩ := even_fixed b fy
  have ev : Even d := Int.even_iff.mpr (by omega)
  obtain ⟨m,um⟩ := ev
  exact ⟨m,by omega,a.congr (by omega),b.congr (by omega)⟩

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
lemma Eeq.neg (h : Eeq x y) : Eeq x (-y) := by unfold Eeq;rw [neg_sq];exact h

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
lemma Eeq.al_sign (_h : Eeq x y) (g : R3.Reg x) (r : R3.Cong 6 y 1) :
    Sign 6 (al x y) := by
  right
  rw [Place.Cong,show al x y - -1=(y-1)+(3*x+3) by unfold al;ring]
  exact r.g.add ((v3.g.mul_reg g).add v3.g)

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
lemma Eeq.frac_scale (h : Eeq x y) (fx : bar x=x) (fy : bar y=y)
    (r : ¬R3.Reg x) :
    ∃ z : M, z≠0 ∧ bar z=z ∧ Sign 6 (al x y*z^3) := by
  obtain ⟨d,u,a,b⟩ := h.outside fx fy r
  let z:=θ^d
  have nz : z≠0 := zpow_ne_zero _ θne
  have fz : bar z=z := by rw [show z=θ^d from rfl,map_zpow₀,barθ]
  have vz : R3.V z (2*d) := (vθ.zpow d).congr (by ring)
  have ax : R3.U (x*z^2) := Place.U.of_v ((a.mul (vz.pow 2)).congr (by norm_num;ring))
  have d0 : R3.G ((3*x+1)*z^3) 6 := by
    rw [show (3*x+1)*z^3=3*(x*z^2)*z+z^3 by ring]
    exact ((v3.g.mul_reg ax.reg).mul_reg (vz.g.reg (by omega))).add
      (vz.g.pow' 3 (by norm_num;omega))
  have c : R3.Cong 6 ((y*z^3)^2) ((x*z^2)^3) := by
    rw [Place.Cong,show (y*z^3)^2-(x*z^2)^3=((3*x+1)*z^3)^2 by rw [mul_pow y,h];ring]
    exact d0.pow' 2 (by decide)
  have g : Sign 6 (y*z^3) := sign_sq
    ((show Sign 6 ((x*z^2)^3) from sign_cube ax (by rw [map_mul,map_pow,fx,fz])).of_cong c.symm)
  refine ⟨z,nz,fz,g.of_cong ?_⟩
  rw [al,add_mul]
  exact (Place.Cong.Gadd d0 _).symm

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
lemma al_fixed (fx : bar x=x) (fy : bar y=y) : bar (al x y)=al x y := by
  simp [al,fx,fy,map_ofNat]

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
theorem Eeq.alpha (h : Eeq x y) (hx : x≠0) (fx : bar x=x) (fy : bar y=y) :
    ∃ i : Fin 3, Cb (al x y) (2^i.val) := by
  by_cases g : R3.Reg x
  · rcases (h.integral fx fy g).2 with r|r
    · exact first_reps (h.first hx fx fy) (h.al_sign g r) (al_fixed fx fy)
    · have f : bar (-y)= -y := by rw [map_neg,fy]
      obtain ⟨i,e⟩ := first_reps (h.neg.first hx fx f)
        (h.neg.al_sign g (by simpa using r.neg)) (al_fixed fx f)
      have p : al x y * al x (-y)=(-x)^3 := by
        rw [show al x (-y)= -(y-(3*x+1)) by unfold al;ring,mul_neg,h.prod];ring
      have a : Cb (al x y) (al x (-y)^2) := by
        have nz := h.neg.nz hx
        exact ⟨-x/al x (-y),div_ne_zero (neg_ne_zero.mpr hx) nz,
          by rw [div_pow,p.symm];field_simp⟩
      refine ⟨⟨_,Nat.mod_lt (i.val*2) (by decide)⟩,?_⟩
      have c := a.trans (e.pow 2)
      rw [←pow_mul] at c
      exact c.trans (Cb.reduce _ u2.ne _)
  · obtain ⟨z,hz,fz,sg⟩ := h.frac_scale fx fy g
    obtain ⟨i,e⟩ := first_reps ((h.first hx fx fy).cb (Cb.drop hz _)) sg
      (by rw [map_mul,map_pow,fz,al_fixed fx fy])
    exact ⟨_,(Cb.drop hz _).symm.trans e⟩

end Next672.K6
end

end
