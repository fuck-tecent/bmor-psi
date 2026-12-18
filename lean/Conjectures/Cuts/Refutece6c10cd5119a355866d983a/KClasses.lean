import Conjectures.Cuts.Refutece6c10cd5119a355866d983a.KPoint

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

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
def Fam (a b c x : M) := ∃ i j k : ℕ, Cb x (a^i*b^j*c^k)

namespace Fam
variable {a b c x y : M}

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
lemma a1 (a b c : M) : Fam a b c a := ⟨1,0,0,Cb.of_eq (by ring)⟩
set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
lemma a2 (a b c : M) : Fam a b c b := ⟨0,1,0,Cb.of_eq (by ring)⟩
set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
lemma a3 (a b c : M) : Fam a b c c := ⟨0,0,1,Cb.of_eq (by ring)⟩
set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
lemma one (a b c : M) : Fam a b c 1 := ⟨0,0,0,Cb.of_eq (by ring)⟩
set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
lemma cb (h : Fam a b c x) (e : Cb y x) : Fam a b c y := by
  obtain ⟨i,j,k,r⟩ := h
  exact ⟨_,_,_,e.trans r⟩
set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
lemma mul (h : Fam a b c x) (g : Fam a b c y) : Fam a b c (x*y) := by
  obtain ⟨i,j,k,r⟩ := h
  obtain ⟨i',j',k',r'⟩ := g
  exact ⟨i+i',j+j',k+k',(r.mul r').trans (Cb.of_eq (by simp only [pow_add];ring))⟩
set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
lemma pow (h : Fam a b c x) (n : ℕ) : Fam a b c (x^n) := by
  induction n with
  | zero => rw [pow_zero];exact one ..
  | succ n ih => rw [pow_succ];exact ih.mul h
set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
lemma sqrt (h : Fam a b c (x^2)) (nz : x≠0) : Fam a b c x := by
  have d := h.pow 2
  rw [←pow_mul] at d
  exact d.cb (Cb.fourth nz).symm

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
lemma reps (h : Fam a b c x) (ha : a≠0) (hb : b≠0) (hc : c≠0) :
    ∃ i j k : Fin 3, Cb x (a^i.val*b^j.val*c^k.val) := by
  obtain ⟨i,j,k,d⟩ := h
  exact ⟨⟨_,Nat.mod_lt i (by decide)⟩,⟨_,Nat.mod_lt j (by decide)⟩,⟨_,Nat.mod_lt k (by decide)⟩,
    d.trans (((Cb.reduce a ha i).mul (Cb.reduce b hb j)).mul (Cb.reduce c hc k))⟩
end Fam

variable {x y : M}
set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
abbrev First (x : M) := Fam 2 f (-p₀) x
set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
abbrev Dual (x : M) := Fam ζ ε H x

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
lemma firstqr : First (π₁*π₂) := by
  have h := ((Fam.a1 2 f (-p₀)).mul (Fam.a2 ..)).mul ((Fam.a3 ..).pow 2)
  apply h.cb
  have e : (π₁*π₂)*p₀^3=2*f*(-p₀)^2 := by rw [←two];ring
  exact (Cb.drop p₀ne _).symm.trans (Cb.of_eq e)

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
theorem Eeq.first (h : Eeq x y) (hx : x≠0) (fx : bar x=x) (fy : bar y=y) :
    First (al x y) := by
  obtain ⟨⟨a,b,c⟩,i,j,k,l,u,d⟩ := h.built hx
  rw [u (fun z => z),pow_zero,mul_one] at d
  have z := d.mul d.bar
  have w : bar (al x y)=al x y := by simp [al,map_ofNat,fx,fy]
  rw [w,←sq,map_mul,map_mul,map_mul,map_pow,map_pow,map_pow,barp₀,barπ₁,barπ₂] at z
  apply Fam.sqrt _ (h.nz hx)
  have p : First (p₀^2) := by
    convert (Fam.a3 2 f (-p₀)).pow 2 using 1;ring
  have q := (((Fam.a2 2 f (-p₀)).pow c.val).pow 2).mul (p.pow i)
  apply (q.mul (firstqr.pow (j+k))).cb
  apply z.trans
  apply Cb.of_eq
  have r : combo (a,b,c)*bar (combo (a,b,c))=(f^c.val)^2 := normpart ..
  rw [←r,pow_add,mul_pow,mul_pow];ring

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
def ratio (x : M) := x/bar x

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
lemma ratio_mul (x y : M) : ratio (x*y)=ratio x*ratio y := by
  rw [ratio,ratio,ratio,map_mul,mul_div_mul_comm]
set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
lemma ratio_pow (x : M) (n : ℕ) : ratio (x^n)=ratio x^n := by
  rw [ratio,ratio,map_pow,div_pow]
set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
lemma ratio_unit (h : x*bar x=1) : ratio x=x^2 := by
  have u : bar x≠0 := right_ne_zero_of_mul (by rw [h];exact one_ne_zero : x*bar x≠0)
  rw [ratio,div_eq_iff u,sq,mul_assoc,h,mul_one]
set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
lemma ratio_q : Dual (ratio π₁) := by
  apply ((Fam.a3 ζ ε H).pow 2).cb
  have g : H^2 = ratio π₁ * (π₁*π₂)^3 := by
    rw [ratio,barπ₁,H];have := π₂ne;field_simp
  rw [g];exact (Cb.drop (mul_ne_zero π₁ne π₂ne) _).symm
set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
lemma ratio_r : Dual (ratio π₂) := by
  apply (Fam.a3 ζ ε H).cb
  have g : H = ratio π₂ * (-π₁)^3 := by
    rw [ratio,barπ₂,H];have := π₁ne;field_simp
  rw [g];exact (Cb.drop (neg_ne_zero.mpr π₁ne) _).symm
set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
lemma ratio_f : Dual (ratio f) := by rw [ratio,barf,div_self fne];exact Fam.one ..
set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
lemma ratio_p : Dual (ratio p₀) := by rw [ratio,barp₀,div_self p₀ne];exact Fam.one ..
set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
lemma ratio_l : Dual (ratio ρ) := by
  rw [ratio,barρ,show ρ / -ρ= -1 by have := ρne;field_simp]
  exact (Fam.one ..).cb (Cb.refl _).neg

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
theorem Deq.dual (h : Deq x y) (hx : x≠0) (fx : bar x=x) (fy : bar y=y) :
    Dual (be x y) := by
  obtain ⟨⟨a,b,c⟩,i,j,k,l,_,d⟩ := h.built hx
  have z := d.div d.bar
  have w : bar (be x y)=y-K6.w*(3*x-9) := by simp [be,map_ofNat,fx,fy];ring
  apply Fam.sqrt _ (h.nz hx)
  have v : be x y * bar (be x y)=x^3 := by rw [w];exact h.prod
  have e : Cb (be x y ^ 2) (ratio (be x y)) := by
    have nz : bar (be x y)≠0 := by rw [map_ne_zero];exact h.nz hx
    exact ⟨x,hx,by rw [ratio,←v];field_simp⟩
  have g : Dual (ratio (combo (a,b,c)*p₀^i*π₁^j*π₂^k*ρ^l)) := by
    simp only [combo,combos,ratio_mul,ratio_pow,ratio_unit normζ,ratio_unit norm_eps]
    exact (((((((Fam.a1 ζ ε H).pow 2).pow _).mul (((Fam.a2 ..).pow 2).pow _)).mul
      (ratio_f.pow _)).mul (ratio_p.pow _)).mul (ratio_q.pow _)).mul (ratio_r.pow _) |>.mul
      (ratio_l.pow _)
  exact g.cb (e.trans z)
end Next672.K6
end

end

section

noncomputable section
namespace Next672.K6
open NumberField Module
open scoped NumberField nonZeroDivisors

variable {x y : M}
set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
theorem Cb.sig6 (h : Cb x y) (hx : Sign 6 x) (hy : R3.U y)
    (fx : K6.bar x=x) (fy : K6.bar y=y) : Sign 6 y := by
  have a := hx.unit (by decide)
  have v := h.fixed a.ne fx fy
  obtain ⟨u,hu,gu,e⟩ := v
  have f := R3.val hu
  have c := a.v.unq (e.symm ▸ hy.v.mul (f.pow 3))
  have d : R3.ord u=0 := by norm_num at c;omega
  rw [d] at f
  rw [e] at hx
  exact hx.dropR (sign_cube (Place.U.of_v f) gu) (by decide)

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
lemma nofirst_p (j k : Fin 3)
    (h : Sign 6 (f^j.val*(-p₀)^k.val)) : k=0 := by
  have a : R3.Cong 4 f 1 := f3v.g
  have z := (h.mono (by decide : (3:ℤ)≤6)).drop
    (Or.inl ((a.cube_plus (by decide) j.val).mono (by decide : (3:ℤ)≤4))) (by decide)
  have c : R3.Cong 2 (-p₀) 1 := p3v.g
  have u := z.yes ((c.cube_plus (by decide) k.val).mono (by decide)) (by decide)
  exact separate3 p3v (by decide) (by decide : (2:ℤ)<3) k 0 (by simpa using u)

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
lemma nofirst_f (j : Fin 3) (h : Sign 6 (f^j.val)) : j=0 := by
  have a : R3.Cong 4 f 1 := f3v.g
  have u := h.yes ((a.cube_plus (by decide) j.val).mono (by decide)) (by decide)
  exact separate3 f3v (by decide) (by decide : (4:ℤ)<6) j 0 (by simpa using u)

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
lemma first_reps (h : First x) (hx : Sign 6 x) (fx : bar x=x) :
    ∃ i : Fin 3, Cb x (2^i.val) := by
  obtain ⟨i,j,k,e⟩ := h.reps u2.ne fne (neg_ne_zero.mpr p₀ne)
  have u := ((u2.pow i.val).mul ((unitf R3).pow j.val)).mul (pu3.neg.pow k.val)
  have g := e.sig6 hx u fx (by simp [map_ofNat])
  rw [mul_assoc] at g
  have a : Sign 6 2 := .inr (by rw [Place.Cong,show (2:M)- -1=3 by ring];exact v3.g)
  have s := g.drop (a.pow (by decide) _) (by decide)
  have z := nofirst_p _ _ s
  subst k
  simp at s
  have w := nofirst_f _ s
  subst j
  exact ⟨i,by simpa using e⟩

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
def delta : M := ζ*ε*H
set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
lemma delta_ne : delta≠0 := mul_ne_zero (mul_ne_zero ζne εne) Hu3.ne

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
lemma dual_equalEK (i j k : Fin 3) (g : R3.Cong 2 (ζ^i.val*ε^j.val*H^k.val) 1) : j=k := by
  have a := (ζ3c.cube_plus (by decide) i.val).mono (by decide : (2:ℤ)≤3)
  have c := a.right ((unitε R3).pow j.val).reg
  rw [one_mul] at c
  have b := (c.right (Hu3.pow k.val).reg).symm.trans g
  have d := εH.cube_plus (by decide) k.val
  rw [mul_pow] at d
  exact separate3 ε3v (by decide) (by decide : (1:ℤ)<2) j k
    ((b.trans d.symm).mul_cancel (Hu3.pow _))

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
lemma dual_equalIJ (i j : Fin 3) (g : R2.Cong 1 (ζ^i.val*ε^j.val*H^j.val) 1) : i=j := by
  have a := e2c.pow (regε _) (regζ _) j.val
  have b := H2c.pow Hu2.reg (regζ _) j.val
  have c := (a.left ((regζ _).pow i.val)).mul b
    (((regζ _).pow _).mul ((regζ _).pow _)) (Hu2.reg.pow _)
  have d : ζ^j.val*ζ^j.val*ζ^j.val=1 := by
    rw [show ζ^j.val*ζ^j.val*ζ^j.val=(ζ^3)^j.val by ring,ζ3,one_pow]
  have t := c.symm.trans g
  have k := t.trans (show R2.Cong 1 1 (ζ^j.val*ζ^j.val*ζ^j.val) by rw [d];exact .refl ..)
  exact zeta_sep i j ((k.mul_cancel ((unitζ _).pow _)).mul_cancel ((unitζ _).pow _))

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
lemma dual_reps (h : Dual x) (h₃ : R3.Cong 2 x 1) (h₂ : R2.Cong 1 x 1) :
    ∃ i : Fin 3, Cb x (delta^i.val) := by
  obtain ⟨i,j,k,e⟩ := h.reps ζne εne Hu3.ne
  have g := e.same_p (h₂.unit R2.u1 (by decide))
    ((((unitζ _).pow _).mul ((unitε _).pow _)).mul (Hu2.pow _))
  have a : R3.Cong 1 ε 1 := ε3v.g
  have b : R3.Cong 1 H 1 := (H3c.mono (by decide)).trans (by
    rw [Place.Cong,show (1:M)-ρ-1= -ρ by ring];exact vr.g.neg)
  have c := (((ζ3c.mono (by decide : (1:ℤ)≤3)).cube_plus (by decide) i.val).mul_one
    (a.cube_plus (by decide) j.val) (by decide)).mul_one (b.cube_plus (by decide) k.val) (by decide)
  have p := e.same2 (h₃.unit R3.u1 (by decide)) (c.unit R3.u1 (by decide))
    ((h₃.mono (by decide)).trans c.symm)
  have jk := dual_equalEK _ _ _ (p.symm.trans h₃)
  subst k
  have ij := dual_equalIJ _ _ (g.symm.trans h₂)
  subst j
  exact ⟨i,by simpa only [delta,mul_pow] using e⟩

end Next672.K6
end

end
