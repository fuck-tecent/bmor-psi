import Conjectures.Cuts.Refutece6c10cd5119a355866d983a.KAlpha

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

variable {x y : M} {k n : ℤ} {P : Place}
set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
lemma Deq.sq (h : Deq x y) : y^2 = x^3-243+162*x-27*x^2 := by
  rw [h,mul_pow,w2];ring
set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
lemma v162 : R3.V 162 24 := by
  rw [show (162:M)=3^4*2 by ring];exact (v3.pow 4).mulU u2
set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
lemma v243 : R3.V 243 30 := by
  rw [show (243:M)=3^5 by ring];exact v3.pow 5

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
lemma Deq.small (h : Deq x y) (fx : bar x=x) (fy : bar y=y) (v : R3.V x (2*k)) :
    k ≤ 4 := by
  by_contra! l
  have g : R3.G (27*x^2) 38 := v27.g.mul' (v.g.pow 2) (by norm_num;omega)
  have r (t : R3.V (x^3-243) 30) : False := by
    have a : R3.V (y^2) 30 := by
      rw [h.sq]
      exact (t.add (v162.g.mul v.g) (by omega)).sub g (by decide)
    exact (by decide : ¬(4:ℤ)∣30) (square_four fy a)
  by_cases hk : k=5
  · subst k
    have u := Place.U.of_v ((v.div (vθ.pow 5)).congr (by decide))
    have d : (x/θ^5)^3 * 243=x^3 := by
      rw [div_pow,show (θ^5)^3=(θ^3)^5 by ring,θ3];norm_num
    rcases sign_cube u (by simp [fx]) with j|j
    · have a := j.g.mul v243.g
      rw [sub_mul,d,one_mul] at a
      have b : R3.V (y^2) 34 := by
        rw [h.sq]
        exact ((v162.mul v).add' a (by decide)).sub g (by decide)
      exact (by decide : ¬(4:ℤ)∣34) (square_four fy b)
    · have a := j.g.mul v243.g
      rw [sub_mul,d,neg_mul,one_mul] at a
      apply r
      rw [show x^3-243= -(243*2)+(x^3- -243) by ring]
      exact (v243.mulU u2).neg.add a (by decide)
  apply r
  exact v243.sub' (v.g.pow 3) (by norm_num;omega)

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
lemma bebar (fx : bar x=x) (fy : bar y=y) : bar (be x y)=y-w*(3*x-9) := by
  simp [be,fx,fy,map_ofNat];ring
set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
lemma Deq.product (h : Deq x y) (fx : bar x=x) (fy : bar y=y) :
    be x y * bar (be x y)=x^3 := by rw [bebar fx fy];exact h.prod
set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
lemma Deq.valuations (h : Deq x y) (hx : x≠0) (fx : bar x=x) (fy : bar y=y)
    (st : P.Stable) : ∃ k : ℤ, P.V x (2*k) ∧ P.V (be x y) (3*k) := by
  have r := P.val (h.nz hx)
  have v := r.mul (r.bar st)
  rw [h.product fx fy] at v
  have u := P.val hx
  have e := v.unq (u.pow 3)
  norm_num at e
  exact ⟨P.ord (be x y)-P.ord x,u.congr (by omega),r.congr (by omega)⟩

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
lemma ratio_cong (h : P.V (bar x) k) (g : P.G (x-bar x) (k+n)) :
    P.Cong n (ratio x) 1 := by
  rw [Place.Cong,ratio,div_sub_one h.ne]
  exact g.div' h (by omega)

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
lemma Deq.r3 (h : Deq x y) (hx : x≠0) (fx : bar x=x) (fy : bar y=y) :
    R3.Cong 2 (ratio (be x y)) 1 := by
  obtain ⟨d,v,r⟩ := h.valuations hx fx fy st3
  have l := h.small fx fy v
  apply ratio_cong (r.bar st3)
  rw [bebar fx fy,show be x y-(y-w*(3*x-9))=2*w*(3*x)-2*w*9 by unfold be;ring]
  have j := vw.Umul u2
  exact (j.g.mul' (v3.g.mul v.g) (by omega)).sub (j.g.mul' v9.g (by omega))

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
lemma Deq.r2 (h : Deq x y) (hx : x≠0) (fx : bar x=x) (fy : bar y=y) :
    R2.Cong 1 (ratio (be x y)) 1 := by
  obtain ⟨d,v,r⟩ := h.valuations hx fx fy st2
  have g := r.bar st2
  have e : be x y-bar (be x y) = 2*w*(3*x-9) := by rw [bebar fx fy];unfold be;ring
  have j := vtwo2.mulU (w2c.unit R2.u1 (by decide))
  have b : R2.U 9 := by rw [show (9:M)=3*3 by ring];exact uthree2.mul uthree2
  have a := v.Umul uthree2
  by_cases l : 0<d
  · have s := j.mul (b.v.sub' a.g (by omega))
    rw [←e] at s
    have := s.le (r.g.sub g.g)
    omega
  apply ratio_cong g
  rw [e]
  exact j.g.mul' (a.g.sub (b.reg.g.mono (by omega))) (by omega)

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
theorem Deq.beta (h : Deq x y) (hx : x≠0) (fx : bar x=x) (fy : bar y=y) :
    ∃ i : Fin 3, Cb (be x y) (delta^i.val) := by
  have e : Cb (be x y ^ 2) (ratio (be x y)) := by
    have nz : bar (be x y)≠0 := by rw [map_ne_zero];exact h.nz hx
    exact ⟨x,hx,by rw [ratio,←h.product fx fy];field_simp⟩
  obtain ⟨i,hi⟩ := dual_reps (((h.dual hx fx fy).pow 2).cb e.symm) (h.r3 hx fx fy) (h.r2 hx fx fy)
  have g := (e.trans hi).pow 2
  rw [←pow_mul,←pow_mul] at g
  exact ⟨⟨i.val*2 % 3,by omega⟩,(Cb.fourth (h.nz hx)).symm.trans (g.trans (Cb.reduce _ delta_ne _))⟩

end Next672.K6
end

end

section

noncomputable section
namespace Next672.K6
open NumberField Module
open scoped NumberField nonZeroDivisors

variable {x y z a b c : M} {d n m : ℤ}

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
lemma zθ (n : ℤ) : R3.V (θ^n) (2*n) := (vθ.zpow _).congr (by ring)
set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
lemma zθ_fix (n : ℤ) : bar (θ^n)=θ^n := by simp
set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
lemma zθ_ne (n : ℤ) : θ^n≠0 := zpow_ne_zero _ θne
set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
lemma zθ_mul (n m : ℤ) : θ^n*θ^m=θ^(n+m) := (zpow_add₀ θne ..).symm
set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
lemma zθ_div (n m : ℤ) : θ^n/θ^m=θ^(n-m) := (zpow_sub₀ θne ..).symm
set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
lemma zθ_pow (n : ℤ) (k : ℕ) : (θ^n)^k=θ^(n*(k:ℤ)) := by rw [zpow_mul,zpow_natCast]

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
lemma read3 (ha : R3.Reg a) (fa : bar a=a) (g : R3.Cong 1 (a^3) 1) :
    R3.Cong 6 (a^3) 1 := by
  have u : R3.U a := by
    rcases ha.cases with h|h
    · exact ((g.unit R3.u1 (by decide)).not_g (h.pow' 3 (by decide))).elim
    · exact h
  exact (show Sign 6 (a^3) from sign_cube u fa).yes g (by decide)

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
lemma no_cube_two (fa : bar a=a) (h : R3.Cong 10 (a^3) 2) : False := by
  have t := h.unit u2 (by decide)
  obtain ⟨j,v,l⟩ := pow_v 3 (by decide) t.v
  have ua := Place.U.of_v (v.congr (by norm_num at l;omega))
  have neg : R3.Cong 2 a (-1) := by
    rcases sign_fixed ua fa with g|g
    · have d := ((g.cube_plus (by decide) 3).symm.trans (h.mono (by decide))).g
      rw [show (1:M)-2= -1 by ring] at d
      exact (R3.u1.neg.not_g (d.mono (by decide))).elim
    · exact g
  let z := (a+1)/θ
  have fz : bar z=z := by simp [z,fa]
  have rz : R3.Reg z := by
    have r : R3.G (a+1) 2 := by simpa [Place.Cong] using neg
    exact (r.div vθ).reg (by decide)
  have e : a= -1+θ*z := by unfold z;rw [mul_div_cancel₀ _ θne];ring
  have r : R3.G (z^3-1+θ*z-θ^2*z^2) 4 := by
    have u : a^3-2=3*(z^3-1+θ*z-θ^2*z^2) := by
      rw [e];linear_combination z^3*θ3
    have k := h.g.div' v3 (by decide : (4:ℤ)≤10-6)
    rw [u,mul_div_cancel_left₀ _ v3.ne] at k
    exact k
  have k : R3.G (z^3-1+θ*z) 4 := by
    simpa using r.add ((vθ.g.pow' 2 (by decide : (4:ℤ)≤↑(2:ℕ)*2)).mul_reg (rz.pow 2))
  have g : R3.Cong 1 (z^3) 1 := by
    rw [Place.Cong]
    simpa using (k.mono (by decide : (1:ℤ)≤4)).sub ((vθ.g.mul_reg rz).mono (by decide))
  have c := read3 rz fz g
  have u := c.unit R3.u1 (by decide)
  obtain ⟨d,v',l'⟩ := pow_v 3 (by decide) u.v
  have uz := Place.U.of_v (v'.congr (by norm_num at l';omega))
  exact (vθ.mulU uz).not_g (by
    simpa using (k.mono (by decide : (3:ℤ)≤4)).sub (c.g.mono (by decide)))

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
lemma local_cube (fx : bar x=x) (h : R3.Cong 10 x 1) (e : Cb x 2) : False := by
  have u := h.unit R3.u1 (by decide)
  obtain ⟨a,ha,fa,w⟩ := e.symm.fixed u2.ne (by simp [map_ofNat]) fx
  have v := R3.val ha
  have l := u2.v.unq (w.symm ▸ u.v.mul (v.pow 3))
  have g := (v.pow 3).g.reg (by norm_num at l ⊢;omega)
  apply no_cube_two fa
  rw [w]
  simpa using h.symm.right g

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
lemma cube_first (fx : bar x=x) (h : R3.Cong 10 x 1)
    (g : ∃ i : Fin 3,Cb x (2^i.val)) : Cb x 1 := by
  obtain ⟨i,e⟩ := g
  fin_cases i
  · simpa using e
  · exact (local_cube fx h (by simpa using e)).elim
  · change Cb x ((2:M)^2) at e
    have p : Cb (x^2) 2 := by
      have r := e.pow 2
      rw [←pow_mul] at r
      exact r.trans (Cb.fourth u2.ne)
    exact (local_cube (by rw [map_pow,fx]) (h.cube_plus (by decide) 2) p).elim

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
structure Deep (x y : M) (d : ℤ) : Prop where
  eq : Eeq x y
  fx : bar x=x
  fy : bar y=y
  pos : 0<d
  vx : R3.V x (-4*d)
  vy : R3.V y (-6*d)

namespace Deep

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
lemma nx (h : Deep x y d) : x≠0 := h.vx.ne
set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
lemma ny (h : Deep x y d) : y≠0 := h.vy.ne
set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
lemma slope (h : Deep x y d) : R3.V (y/x) (-2*d) := (h.vy.div h.vx).congr (by ring)
set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
lemma slope_add (h : Deep x y d) : R3.V (y/x+1) (-2*d) :=
  h.slope.add R3.r1.g (by have := h.pos;omega)
set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
lemma slope_id (h : Deep x y d) :
    (y/x+1)^3 - al x y = (3*x+1)^2*(y/x+3)/x^2+3*(y/x) := by
  have hx := h.nx
  have e := h.eq
  unfold Eeq at e
  unfold al
  field_simp
  linear_combination (y+3*x)*e

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
lemma almost (h : Deep x y d) : R3.Cong 10 (al x y / (y/x+1)^3) 1 := by
  have pd := h.pos
  have a : R3.G (3*x+1) (-4*d+4) := ((v3.g.mul h.vx.g).mono (by omega)).add
    (R3.r1.g.mono (by omega))
  have b := h.slope.add v3.g (by omega)
  have c : R3.G ((y/x+1)^3 - al x y) (-6*d+10) := by
    rw [h.slope_id]
    exact (((a.pow 2).mul b.g).div' (h.vx.pow 2) (by norm_num;omega)).add
      (v3.g.mul' h.slope.g (by omega))
  rw [Place.Cong,div_sub_one (pow_ne_zero _ h.slope_add.ne),←neg_sub]
  exact c.neg.div' (h.slope_add.pow 3) (by norm_num;omega)

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
theorem cube (h : Deep x y d) : Cb (al x y) 1 := by
  let r:=y/x+1
  have c : Cb (al x y / r^3) (al x y) := by
    rw [div_eq_mul_inv,←inv_pow];exact Cb.drop (inv_ne_zero h.slope_add.ne) _
  obtain ⟨i,g⟩ := h.eq.alpha h.nx h.fx h.fy
  exact c.symm.trans (cube_first (by rw [map_div₀,map_pow,al_fixed h.fx h.fy];simp [r,h.fx,h.fy])
    h.almost ⟨i,c.trans g⟩)
end Deep
end Next672.K6
end

end
