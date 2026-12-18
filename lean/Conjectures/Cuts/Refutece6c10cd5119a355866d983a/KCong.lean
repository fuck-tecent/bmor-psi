import Conjectures.Cuts.Refutece6c10cd5119a355866d983a.KLocal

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
def cO (a : O) : O := ⟨bar (inc a),(int_inc a).map (bar.restrictScalars ℤ)⟩
set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
@[simp] lemma icO (a : O) : inc (cO a)=bar (inc a) := rfl
set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
@[simp] lemma cO2 (a : O) : cO (cO a)=a := by apply inc_inj;simp

namespace Place
variable {P : Place} {a b : O} {x y u v : M} {n m : ℤ}

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
def Stable (P : Place) := bar P.t=P.t ∨ bar P.t= -P.t
set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
lemma Stable.nd (h : P.Stable) (e : ¬P.gen∣a) : ¬P.gen∣cO a := by
  rintro ⟨z,hz⟩
  apply e
  have r := congrArg (fun q => bar (inc q)) hz
  change bar (inc (cO a))=bar (inc (P.gen*z)) at r
  rw [icO,invol,map_mul,map_mul] at r
  change inc a=bar P.t*bar (inc z) at r
  rcases h with g|g
  · rw [g] at r;exact ⟨cO z,inc_inj (by rw [map_mul];exact r)⟩
  · rw [g] at r;exact ⟨-cO z,inc_inj (by rw [map_mul,map_neg,icO,r,t];ring)⟩
set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
lemma Reg.bar (g : P.Reg x) (h : P.Stable) : P.Reg (K6.bar x) := by
  obtain ⟨a,b,d,rfl⟩ := g
  exact ⟨cO a,cO b,h.nd d,by rw [icO,icO,map_div₀]⟩
set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
lemma U.bar (g : P.U x) (h : P.Stable) : P.U (K6.bar x) := by
  obtain ⟨a,b,d,e,rfl⟩ := g
  exact ⟨cO a,cO b,h.nd d,h.nd e,by rw [icO,icO,map_div₀]⟩

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
lemma V.zpow (h : P.V x n) (k : ℤ) : P.V (x^k) (k*n) := by
  cases k with
  | ofNat k =>
    change P.V (x^(k:ℤ)) (↑k*n)
    rw [zpow_natCast];exact h.pow k
  | negSucc k =>
    rw [zpow_negSucc,show Int.negSucc k= -((k+1:ℕ):ℤ) by omega,neg_mul]
    exact (h.pow _).inv
set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
lemma Stable.vt (h : P.Stable) : P.V (bar P.t) 1 := by
  rcases h with h|h
  · rw [h];exact P.vt
  · rw [h];exact P.vt.neg
set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
lemma G.bar (g : P.G x n) (h : P.Stable) : P.G (K6.bar x) n := by
  obtain ⟨z,hz,rfl⟩ := g
  rw [map_mul,map_zpow₀]
  exact ((h.vt.zpow n).g.mul_reg (hz.bar h)).mono (by omega)
set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
lemma V.bar (g : P.V x n) (h : P.Stable) : P.V (K6.bar x) n := by
  apply exact_of (g.g.bar h)
  intro l
  exact g.not_g (by simpa only [invol] using l.bar h)

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
def Cong (P : Place) (n : ℤ) (x y : M) := P.G (x-y) n
set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
lemma Cong.g (h : P.Cong n x y) : P.G (x-y) n := h
set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
lemma Cong.refl (P : Place) (n : ℤ) (x : M) : P.Cong n x x := by
  rw [Cong,sub_self];exact P.g0 _
set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
lemma Cong.symm (h : P.Cong n x y) : P.Cong n y x := by
  rw [Cong,←neg_sub];exact h.g.neg
set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
lemma Cong.trans (h : P.Cong n x y) (j : P.Cong n y u) : P.Cong n x u := by
  rw [Cong,show x-u=x-y+(y-u) by ring];exact h.g.add j.g
set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
lemma Cong.mono (h : P.Cong n x y) (l : m≤n) : P.Cong m x y := h.g.mono l
set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
lemma Cong.add (h : P.Cong n x y) (j : P.Cong n u v) : P.Cong n (x+u) (y+v) := by
  rw [Cong,show x+u-(y+v)=x-y+(u-v) by ring];exact h.g.add j.g
set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
lemma Cong.sub (h : P.Cong n x y) (j : P.Cong n u v) : P.Cong n (x-u) (y-v) := by
  rw [Cong,show x-u-(y-v)=x-y-(u-v) by ring];exact h.g.sub j.g
set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
lemma Cong.neg (h : P.Cong n x y) : P.Cong n (-x) (-y) := by
  rw [Cong,show -x- -y= -(x-y) by ring];exact h.g.neg
set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
lemma Cong.right (h : P.Cong n x y) (r : P.Reg u) : P.Cong n (x*u) (y*u) := by
  rw [Cong,←sub_mul];exact h.g.mul_reg r
set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
lemma Cong.left (h : P.Cong n x y) (r : P.Reg u) : P.Cong n (u*x) (u*y) := by
  rw [Cong,←mul_sub];exact r.mul_g h.g
set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
lemma Cong.mul (h : P.Cong n x y) (j : P.Cong n u v)
    (ry : P.Reg y) (ru : P.Reg u) : P.Cong n (x*u) (y*v) :=
  (h.right ru).trans (j.left ry)
set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
lemma Cong.pow (h : P.Cong n x y) (rx : P.Reg x) (ry : P.Reg y) (k : ℕ) :
    P.Cong n (x^k) (y^k) := by
  induction k with
  | zero => rw [pow_zero,pow_zero];exact .refl ..
  | succ k ih => rw [pow_succ,pow_succ];exact ih.mul h (ry.pow k) rx
set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
lemma Cong.reg (h : P.Cong n x y) (l : 0≤n) (ry : P.Reg y) : P.Reg x := by
  simpa using (h.g.reg l).add ry
set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
lemma Cong.val (h : P.Cong n x y) (hy : P.V y m) (l : m<n) : P.V x m := by
  simpa using hy.add' h.g l
set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
lemma Cong.unit (h : P.Cong n x y) (hy : P.U y) (l : 0<n) : P.U x := U.of_v (h.val hy.v l)
set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
lemma Cong.val_iff (h : P.Cong n x y) (l : m<n) : P.V x m ↔ P.V y m :=
  ⟨fun g => h.symm.val g l,fun g => h.val g l⟩
set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
lemma Cong.bar (h : P.Cong n x y) (s : P.Stable) : P.Cong n (K6.bar x) (K6.bar y) := by
  rw [Cong,←map_sub];exact h.g.bar s
set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
lemma Cong.inv (h : P.Cong n x y) (ux : P.U x) (uy : P.U y) :
    P.Cong n x⁻¹ y⁻¹ := by
  rw [Cong,show x⁻¹-y⁻¹=(y-x)/(x*y) by have := ux.ne;have := uy.ne;field_simp]
  exact h.symm.g.div_u (ux.mul uy)
set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
lemma Cong.inc {a b : O} : P.Cong 1 (K6.inc a) (K6.inc b) ↔ P.gen∣a-b := by
  rw [Cong,←map_sub,P.dv]
set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
lemma Cong.addG (g : P.G x n) (y : M) : P.Cong n (x+y) y := by rw [Cong,add_sub_cancel_right];exact g
set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
lemma Cong.Gadd (g : P.G x n) (y : M) : P.Cong n (y+x) y := by rw [add_comm];exact addG g y

end Place

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
def R3 : Place := ⟨L,primeL⟩
set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
def R2 : Place := ⟨p,primep⟩
set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
theorem rt3 : R3.t=ρ := rfl
set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
theorem rt2 : R2.t=p₀ := rfl
set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
theorem st3 : R3.Stable := .inr barρ
set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
theorem st2 : R2.Stable := .inl barp₀
set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
theorem vr : R3.V ρ 1 := R3.vt
set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
theorem vθ : R3.V θ 2 := (vr.pow 2).neg
set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
theorem v3 : R3.V 3 6 := by rw [←θ3];exact vθ.pow 3
set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
theorem u2 : R3.U 2 := by
  have c : R3.Cong 6 2 (-1) := by rw [Place.Cong,show (2:M)- -1=3 by ring];exact v3.g
  exact c.unit R3.u1.neg (by decide)
set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
theorem u4 : R3.U 4 := by convert u2.mul u2 using 1;norm_num

end Next672.K6
end

end
