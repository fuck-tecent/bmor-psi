import Conjectures.Cuts.Refutece6c10cd5119a355866d983a.KPID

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
structure Place where
  gen : O
  pr : Prime gen

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
lemma inc_nz {a : O} (h : a≠0) : inc a≠0 := by intro e;exact h (inc_inj (e.trans (map_zero inc).symm))
set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
lemma inc_iff {a : O} : inc a=0 ↔ a=0 := by rw [←map_zero inc,inc_inj.eq_iff]

namespace Place
variable {P : Place} {a b : O} {x y : M} {n m : ℤ}

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
def t (P : Place) := inc P.gen
set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
lemma tn (P : Place) : P.t ≠ 0 := inc_nz P.pr.ne_zero
set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
lemma nd {a : O} (h : ¬P.gen∣a) : inc a≠0 := inc_nz fun e => h (e.symm ▸ dvd_zero _)

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
def Reg (P : Place) (x : M) : Prop := ∃ a b : O, ¬P.gen∣b ∧ x=inc a/inc b
set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
def U (P : Place) (x : M) : Prop := ∃ a b : O, (¬P.gen∣a) ∧ (¬P.gen∣b) ∧ x=inc a/inc b
set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
def G (P : Place) (x : M) (n : ℤ) : Prop := ∃ u, P.Reg u ∧ x=P.t^n*u
set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
def V (P : Place) (x : M) (n : ℤ) : Prop := ∃ u, P.U u ∧ x=P.t^n*u

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
lemma ndmul (ha : ¬P.gen∣a) (hb : ¬P.gen∣b) : ¬P.gen∣a*b := mt P.pr.dvd_mul.mp (not_or.mpr ⟨ha,hb⟩)

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
lemma reg (P : Place) (a : O) : P.Reg (inc a) := ⟨a,1,P.pr.not_dvd_one,by simp⟩
set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
lemma u_inc (h : ¬P.gen∣a) : P.U (inc a) := ⟨a,1,h,P.pr.not_dvd_one,by simp⟩
set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
lemma u1 (P : Place) : P.U 1 := by simpa only [map_one] using (u_inc P.pr.not_dvd_one)
set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
lemma r0 (P : Place) : P.Reg 0 := by simpa only [map_zero] using P.reg 0
set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
lemma r1 (P : Place) : P.Reg 1 := by simpa only [map_one] using P.reg 1
set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
lemma rt (P : Place) : P.Reg P.t := P.reg _
set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
lemma rn (P : Place) (k : ℕ) : P.Reg (k:M) := by simpa only [map_natCast] using P.reg k

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
lemma U.reg (h : P.U x) : P.Reg x := by
  obtain ⟨a,b,_,e,h⟩ := h;exact ⟨a,b,e,h⟩
set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
lemma U.ne (h : P.U x) : x≠0 := by
  obtain ⟨a,b,d,e,rfl⟩ := h;exact div_ne_zero (nd d) (nd e)
set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
lemma U.mul (h : P.U x) (k : P.U y) : P.U (x*y) := by
  obtain ⟨a,b,d,e,rfl⟩ := h
  obtain ⟨c,f,l,g,rfl⟩ := k
  exact ⟨a*c,b*f,ndmul d l,ndmul e g,by rw [map_mul,map_mul,mul_div_mul_comm]⟩
set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
lemma U.inv (h : P.U x) : P.U x⁻¹ := by
  obtain ⟨a,b,d,e,rfl⟩ := h;exact ⟨b,a,e,d,by rw [inv_div]⟩
set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
lemma U.div (h : P.U x) (k : P.U y) : P.U (x/y) := by rw [div_eq_mul_inv];exact h.mul k.inv
set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
lemma U.neg (h : P.U x) : P.U (-x) := by
  obtain ⟨a,b,d,e,rfl⟩ := h;exact ⟨-a,b,by simpa using d,e,by rw [map_neg];ring⟩
set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
lemma Reg.mul (h : P.Reg x) (k : P.Reg y) : P.Reg (x*y) := by
  obtain ⟨a,b,e,rfl⟩ := h
  obtain ⟨c,f,g,rfl⟩ := k
  exact ⟨a*c,b*f,ndmul e g,by rw [map_mul,map_mul,mul_div_mul_comm]⟩
set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
lemma Reg.add (h : P.Reg x) (k : P.Reg y) : P.Reg (x+y) := by
  obtain ⟨a,b,e,rfl⟩ := h
  obtain ⟨c,f,g,rfl⟩ := k
  exact ⟨a*f+c*b,b*f,ndmul e g,by
    rw [map_add,map_mul,map_mul,map_mul];have := nd e;have := nd g; field_simp⟩
set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
lemma Reg.neg (h : P.Reg x) : P.Reg (-x) := by
  obtain ⟨a,b,e,rfl⟩ := h;exact ⟨-a,b,e,by rw [map_neg];ring⟩
set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
lemma Reg.sub (h : P.Reg x) (k : P.Reg y) : P.Reg (x-y) := by rw [sub_eq_add_neg];exact h.add k.neg
set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
lemma Reg.pow (h : P.Reg x) (k : ℕ) : P.Reg (x^k) := by
  induction k with
  | zero => rw [pow_zero]; exact P.r1
  | succ k ih => rw [pow_succ];exact ih.mul h

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
lemma Reg.g (h : P.Reg x) : P.G x 0 := ⟨x,h,by simp⟩
set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
lemma U.v (h : P.U x) : P.V x 0 := ⟨x,h,by simp⟩
set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
lemma g0 (P : Place) (n : ℤ) : P.G 0 n := ⟨0,P.r0,by simp⟩
set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
lemma V.g (h : P.V x n) : P.G x n := by obtain ⟨u,z,e⟩ := h;exact ⟨u,z.reg,e⟩
set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
lemma V.ne (h : P.V x n) : x≠0 := by
  obtain ⟨u,z,e⟩ := h;rw [e];exact mul_ne_zero (zpow_ne_zero _ P.tn) z.ne
set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
lemma G.mono (h : P.G x n) (l : m≤n) : P.G x m := by
  obtain ⟨u,h,rfl⟩ := h
  refine ⟨P.t^(n-m).toNat*u,(P.rt.pow _).mul h,?_⟩
  rw [←zpow_natCast,Int.toNat_of_nonneg (by omega),←mul_assoc,←zpow_add₀ P.tn,
    show m+(n-m)=n by omega]
set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
lemma G.mul (h : P.G x n) (k : P.G y m) : P.G (x*y) (n+m) := by
  obtain ⟨u,h,rfl⟩ := h;obtain ⟨v,k,rfl⟩ := k
  exact ⟨_,h.mul k,by rw [zpow_add₀ P.tn];ring⟩
set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
lemma V.mul (h : P.V x n) (k : P.V y m) : P.V (x*y) (n+m) := by
  obtain ⟨u,h,rfl⟩ := h;obtain ⟨v,k,rfl⟩ := k
  exact ⟨_,h.mul k,by rw [zpow_add₀ P.tn];ring⟩
set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
lemma V.div (h : P.V x n) (k : P.V y m) : P.V (x/y) (n-m) := by
  obtain ⟨u,h,rfl⟩ := h;obtain ⟨v,k,rfl⟩ := k
  exact ⟨_,h.div k,by rw [zpow_sub₀ P.tn];ring⟩
set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
lemma V.pow (h : P.V x n) (k : ℕ) : P.V (x^k) (k*n) := by
  induction k with
  | zero => simp only [pow_zero,Nat.cast_zero,zero_mul];exact P.u1.v
  | succ k ih =>
    rw [pow_succ,Nat.cast_succ,add_mul,one_mul];exact ih.mul h
set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
lemma G.pow (h : P.G x n) (k : ℕ) : P.G (x^k) (k*n) := by
  induction k with
  | zero => simp only [pow_zero,Nat.cast_zero,zero_mul];exact P.r1.g
  | succ k ih =>
    rw [pow_succ,Nat.cast_succ,add_mul,one_mul];exact ih.mul h
set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
lemma G.add (h : P.G x n) (k : P.G y n) : P.G (x+y) n := by
  obtain ⟨u,h,rfl⟩ := h;obtain ⟨v,k,rfl⟩ := k
  exact ⟨_,h.add k,by ring⟩
set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
lemma G.neg (h : P.G x n) : P.G (-x) n := by
  obtain ⟨u,h,rfl⟩ := h;exact ⟨_,h.neg,by ring⟩
set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
lemma V.neg (h : P.V x n) : P.V (-x) n := by
  obtain ⟨u,h,rfl⟩ := h;exact ⟨_,h.neg,by ring⟩
set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
lemma G.sub (h : P.G x n) (k : P.G y n) : P.G (x-y) n := by
  rw [sub_eq_add_neg]; exact h.add k.neg

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
lemma G.reg (h : P.G x n) (l : 0≤n) : P.Reg x := by
  obtain ⟨u,hu,e⟩ := h.mono l
  simpa [e] using hu
set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
lemma vt (P : Place) : P.V P.t 1 := ⟨_,P.u1,by simp⟩
set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
lemma vtz (P : Place) (n : ℤ) : P.V (P.t^n) n := ⟨_,P.u1,by simp⟩
set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
lemma G.int_dvd (d : ℕ) (h : P.G (inc a) d) : P.gen^d∣a := by
  obtain ⟨u,⟨b,c,hc,rfl⟩,e⟩ := h
  rw [zpow_natCast,t,←map_pow,mul_div_assoc',←map_mul] at e
  have eq := inc_inj (show inc (a*c)=inc (P.gen^d*b) by
    rw [map_mul];exact (eq_div_iff (nd hc)).mp e)
  exact P.pr.pow_dvd_of_dvd_mul_right d hc ⟨_,eq⟩
set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
lemma U.not_g (h : P.U x) : ¬P.G x 1 := by
  obtain ⟨a,b,ha,hb,rfl⟩ := h
  intro g
  have j := g.mul (P.reg b).g
  rw [div_mul_cancel₀ _ (nd hb),add_zero] at j
  exact ha (by simpa using G.int_dvd 1 j)
set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
lemma V.not_g (h : P.V x n) : ¬P.G x (n+1) := by
  obtain ⟨u,z,rfl⟩ := h
  intro g
  apply z.not_g
  have y := g.mul (P.vtz (-n)).g
  rw [show n+1 + -n=1 by omega, mul_right_comm,←zpow_add₀ P.tn,add_neg_cancel,zpow_zero,one_mul] at y
  exact y

end Place
end Next672.K6
noncomputable section
namespace Next672.K6
open NumberField Module
open scoped NumberField nonZeroDivisors

namespace Place
variable {P : Place} {a b : O} {x y : M} {n m : ℤ}

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
lemma existsV_inc (P : Place) {a : O} (h : a≠0) : ∃ n, P.V (inc a) n := by
  induction a using WfDvdMonoid.induction_on_irreducible with
  | zero => exact (h rfl).elim
  | unit u hu =>
    exact ⟨_,(u_inc fun d => P.pr.not_isUnit <| isUnit_of_dvd_unit d hu).v⟩
  | mul a i ha hi ih =>
    obtain ⟨n,hn⟩ := ih ha
    rw [map_mul]
    by_cases d : P.gen∣i
    · obtain ⟨u,e⟩ := (P.pr.irreducible.dvd_irreducible_iff_associated hi).mp d
      have k := u_inc (show ¬P.gen∣(u:O) from
        fun d => P.pr.not_isUnit <| isUnit_of_dvd_unit d u.isUnit)
      rw [←e,map_mul]
      exact ⟨_,(P.vt.mul k.v).mul hn⟩
    · exact ⟨_,(u_inc d).v.mul hn⟩

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
lemma existsV (P : Place) {x : M} (h : x≠0) : ∃ n, P.V x n := by
  obtain ⟨a,b,hb,e⟩ := IsFractionRing.div_surjective O x
  change inc a/inc b=x at e
  rw [←e]
  have ha : a≠0 := by rintro rfl;simp at e;exact h e.symm
  obtain ⟨m,f⟩ := P.existsV_inc ha
  obtain ⟨n,g⟩ := P.existsV_inc (mem_nonZeroDivisors_iff_ne_zero.mp hb)
  exact ⟨_,f.div g⟩

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
lemma V.le (h : P.V x n) (g : P.G x m) : m≤n := by
  by_contra! no
  exact h.not_g (g.mono no)
set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
lemma V.unq (h : P.V x n) (k : P.V x m) : n=m := le_antisymm (k.le h.g) (h.le k.g)

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
open Classical in
def ord (P : Place) (x : M) : ℤ := if h : x≠0 then (P.existsV h).choose else 0

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
lemma val (P : Place) (h : x≠0) : P.V x (P.ord x) := by
  unfold ord;rw [dite_eq_left h];exact (P.existsV h).choose_spec

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
lemma V.ord (h : P.V x n) : P.ord x=n := (P.val h.ne).unq h
set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
lemma G.le (h : P.G x n) (nz : x≠0) : n≤P.ord x := (P.val nz).le h
set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
lemma exact_of (h : P.G x n) (e : ¬P.G x (n+1)) : P.V x n := by
  have nz : x≠0 := by rintro rfl;exact e (P.g0 _)
  have l := h.le nz
  have u := P.val nz
  have v : P.ord x≤n := by by_contra! f; exact e (u.g.mono f)
  rwa [le_antisymm v l] at u
set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
lemma U.of_v (h : P.V x 0) : P.U x := by
  obtain ⟨y,d,e⟩ := h;simpa [e] using d
set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
lemma V.add (h : P.V x n) (g : P.G y m) (l : n< m) : P.V (x+y) n := by
  apply exact_of (h.g.add (g.mono l.le))
  intro u
  exact h.not_g (by simpa using u.sub (g.mono l))
set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
lemma V.sub (h : P.V x n) (g : P.G y m) (l : n< m) : P.V (x-y) n := by
  rw [sub_eq_add_neg];exact h.add g.neg l
set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
lemma V.add' (h : P.V x n) (g : P.G y m) (l : n< m) : P.V (y+x) n := by
  rw [add_comm];exact h.add g l
set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
lemma V.sub' (h : P.V x n) (g : P.G y m) (l : n< m) : P.V (y-x) n := by
  rw [←neg_sub];exact (h.sub g l).neg
set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
lemma V.inv (h : P.V x n) : P.V (x⁻¹) (-n) := by simpa using P.u1.v.div h
set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
lemma G.div (h : P.G x n) (g : P.V y m) : P.G (x/y) (n-m) := by
  rw [div_eq_mul_inv,sub_eq_add_neg];exact h.mul g.inv.g

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
lemma G.mul' (h : P.G x n) (k : P.G y m) {l : ℤ} (u : l≤n+m) :
    P.G (x*y) l := (h.mul k).mono u
set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
lemma G.pow' (h : P.G x n) (k : ℕ) {l : ℤ} (u : l≤k*n) : P.G (x^k) l :=
  (h.pow k).mono u
set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
lemma G.div' (h : P.G x n) (g : P.V y m) {l : ℤ} (u : l≤n-m) :
    P.G (x/y) l := (h.div g).mono u
set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
lemma G.mul_reg (h : P.G x n) (k : P.Reg y) : P.G (x*y) n := h.mul' k.g (by omega)
set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
lemma Reg.mul_g (h : P.Reg x) (k : P.G y n) : P.G (x*y) n := h.g.mul' k (by omega)
set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
lemma G.div_u (h : P.G x n) (k : P.U y) : P.G (x/y) n := h.div' k.v (by omega)

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
lemma dv (P : Place) {a : O} : P.G (inc a) 1 ↔ P.gen∣a := by
  constructor
  · intro h;simpa using G.int_dvd 1 h
  · rintro ⟨b,rfl⟩;rw [map_mul];exact P.vt.g.mul_reg (P.reg _)
set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
lemma u_of_unit (P : Place) {a : O} (h : IsUnit a) : P.U (inc a) :=
  u_inc (fun d => P.pr.not_isUnit (isUnit_of_dvd_unit d h))
set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
lemma unit_rep (h : P.U x) : ∃ y, P.Reg y ∧ x*y=1 := ⟨_,h.inv.reg,mul_inv_cancel₀ h.ne⟩

end Place
end Next672.K6
end
end

end
