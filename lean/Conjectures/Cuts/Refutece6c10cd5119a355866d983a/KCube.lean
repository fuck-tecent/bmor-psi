import Conjectures.Cuts.Refutece6c10cd5119a355866d983a.KCong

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
open Ideal
namespace Place
variable {P : Place} {x y : M} {n : ℤ}

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
lemma U.respow (h : P.U x) (s : absNorm (sp P.gen)=3 ∨ absNorm (sp P.gen)=4) :
    P.Cong 1 (x^(absNorm (sp P.gen)-1)) 1 := by
  obtain ⟨a,b,ha,hb,rfl⟩ := h
  let I := sp P.gen
  let _ : I.IsMaximal := max_small s
  let _ := Ideal.Quotient.field I
  have hf : Finite (O ⧸ I) := (absNorm_ne_zero_iff I).mp (by unfold I;omega)
  let _ := Fintype.ofFinite (O ⧸ I)
  have cnt : Fintype.card (O ⧸ I)=absNorm I := by rw [←Nat.card_eq_fintype_card];exact (Ideal.absNorm_eq_natCard I).symm
  have arg (x : O) (hx : ¬P.gen∣x) : P.Cong 1 ((inc x)^(absNorm I-1)) 1 := by
    have nz : Ideal.Quotient.mk I x≠0 :=
      fun e => hx (mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp e))
    have eq := FiniteField.pow_card_sub_one_eq_one (Ideal.Quotient.mk I x) nz
    rw [cnt,←map_pow,←map_one (Ideal.Quotient.mk I),Ideal.Quotient.eq] at eq
    rw [←map_pow,←map_one inc,Cong.inc]
    exact mem_span_singleton.mp eq
  rw [div_pow,Cong,div_sub_one (pow_ne_zero _ (nd hb))]
  exact ((arg a ha).trans (arg b hb).symm).g.div_u (U.of_v (by
    simpa using (u_inc hb).v.pow (absNorm I-1)))

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
lemma Reg.cases (h : P.Reg x) : P.G x 1 ∨ P.U x := by
  by_cases k : P.G x 1
  · exact .inl k
  · exact .inr (U.of_v (exact_of h.g k))

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
lemma product (h : P.G (x*y) 1) (a : P.Reg x) (b : P.Reg y) :
    P.G x 1 ∨ P.G y 1 := by
  rcases a.cases with e|e
  · exact .inl e
  rcases b.cases with f|f
  · exact .inr f
  exact ((e.mul f).not_g h).elim
set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
lemma V.even_of_fixed {x : M} {n : ℤ} (h : R3.V x n) (fix : K6.bar x=x)
    (triv : ∀ z, R3.U z → R3.Cong 1 (K6.bar z) z) : Even n := by
  rcases Int.even_or_odd n with g|g
  · exact g
  obtain ⟨u,z,rfl⟩ := h
  have gn : (-ρ)^n= -(ρ^n) := g.neg_zpow ρ
  rw [map_mul,map_zpow₀,rt3,barρ,gn,neg_mul,←mul_neg] at fix
  have l := mul_left_cancel₀ (zpow_ne_zero _ ρne) fix
  have m := (triv u z).g
  rw [neg_eq_iff_eq_neg.mp l,show -u-u= -(2*u) by ring] at m
  exact ((u2.mul z).neg.not_g m).elim

end Place

variable {x y : M} {n : ℤ}

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
theorem sign3 (h : R3.U x) : R3.Cong 1 x 1 ∨ R3.Cong 1 x (-1) := by
  have j := h.respow (.inl nL)
  change R3.Cong 1 (x^(Ideal.absNorm (sp L)-1)) 1 at j
  rw [nL,show 3-1=2 from rfl,Place.Cong,show x^2-1=(x-1)*(x- -1) by ring] at j
  exact Place.product j (h.reg.sub R3.r1) (h.reg.sub R3.r1.neg)

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
theorem ue3 (h : R3.U x) : R3.Cong 1 (bar x) x := by
  rcases sign3 h with e|e
  · exact (show R3.Cong 1 (bar x) 1 by simpa using e.bar st3).trans e.symm
  · exact (show R3.Cong 1 (bar x) (-1) by simpa using e.bar st3).trans e.symm

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
theorem even_fixed (h : R3.V x n) (fix : bar x=x) : Even n :=
  h.even_of_fixed fix (fun _ => ue3)

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
theorem raise_fixed (h : R3.G x n) (fix : bar x=x) (odd : Odd n) :
    R3.G x (n+1) := by
  by_cases j : R3.G x (n+1)
  · exact j
  obtain ⟨y,hy⟩ := even_fixed (Place.exact_of h j) fix
  obtain ⟨z,hz⟩ := odd
  omega

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
theorem sign_fixed (h : R3.U x) (fix : bar x=x) :
    R3.Cong 2 x 1 ∨ R3.Cong 2 x (-1) := by
  rcases sign3 h with e|e
  · exact .inl (raise_fixed e.g (by rw [map_sub,fix,map_one]) (by decide))
  · exact .inr (raise_fixed e.g (by rw [map_sub,fix,map_neg,map_one]) (by decide))

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
theorem c3_high (h : R3.Cong 2 x y) (hy : R3.Reg y) : R3.Cong 6 (x^3) (y^3) := by
  rw [Place.Cong,show x^3-y^3=(x-y)^3+3*((x-y)*x*y) by ring]
  exact (h.g.pow' 3 (by norm_num)).add (v3.g.mul_reg
    (((h.g.reg (by decide)).mul (h.reg (by decide) hy)).mul hy))

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
theorem sign_cube (h : R3.U x) (fix : bar x=x) :
    R3.Cong 6 (x^3) 1 ∨ R3.Cong 6 (x^3) (-1) := by
  rcases sign_fixed h fix with e|e
  · exact .inl (by simpa using c3_high e R3.r1)
  · exact .inr (by simpa [show (-1:M)^3= -1 by ring] using c3_high e R3.r1.neg)

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
theorem sign_cubeM (h : R3.U x) :
    R3.Cong 2 (x^3) 1 ∨ R3.Cong 2 (x^3) (-1) := by
  have aux {y} (h : R3.Cong 1 x y) (hy : R3.Reg y) : R3.Cong 2 (x^3) (y^3) := by
    rw [Place.Cong,show x^3-y^3=(x-y)^3+3*((x-y)*x*y) by ring]
    exact (h.g.pow' 3 (by norm_num)).add ((v3.g.mul_reg
      (((h.g.reg (by decide)).mul (h.reg (by decide) hy)).mul hy)).mono (by decide))
  rcases sign3 h with e|e
  · exact .inl (by simpa using aux e R3.r1)
  · exact .inr (by simpa [show (-1:M)^3= -1 by ring] using aux e R3.r1.neg)

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
theorem cube2 (h : R2.U x) : R2.Cong 1 (x^3) 1 := by
  have j := h.respow (.inr np)
  change R2.Cong 1 (x^(Ideal.absNorm (sp p)-1)) 1 at j
  rwa [np] at j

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
def Cb (x y : M) := ∃ z : M, z≠0 ∧ x=y*z^3
namespace Cb
variable {x y z w : M} {P : Place} {n : ℤ}

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
lemma refl (x : M) : Cb x x := ⟨1,one_ne_zero,by ring⟩
set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
lemma symm (h : Cb x y) : Cb y x := by
  obtain ⟨u,hu,rfl⟩ := h
  exact ⟨u⁻¹,inv_ne_zero hu,by field_simp⟩
set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
lemma trans (h : Cb x y) (k : Cb y z) : Cb x z := by
  obtain ⟨u,hu,rfl⟩ := h
  obtain ⟨v,hv,rfl⟩ := k
  exact ⟨v*u,mul_ne_zero hv hu,by ring⟩
set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
lemma nz (h : Cb x y) (hx : x≠0) : y≠0 := by
  obtain ⟨u,_,rfl⟩ := h;intro he;apply hx;rw [he,zero_mul]
set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
lemma mul (h : Cb x y) (g : Cb z w) : Cb (x*z) (y*w) := by
  obtain ⟨u,hu,rfl⟩ := h; obtain ⟨v,hv,rfl⟩ := g
  exact ⟨u*v,mul_ne_zero hu hv,by ring⟩
set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
lemma div (h : Cb x y) (g : Cb z w) : Cb (x/z) (y/w) := by
  obtain ⟨u,hu,rfl⟩ := h; obtain ⟨v,hv,rfl⟩ := g
  exact ⟨u/v,div_ne_zero hu hv,by rw [div_pow,mul_div_mul_comm]⟩
set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
lemma inv (h : Cb x y) : Cb x⁻¹ y⁻¹ := by simpa using (refl 1).div h
set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
lemma bar (h : Cb x y) : Cb (K6.bar x) (K6.bar y) := by
  obtain ⟨u,hu,rfl⟩ := h
  exact ⟨K6.bar u,by rwa [map_ne_zero],by rw [map_mul,map_pow]⟩
set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
lemma pow (h : Cb x y) (k : ℕ) : Cb (x^k) (y^k) := by
  obtain ⟨u,hu,rfl⟩ := h
  exact ⟨_,pow_ne_zero k hu,by ring⟩
set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
lemma cube (h : x≠0) : Cb (x^3) 1 := ⟨_,h,by ring⟩
set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
lemma drop (h : x≠0) (y : M) : Cb (y*x^3) y := ⟨_,h,rfl⟩
set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
lemma drop' (h : x≠0) (y : M) : Cb (x^3*y) y := by rw [mul_comm];exact drop h y
set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
lemma neg (h : Cb x y) : Cb (-x) y := by
  obtain ⟨u,hu,rfl⟩ := h;exact ⟨-u,neg_ne_zero.mpr hu,by ring⟩
set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
lemma cancel (h : Cb (x*z) (y*z)) (nz : z≠0) : Cb x y := by
  obtain ⟨u,hu,e⟩ := h
  rw [mul_right_comm y] at e
  exact ⟨_,hu,mul_right_cancel₀ nz e⟩
set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
lemma cancel' (h : Cb (z*x) (z*y)) (nz : z≠0) : Cb x y := by
  rw [mul_comm z x,mul_comm z y] at h
  exact h.cancel nz
set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
lemma times (h : Cb x y) (z : M) : Cb (x*z) (y*z) := h.mul (.refl _)
set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
lemma left (h : Cb x y) (z : M) : Cb (z*x) (z*y) := (refl _).mul h
set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
lemma fourth (h : x≠0) : Cb (x^4) x := ⟨x,h,by ring⟩
set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
lemma sqrt (h : Cb (x^2) (y^2)) (hx : x≠0) : Cb x y := by
  have hy : y≠0 := fun e => h.nz (pow_ne_zero _ hx) (by rw [e];norm_num)
  have h' := h.pow 2
  rw [←pow_mul,←pow_mul] at h'
  exact (fourth hx).symm.trans (h'.trans (fourth hy))

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
lemma reduce (x : M) (hx : x≠0) (k : ℕ) : Cb (x^k) (x^(k % 3)) := by
  refine ⟨x^(k/3),pow_ne_zero _ hx,?_⟩
  rw [←pow_mul,mul_comm (k/3),←pow_add,Nat.mod_add_div]
set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
lemma zreduce (x : M) (hx : x≠0) (k : ℤ) : Cb (x^k) (x^(k % 3).toNat) := by
  refine ⟨x^(k/3),zpow_ne_zero _ hx,?_⟩
  rw [←zpow_natCast,Int.toNat_of_nonneg (by omega),←zpow_natCast,←zpow_mul,←zpow_add₀ hx,
    show k % 3+k/3*↑(3:ℕ)=k by omega]

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
lemma rep (h : Cb x y) (a : P.V x n) (b : P.V y n) :
    ∃ u, P.U u ∧ x=y*u^3 := by
  obtain ⟨u,hz,he⟩ := h
  have v := P.val hz
  have e := a.unq (he.symm ▸ b.mul (v.pow 3))
  have f : P.ord u=0 := by norm_num at e;omega
  rw [f] at v
  exact ⟨_,Place.U.of_v v,he⟩

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
lemma fixed (h : Cb x y) (hx : x≠0) (fx : K6.bar x=x) (fy : K6.bar y=y) :
    ∃ u, u≠0 ∧ K6.bar u=u ∧ x=y*u^3 := by
  have hy := h.nz hx
  obtain ⟨u,hu,e⟩ := h
  have f := congrArg K6.bar e
  rw [fx,map_mul,map_pow,fy] at f
  have c : x^2=y^2*(u*K6.bar u)^3 := by
    calc
      x^2=x*x := by ring
      _ = (y*u^3)*(y*(K6.bar u)^3) := congrArg₂ (·*·) e f
      _ = _ := by ring
  have g : u*K6.bar u≠0 := mul_ne_zero hu (by rwa [map_ne_zero])
  refine ⟨x/(y*(u*K6.bar u)),div_ne_zero hx (mul_ne_zero hy g),?_,?_⟩
  · rw [map_div₀,fx,map_mul,fy,map_mul,invol,mul_comm (K6.bar u)]
  · rw [div_pow,mul_pow y,show y^3*(u*K6.bar u)^3=y*x^2 by rw [c];ring]
    field_simp
end Cb

end Next672.K6
end

end
