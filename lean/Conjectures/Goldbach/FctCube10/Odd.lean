import Mathlib.Tactic
import Mathlib.Data.Rat.Lemmas
import Mathlib.Algebra.QuadraticAlgebra.Basic
import Conjectures.Goldbach.FctCube10.Quintic

section
-- Cube10AuditDbl
namespace FctCube10.Kum
section
variable {R : Type*} [CommRing R]
def D0 (k z s p r:R) : R := 16*k*p^2*z^2 - 16*k*p*s^2*z - 32*k*r*s*z^2 +
    4*k*s^4 + 8*p^3*r - 4*p*r^2*s + 4*r^3*z
def D1 (k z s p r:R) : R := 16*k^2*z^4 + 32*k*p^2*s*z - 16*k*p*r*z^2 +
    8*k*p*s^3 + 8*k*r*s^2*z + 4*p^2*r^2 + 4*r^3*s
def D2 (k z s p r:R) : R := -32*k^2*s*z^3 - 16*k*p^3*z + 12*k*p^2*s^2 -
    24*k*p*r*s*z - 12*k*r^2*z^2 - 8*k*r*s^3 + 4*p*r^3
def D3 (k z s p r:R) : R := 32*k^2*p*z^3 + 16*k^2*s^2*z^2 - 8*k*p^3*s -
    8*k*p^2*r*z - 16*k*p*r*s^2 + 8*k*r^2*s*z + r^4
def surface (k z s p r:R) : R := (r*s-p^2)^2-4*z*(p*r^2+k*z^2*r+k*s*(s^2-z*p))
end
abbrev Pt := ℚ × ℚ × ℚ × ℚ
def dub (k:ℚ) (x:Pt) : Pt :=
  let (z,s,p,r) := x
  (D0 k z s p r,D1 k z s p r,D2 k z s p r,D3 k z s p r)
def Eqv (x y:Pt) : Prop := ∃ q:ℚ, q ≠ 0 ∧ x = q • y
theorem Eqv.refl (x:Pt) : Eqv x x := ⟨1,one_ne_zero,by simp⟩
theorem Eqv.symm {x y:Pt} (h : Eqv x y) : Eqv y x := by
  obtain ⟨q,hq,rfl⟩ := h
  exact ⟨q⁻¹,inv_ne_zero hq,by rw [inv_smul_smul₀ hq]⟩
theorem Eqv.trans {x y z:Pt} (h : Eqv x y) (h' : Eqv y z) : Eqv x z := by
  obtain ⟨p,hp,rfl⟩ := h
  obtain ⟨q,hq,rfl⟩ := h'
  exact ⟨p*q,mul_ne_zero hp hq,by rw [mul_smul]⟩
theorem Eqv.dub_eqv {x y:Pt} (h : Eqv x y) (k:ℚ) : Eqv (dub k x) (dub k y) := by
  obtain ⟨q,hq,rfl⟩ := h
  obtain ⟨z,s,p,r⟩ := y
  refine ⟨q^4,pow_ne_zero _ hq,?_⟩
  simp only [Prod.smul_mk, smul_eq_mul,dub,D0,D1,D2,D3,Prod.mk.injEq]
  exact ⟨by ring,by ring,by ring,by ring⟩
end FctCube10.Kum
end
section
-- Cube10PlusTangent
namespace FctCube10.Kum
structure Tangent (k S P T r s D α β : ℚ) : Prop where
  hm : r^2=T+S^3-S*P
  hn : 2*r*s= -2*S^2*P+P^2-S*T
  hz : s^2=k+S*P^2+P*T
  hD : D=2*k+S*P^2-(S^2-4*P)*T
  hd : D≠0
  ha : α*D=(3*S*P+T)*r+(3*S^2-2*P)*s
  hb : β*D=(-S*T-2*P^2)*r+(-3*S*P-T)*s
namespace Tangent
variable {k S P T r s D α β : ℚ} (h : Tangent k S P T r s D α β)
include h
theorem altD : D = 2*(P*r^2+S*r*s+s^2) := by
  linear_combination h.hD - 2*P*h.hm - S*h.hn - 2*h.hz
theorem t1 : 2*((r*S+s)*α+r*β)=3*S^2-2*P := by
  apply mul_right_cancel₀ h.hd
  linear_combination 2*(r*S+s)*h.ha+2*r*h.hb-(3*S^2-2*P)*(altD h)
theorem t0 : 2*(s*β-P*r*α)= -3*S*P-T := by
  apply mul_right_cancel₀ h.hd
  linear_combination 2*s*h.hb-2*P*r*h.ha-(-3*S*P-T)*(altD h)
theorem surf : surface k 1 S P T=0 := by
  simp only [surface]
  linear_combination 4*s^2*h.hm+4*(T+S^3-S*P)*h.hz-(2*r*s+(-2*S^2*P+P^2-S*T))*h.hn
theorem d0 : D0 k 1 S P T=4*D^2*α^2 := by
  have H := surf h
  dsimp [surface] at H
  rw [show 4*D^2*α^2=4*(α*D)^2 by ring,h.ha]
  unfold D0
  linear_combination 8*S*H-4*(3*S*P+T)^2*h.hm-4*(3*S*P+T)*(3*S^2-2*P)*h.hn-4*(3*S^2-2*P)^2*h.hz
theorem d1 : D1 k 1 S P T=4*D^2*(1-2*α*β) := by
  have H := surf h
  dsimp [surface] at H
  rw [show 4*D^2*(1-2*α*β)=4*D^2-8*(α*D)*(β*D) by ring,h.ha,h.hb,h.hD]
  unfold D1
  linear_combination 16*P*H+8*(3*S*P+T)*(-S*T-2*P^2)*h.hm+
    4*((3*S*P+T)*(-3*S*P-T)+(3*S^2-2*P)*(-S*T-2*P^2))*h.hn+8*(3*S^2-2*P)*(-3*S*P-T)*h.hz
theorem d2 : D2 k 1 S P T=4*D^2*(β^2+2*α*r-2*S) := by
  have H := surf h
  dsimp [surface] at H
  rw [show 4*D^2*(β^2+2*α*r-2*S)=4*(β*D)^2+8*D*r*(α*D)-8*S*D^2 by ring,
    h.ha,h.hb,h.hD]
  unfold D2
  linear_combination 8*T*H-4*((-S*T-2*P^2)^2+2*(2*k+S*P^2-(S^2-4*P)*T)*(3*S*P+T))*h.hm-
    4*((-S*T-2*P^2)*(-3*S*P-T)+(2*k+S*P^2-(S^2-4*P)*T)*(3*S^2-2*P))*h.hn-
    4*(-3*S*P-T)^2*h.hz
end Tangent
end FctCube10.Kum
end
section
-- Cube10AuditD3
namespace FctCube10.Kum
private def Q₃ (S P T : ℚ) : ℚ :=
  6*P^3 + 2*P^2*S^2 + 2*P*S*T - 2*S^3*T - T^2
set_option maxHeartbeats 6000000 in
private theorem d3_norm (k S P T r s D α β : ℚ)
    (hm : r^2=T+S^3-S*P)
    (hn : 2*r*s= -2*S^2*P+P^2-S*T)
    (hz : s^2=k+S*P^2+P*T)
    (hD : D=2*k+S*P^2-(S^2-4*P)*T)
    (hd : D≠0)
    (ha : α*D=(3*S*P+T)*r+(3*S^2-2*P)*s)
    (hb : β*D=(-S*T-2*P^2)*r+(-3*S*P-T)*s) :
    2*D*(P*α^2+S*α*β+β^2-α*r) = Q₃ S P T := by
  apply mul_left_cancel₀ hd
  calc
    _ = 2*(P*(α*D)^2+S*(α*D)*(β*D)+(β*D)^2-D*(α*D)*r) := by ring
    _ = _ := by
      rw [ha,hb,hD]
      unfold Q₃
      linear_combination
        -2*(6*k*P*S + 2*k*T - 4*P^4 + 5*P^2*S*T + 3*P*T^2 - S^2*T^2) * hm +
        (4*k*P - 6*k*S^2 + 6*P^3*S + 8*P^2*T - 6*P*S^2*T + S*T^2) * hn +
        2*(4*P^3 + 3*P^2*S^2 + 8*P*S*T - 3*S^3*T + T^2) * hz
set_option maxHeartbeats 6000000 in
private theorem d3_residual (k S P T r s D α β : ℚ)
    (hm : r^2=T+S^3-S*P)
    (hn : 2*r*s= -2*S^2*P+P^2-S*T)
    (hz : s^2=k+S*P^2+P*T)
    (hD : D=2*k+S*P^2-(S^2-4*P)*T)
    (ha : α*D=(3*S*P+T)*r+(3*S^2-2*P)*s)
    (hb : β*D=(-S*T-2*P^2)*r+(-3*S*P-T)*s) :
    D3 k 1 S P T= (Q₃ S P T)^2 +
      4*(2*P*S*(α*D)^2 - 6*P*(α*D)*(β*D) + 2*P*D^2 +
        2*S^2*(α*D)*(β*D) + S^2*D^2 - 2*S*r*(α*D)*D - 4*S*(β*D)^2 + 2*r*(β*D)*D) := by
  have hK : surface k 1 S P T = 0 := by
    unfold surface
    linear_combination 4*s^2 * hm - (2*r*s+(-2*S^2*P+P^2-S*T)) * hn +
      4*(T+S^3-S*P) * hz
  rw [ha,hb,hD]
  unfold D3 Q₃
  unfold surface at hK
  linear_combination
    8*(4*k*P^2 + 6*k*P*S^2 + 4*k*S*T - 8*P^4*S + 2*P^3*T + 7*P^2*S^2*T + 4*P*S*T^2 + S^3*T^2) * hm +
    4*(2*k*P*S + 6*k*S^3 + 2*k*T + 12*P^4 - 12*P^3*S^2 + 5*P^2*S*T +
      12*P*S^3*T + P*T^2 + 4*S^2*T^2) * hn +
    8*(14*P^3*S - 3*P^2*S^3 + 6*P^2*T + P*S^2*T + 3*S^4*T + 2*S*T^2) * hz +
    12*(P^2-S*T) * hK
set_option maxHeartbeats 2000000 in
theorem d3_poly (k S P T r s D α β : ℚ)
    (hm : r^2=T+S^3-S*P)
    (hn : 2*r*s= -2*S^2*P+P^2-S*T)
    (hz : s^2=k+S*P^2+P*T)
    (hD : D=2*k+S*P^2-(S^2-4*P)*T)
    (hd : D≠0)
    (ha : α*D=(3*S*P+T)*r+(3*S^2-2*P)*s)
    (hb : β*D=(-S*T-2*P^2)*r+(-3*S*P-T)*s) :
    D3 k 1 S P T=4*D^2*((P*α^2+S*α*β+β^2-α*r)^2+2*P*S*α^2-6*P*α*β+2*P+
      2*S^2*α*β+S^2-2*S*r*α-4*S*β^2+2*r*β) := by
  rw [d3_residual k S P T r s D α β hm hn hz hD ha hb,
      ← d3_norm k S P T r s D α β hm hn hz hD hd ha hb]
  ring
set_option maxHeartbeats 2000000 in
private theorem d3_eval (S P r α β B C : ℚ)
    (hB : B*α^2=1-2*α*β)
    (hC : C*α^2=β^2+2*α*r-2*S) :
    α^2*((r+α*(B^2-C-S*B+P)+β*(B-S))^2-B^3+B*C) =
    (P*α^2+S*α*β+β^2-α*r)^2+2*P*S*α^2-6*P*α*β+2*P+
      2*S^2*α*β+S^2-2*S*r*α-4*S*β^2+2*r*β := by
  have hr : α*(r+α*(B^2-C-S*B+P)+β*(B-S)) =
      (1-α*β)*B+(P*α^2+S*α*β+β^2-α*r)+S-2*β^2 := by
    linear_combination (B-S)*hB-hC
  calc
    _ = (α*(r+α*(B^2-C-S*B+P)+β*(B-S)))^2 - α^2*(B^3-B*C) := by ring
    _ = _ := by
      rw [hr]
      linear_combination (-B^2+B*β^2-2*P*α*β+2*P-2*S*β^2+2*β*r)*hB+B*hC
theorem d3_quad (k S P T r s D α β B C : ℚ)
    (hm : r^2=T+S^3-S*P)
    (hn : 2*r*s= -2*S^2*P+P^2-S*T)
    (hz : s^2=k+S*P^2+P*T)
    (hD : D=2*k+S*P^2-(S^2-4*P)*T)
    (hd : D≠0)
    (ha : α*D=(3*S*P+T)*r+(3*S^2-2*P)*s)
    (hb : β*D=(-S*T-2*P^2)*r+(-3*S*P-T)*s)
    (hα : α≠0)
    (hB : B*α^2=1-2*α*β)
    (hC : C*α^2=β^2+2*α*r-2*S) :
    D3 k 1 S P T=4*D^2*α^2*((r+α*(B^2-C-S*B+P)+β*(B-S))^2-B^3+B*C) := by
  rw [d3_poly k S P T r s D α β hm hn hz hD hd ha hb, mul_assoc (4*D^2) (α^2),
    d3_eval S P r α β B C hB hC]
end FctCube10.Kum
end
section
-- Cube10AuditDepth
namespace FctCube10.Kum
def Depth (n : ℕ) (x : Pt) : Prop :=
  ∃ z s p r : ℤ, r % 2=1 ∧ (4:ℤ)^n∣z ∧ (4:ℤ)^n∣s ∧ (4:ℤ)^n∣p ∧
    Eqv x ((z:ℚ),(s:ℚ),(p:ℚ),(r:ℚ))
def IntegralPoint (x:Pt) : Prop := Depth 0 x
theorem integral_of_eqv {x : Pt} (z s p r : ℤ) (hr : r % 2=1)
    (h : Eqv x ((z:ℚ),(s:ℚ),(p:ℚ),(r:ℚ))) : IntegralPoint x :=
  ⟨z,s,p,r,hr,by simp,by simp,by simp,h⟩
theorem Depth.eqv {x y:Pt} {n:ℕ} (hx:Depth n x) (h:Eqv y x) : Depth n y := by
  obtain ⟨z,s,p,r,hr,hz,hs,hp,e⟩ := hx
  exact ⟨z,s,p,r,hr,hz,hs,hp,h.trans e⟩
theorem integral_dub (k z s p r : ℤ) (hr : r % 2=1) : D3 k z s p r % 2=1 := by
  have h1 : (r:ZMod 2)=1 := by
    have h : ((r-1:ℤ):ZMod 2)=0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mpr (by omega)
    push_cast at h; exact sub_eq_zero.mp h
  have hd : ((D3 k z s p r-1:ℤ):ZMod 2)=0 := by
    unfold D3; push_cast
    rw [h1,show (32:ZMod 2)=0 by decide, show (16:ZMod 2)=0 by decide,show (8:ZMod 2)=0 by decide]
    ring
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at hd
  omega
theorem Depth.dub (k:ℤ) {x:Pt} {n:ℕ} (hx : Depth n x) : Depth (n+1) (Kum.dub k x) := by
  obtain ⟨z,s,p,r,hr,hz,hs,hp,e⟩ := hx
  refine ⟨D0 k z s p r,D1 k z s p r,D2 k z s p r,D3 k z s p r,integral_dub _ _ _ _ _ hr,
    ?_,?_,?_,?_⟩
  · obtain ⟨Z,hZ⟩ := hz
    obtain ⟨S,hS⟩ := hs
    obtain ⟨P,hP⟩ := hp
    refine ⟨4*k*p^2*z*Z - 4*k*p*s^2*Z - 8*k*r*s*z*Z + k*s^3*S + 2*p^2*P*r - P*r^2*s + r^3*Z,?_⟩
    rw [D0,pow_succ,hZ,hS,hP]; ring
  · obtain ⟨Z,hZ⟩ := hz
    obtain ⟨S,hS⟩ := hs
    obtain ⟨P,hP⟩ := hp
    refine ⟨4*k^2*z^3*Z+8*k*p^2*s*Z-4*k*p*r*z*Z+2*k*p*s^2*S+2*k*r*s^2*Z+p*P*r^2+r^3*S,?_⟩
    rw [D1,pow_succ (4:ℤ) n,hZ,hS,hP]; ring
  · obtain ⟨Z,hZ⟩ := hz
    obtain ⟨S,hS⟩ := hs
    obtain ⟨P,hP⟩ := hp
    refine ⟨-8*k^2*s*z^2*Z-4*k*p^3*Z+3*k*p^2*s*S-6*k*p*r*s*Z-3*k*r^2*z*Z-2*k*r*s^2*S+P*r^3,?_⟩
    rw [D2,pow_succ (4:ℤ) n,hZ,hS,hP]; ring
  · have h := e.dub_eqv k
    simp only [Kum.dub,D0,D1,D2,D3] at h ⊢
    push_cast
    exact h
private theorem zero_of_deep (x:ℤ) (h : ∀ n:ℕ, ∃ y:ℤ, y % 2=1 ∧ (4:ℤ)^n ∣ x*y) : x=0 := by
  by_contra hx
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt |x| (by decide : (1:ℤ)<4)
  obtain ⟨y,hy,hd⟩ := h n
  have hc : IsCoprime (2:ℤ) y := Int.isCoprime_two_left.mpr ⟨y/2,by omega⟩
  have hc4 : IsCoprime ((4:ℤ)^n) y := (show IsCoprime (4:ℤ) y from
    by simpa [show (2:ℤ)^2=4 by decide] using hc.pow_left (m:=2)).pow_left
  have hdiv : (4:ℤ)^n ∣ x := hc4.dvd_of_dvd_mul_right hd
  have hle : (4:ℤ)^n ≤ |x| := Int.le_of_dvd (abs_pos.mpr hx) (by
    rcases le_total 0 x with h|h
    · rwa [abs_of_nonneg h]
    · rwa [abs_of_nonpos h,dvd_neg])
  exact hn.not_ge hle
theorem infinite_depth {x:Pt} (h : ∀ n:ℕ, Depth n x) : Eqv x (0,0,0,1) := by
  obtain ⟨z,s,p,r,hr,_,_,_,e⟩ := h 0
  have h' (n:ℕ) : ∃ r':ℤ, r' % 2=1 ∧ (4:ℤ)^n ∣ z*r' ∧ (4:ℤ)^n ∣ s*r' ∧ (4:ℤ)^n ∣ p*r' := by
    obtain ⟨z',s',p',r',hr',hz',hs',hp',e'⟩ := h n
    obtain ⟨q,_,hq⟩ := e.symm.trans e'
    simp only [Prod.smul_mk,smul_eq_mul,Prod.mk.injEq] at hq
    obtain ⟨hZ,hS,hP,hR⟩ := hq
    have Z : z*r'=z'*r := by
      suffices (z:ℚ)*r'=z'*r by exact_mod_cast this
      rw [hZ,hR]; ring
    have S : s*r'=s'*r := by
      suffices (s:ℚ)*r'=s'*r by exact_mod_cast this
      rw [hS,hR]; ring
    have P : p*r'=p'*r := by
      suffices (p:ℚ)*r'=p'*r by exact_mod_cast this
      rw [hP,hR]; ring
    refine ⟨r',hr',?_⟩
    rw [Z,S,P]
    exact ⟨dvd_mul_of_dvd_left hz' _, dvd_mul_of_dvd_left hs' _, dvd_mul_of_dvd_left hp' _⟩
  have hZ := zero_of_deep z fun n => by
    obtain ⟨w,hw,hz,_⟩ := h' n
    exact ⟨w,hw,hz⟩
  have hS := zero_of_deep s fun n => by
    obtain ⟨w,hw,_,hs,_⟩ := h' n
    exact ⟨w,hw,hs⟩
  have hP := zero_of_deep p fun n => by
    obtain ⟨w,hw,_,_,hp⟩ := h' n
    exact ⟨w,hw,hp⟩
  subst z s p
  refine e.trans ⟨(r:ℚ),by exact_mod_cast (show r≠0 by omega),?_⟩
  simp
theorem trivial_of_divisible {G:Type*} [Group G] (k:ℤ) (κ:G → Pt)
    (hval : ∀ j, IntegralPoint (κ j))
    (hdbl : ∀ j, Eqv (κ (j^2)) (dub k (κ j)))
    (hid : ∀ j, Eqv (κ j) (0,0,0,1) → j=1)
    (hdiv : ∀ j:G, ∃ y:G, j=y^2) (j:G) : j=1 := by
  apply hid
  apply infinite_depth
  intro n
  induction n generalizing j with
  | zero => exact hval j
  | succ n ih =>
    obtain ⟨y,rfl⟩ := hdiv j
    exact ((ih y).dub k).eqv (hdbl y)
end FctCube10.Kum
end
section
-- Cube10AuditParity
namespace FctCube10.Kum
private theorem odd_square8 {a:ℤ} (ha:a % 2=1) : (a:ZMod 8)^2=1 := by
  obtain ⟨b,hb⟩ := (show ∃ b:ℤ, a=2*b+1 from ⟨a/2,by omega⟩)
  rw [hb]; push_cast
  exact (show ∀ b:ZMod 8, (2*b+1)^2=1 by decide +kernel) _
theorem nonsquare8 {k x:ℤ} (hk:k=2187 ∨ k= -2187) (hx:(x:ZMod 8)=k)
    (y:ℚ) (hy:y^2=x) : False := by
  have hl : IsSquare x := Rat.isSquare_intCast_iff.mp ⟨y,by rw [←sq]; exact hy.symm⟩
  obtain ⟨z,rfl⟩ := hl
  rw [Int.cast_mul,←sq] at hx
  rcases hk with rfl|rfl
  · exact (show ∀ z:ZMod 8,z^2≠((2187:ℤ):ZMod 8) by decide +kernel) _ hx
  · exact (show ∀ z:ZMod 8,z^2≠((-2187:ℤ):ZMod 8) by decide +kernel) _ hx
theorem valid_infty : IntegralPoint (0,0,0,1) :=
  integral_of_eqv 0 0 0 1 (by decide) (by simpa using Eqv.refl (0,0,0,1))
theorem valid_affine (k:ℤ) (hk:k=2187 ∨ k= -2187) (x y:ℚ) (he:y^2=x^5+k) :
    IntegralPoint (0,1,x,x^2) := by
  let n := x.num
  let d := (x.den:ℤ)
  have hd : (d:ℚ)≠0 := by dsimp [d]; positivity
  have h : (n:ℚ)=x*d := by simp [n,d]
  have hn : n % 2=1 := by
    by_contra hh
    have hnd : (2:ℤ)∣n := by omega
    have hdd : d % 2=1 := by
      by_contra htt
      have ht : (2:ℕ)∣x.den := by dsimp [d] at htt; omega
      have hnt : (2:ℕ)∣x.num.natAbs := by dsimp [n] at hnd; omega
      have hj := Nat.dvd_gcd hnt ht
      rw [x.reduced.gcd_eq_one] at hj
      exact absurd hj (by decide)
    refine nonsquare8 (x:=n^5*d+k*d^6) hk ?_ (y*(d:ℚ)^3) ?_
    · obtain ⟨l,hl⟩ := hnd
      rw [hl]; push_cast
      rw [show (6:ℕ)=2*3 from rfl,pow_mul,odd_square8 hdd,mul_pow,show (2:ZMod 8)^5=0 by decide]
      ring
    · push_cast; rw [h,mul_pow,he]; ring
  refine integral_of_eqv 0 (d^2) (d*n) (n^2) ?_ ?_
  · obtain ⟨j,hj⟩ := (show ∃j:ℤ,n=2*j+1 from ⟨n/2,by omega⟩)
    rw [hj,show (2*j+1)^2=2*(2*j^2+2*j)+1 by ring]; omega
  · apply Eqv.symm
    refine ⟨(d:ℚ)^2,pow_ne_zero _ hd,?_⟩
    push_cast; rw [h]
    simp only [Prod.smul_mk,smul_eq_mul,Prod.mk.injEq]
    exact ⟨by ring,by ring,by ring,by ring⟩
private theorem two_part (z:ℤ) (hz:z≠0) : ∃ n:ℕ, ∃ u:ℤ, u % 2=1 ∧ z=2^n*u := by
  by_cases h : z % 2=1
  · exact ⟨0,z,h,by simp⟩
  obtain ⟨j,hj⟩ := (show (2:ℤ)∣z by omega)
  obtain ⟨n,u,hu,hv⟩ := two_part j (by omega)
  exact ⟨n+1,u,hu,by rw [hj,hv,pow_succ];ring⟩
termination_by z.natAbs
decreasing_by omega
private theorem even_root (z s p:ℤ) (hs:s % 2=1) (hp:p % 2=0) (n:ℕ) :
    ∃ x:ℤ, x % 2=0 ∧ (2:ℤ)^(n+1)∣z*x^2-s*x+p := by
  induction n with
  | zero => exact ⟨0,rfl,by simp;omega⟩
  | succ n ih =>
    obtain ⟨x,hx,q,hq⟩ := ih
    let a := (2:ℤ)^(n+1)
    have ha : (2:ℤ)∣a := dvd_pow_self 2 (by omega)
    change z*x^2-s*x+p=a*q at hq
    by_cases h : q % 2=0
    · obtain ⟨t,ht⟩ := (show (2:ℤ)∣q by omega)
      refine ⟨x,hx,t,?_⟩
      rw [hq,ht,pow_succ _ (n+1)]; dsimp [a];ring
    · have hh : (2:ℤ)∣q-s+2*z*x+z*a :=
        dvd_add (dvd_add (by omega) (dvd_mul_of_dvd_left (dvd_mul_right 2 z) x))
          (dvd_mul_of_dvd_right ha z)
      obtain ⟨t,ht⟩ := hh
      refine ⟨x+a,by omega,t,?_⟩
      rw [pow_succ _ (n+1)]
      change z*(x+a)^2-s*(x+a)+p=a*2*t
      linear_combination hq + a*ht
theorem simple_root_impossible {k z s p:ℤ}
    (hk:k=2187 ∨ k= -2187) (hz:z≠0) (hs:s % 2=1) (hp:p % 2=0)
    (h : ∀ x:ℤ, ∃ y:ℚ, ∃ w:ℤ, (z:ℚ)^3*(x^5+k-y^2)=(z*x^2-s*x+p:ℤ)*w) :
    False := by
  obtain ⟨n,u,hu,he⟩ := two_part z hz
  obtain ⟨x,hx,t,ht⟩ := even_root z s p hs hp (3*n+2)
  obtain ⟨y,w,hw⟩ := h x
  refine nonsquare8 (x:=u^4*(x^5+k)-8*u*t*w) hk ?_ ((u:ℚ)^2*y) ?_
  · obtain ⟨l,hl⟩ := (show (2:ℤ)∣x by omega)
    rw [hl]; push_cast
    rw [show (4:ℕ)=2*2 from rfl,pow_mul,odd_square8 hu,mul_pow,show (2:ZMod 8)^5=0 by decide,
      show (8:ZMod 8)=0 by decide]
    ring
  · rw [ht,he] at hw
    push_cast at hw ⊢
    rw [show 3*n+2+1=n*3+3 by omega,pow_add,pow_mul] at hw
    apply mul_left_cancel₀ (show ((2:ℚ)^n)^3≠0 by positivity)
    linear_combination -(u:ℚ)*hw
theorem all_even_impossible {k z s p r:ℤ}
    (hk:k=2187 ∨ k= -2187) (hz:z % 2=1) (hs:s % 2=0) (hp:p % 2=0) (hr:r % 2=0)
    (c d:ℚ)
    (hc:c^2=((z^2*p*r+z*s*p^2+k*z^4:ℤ):ℚ))
    (hd:d^2=((z^3*r+z*s^3-z^2*s*p:ℤ):ℚ)) : False := by
  have hsq : IsSquare (z^3*r+z*s^3-z^2*s*p) :=
    Rat.isSquare_intCast_iff.mp ⟨d,by rw [←sq]; exact hd.symm⟩
  obtain ⟨m,hm⟩ := hsq
  obtain ⟨s',hS⟩ := (show (2:ℤ)∣s by omega)
  obtain ⟨p',hP⟩ := (show (2:ℤ)∣p by omega)
  obtain ⟨r',hR⟩ := (show (2:ℤ)∣r by omega)
  obtain ⟨z',hZ⟩ := (show ∃ j:ℤ,z=2*j+1 from ⟨z/2,by omega⟩)
  have h4 : (4:ℤ)∣r := by
    have h : (4:ℤ)∣m*m-r := by
      rw [←hm,hS,hP,hR,hZ]
      refine ⟨4*z'^3*r'+6*z'^2*r'+3*z'*r'+2*(2*z'+1)*s'^3-(2*z'+1)^2*s'*p',by ring⟩
    have h' : ((m:ZMod 4)^2)=(r:ZMod 4) := by
      have h0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 4).mpr h
      push_cast at h0; rw [sq]; exact sub_eq_zero.mp h0
    have h0 := h'
    rw [hR,Int.cast_mul,Int.cast_ofNat] at h0
    have ht := (show ∀ a b:ZMod 4,a^2=2*b → a^2=0 by decide +kernel) _ _ h0
    rw [h'] at ht
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 4).mp ht
  obtain ⟨j,hj⟩ := h4
  refine nonsquare8 hk ?_ c hc
  rw [hS,hP,hj]; push_cast
  have h8 : (8:ZMod 8)=0 := by decide
  have hz' : (z:ZMod 8)^4=1 := by rw [show (4:ℕ)=2*2 from rfl,pow_mul,odd_square8 hz];ring
  rw [hz']
  linear_combination ((z:ZMod 8)^2*p'*j+z*s'*p'^2)*h8
end FctCube10.Kum
end
section
-- Cube10AuditValid
namespace FctCube10.Kum
open Polynomial QuadraticAlgebra
private theorem primitive (S P R:ℚ) :
    ∃ z s p r:ℤ, z≠0 ∧ (s:ℚ)=z*S ∧ (p:ℚ)=z*P ∧ (r:ℚ)=z*R ∧
      (z % 2=1 ∨ s % 2=1 ∨ p % 2=1 ∨ r % 2=1) := by
  classical
  let H := fun n:ℕ => n≠0 ∧ ∃ s p r:ℤ, (s:ℚ)=n*S ∧ (p:ℚ)=n*P ∧ (r:ℚ)=n*R
  have h : ∃ n, H n := by
    refine ⟨S.den*P.den*R.den,by positivity,S.num*P.den*R.den,P.num*S.den*R.den,
      R.num*S.den*P.den,?_,?_,?_⟩
    all_goals push_cast; rw [← Rat.mul_den_eq_num];ring
  obtain ⟨hn,s,p,r,hs,hp,hr⟩ := Nat.find_spec h
  refine ⟨Nat.find h,s,p,r,by exact_mod_cast hn,by simpa using hs,by simpa using hp,
    by simpa using hr,?_⟩
  by_contra! hc
  obtain ⟨m,hm⟩ := (show (2:ℕ)∣Nat.find h by omega)
  obtain ⟨a,ha⟩ := (show (2:ℤ)∣s by omega)
  obtain ⟨b,hb⟩ := (show (2:ℤ)∣p by omega)
  obtain ⟨c,hc'⟩ := (show (2:ℤ)∣r by omega)
  rw [ha,hm] at hs
  rw [hb,hm] at hp
  rw [hc',hm] at hr
  push_cast at hs hp hr
  exact Nat.find_min h (show m < Nat.find h by omega)
    ⟨by omega,a,b,c,by linarith only [hs],by linarith only [hp],by linarith only [hr]⟩
theorem valid_eqs (k:ℤ) (hk:k=2187 ∨ k= -2187) (S P R c d:ℚ)
    (hc : c^2=R*P+S*P^2+k) (hd : d^2=R+S^3-S*P)
    (hcd : 2*c*d=P^2-2*S^2*P-R*S) :
    IntegralPoint (1,S,P,R) := by
  obtain ⟨z,s,p,r,hz,hS,hP,hR,hprim⟩ := primitive S P R
  have hr : r % 2=1 := by
    by_contra h
    have hr0 : r % 2=0 := by omega
    have hsurf : surface k z s p r =0 := by
      suffices surface (k:ℚ) z s p r=0 by
        unfold surface at this ⊢
        exact_mod_cast this
      rw [hS,hP,hR,surface]
      linear_combination (z:ℚ)^4 *
        (4*d^2*hc+4*(R*P+S*P^2+k)*hd-(2*c*d+(P^2-2*S^2*P-R*S))*hcd)
    have hp0 : p % 2=0 := by
      obtain ⟨a,ha⟩ := (show (2:ℤ)∣r by omega)
      have he := congrArg (Int.cast : ℤ → ZMod 2) hsurf
      rw [surface,ha] at he
      push_cast at he
      rw [show (2:ZMod 2)=0 by decide,show (4:ZMod 2)=0 by decide] at he
      have hp : (p:ZMod 2)=0 := by simpa using he
      rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at hp
      omega
    by_cases hs : s % 2=1
    · refine simple_root_impossible hk hz hs hp0 ?_
      intro x
      refine ⟨c+d*x,z^2*x^3+s*z*x^2+(s^2-z*p)*x-s*p-r*z,?_⟩
      push_cast
      rw [hS,hP,hR]
      linear_combination -(z:ℚ)^3*hc - (z:ℚ)^3*(x:ℚ)*hcd - (z:ℚ)^3*(x:ℚ)^2*hd
    · refine all_even_impossible hk (show z % 2=1 by omega) (show s % 2=0 by omega) hp0 hr0
        ((z:ℚ)^2*c) ((z:ℚ)^2*d) ?_ ?_
      · push_cast; rw [hS,hP,hR]
        linear_combination (z:ℚ)^4*hc
      · push_cast; rw [hS,hP,hR]
        linear_combination (z:ℚ)^4*hd
  refine integral_of_eqv z s p r hr (Eqv.symm ⟨z,by exact_mod_cast hz,?_⟩)
  simp [hS,hP,hR]
theorem valid_quad (k:ℤ) (hk:k=2187 ∨ k= -2187) (S P c d:ℚ)
    (h:X^2-Polynomial.C S*X+Polynomial.C P ∣
      (Polynomial.C c+Polynomial.C d*X)^2-(X^5+Polynomial.C (k:ℚ))) :
    IntegralPoint (1,S,P,d^2-S^3+S*P) := by
  let t : QuadraticAlgebra ℚ (-P) S := ω
  have ht : t^2-algebraMap ℚ _ S*t+algebraMap ℚ _ P=0 := by
    rw [sq,show t*t=⟨-P,S⟩ from omega_mul_omega_eq_mk]
    ext <;> simp [t]
  obtain ⟨q,hq⟩ := h
  have he := congrArg (aeval t) hq
  simp only [map_add,map_sub,map_pow,map_mul,aeval_X,aeval_C,ht,zero_mul] at he
  have h1 := congrArg QuadraticAlgebra.re he
  have h2 := congrArg QuadraticAlgebra.im he
  simp [t,pow_succ] at h1 h2
  exact valid_eqs k hk S P (d^2-S^3+S*P) c d (by linear_combination h1) (by ring) (by linear_combination h2)
end FctCube10.Kum
end
section
-- Cube10AuditQuadratic
namespace FctCube10.AuditSelmer4
open QuadraticAlgebra
private theorem int_sieve {a b c d r s q : ℤ}
    (hb : b % 2=1) (hc : c % 2=0) (hd : d % 4=2)
    (h1 : r^2+a*s^2=c*q^2) (h2 : 2*r*s+b*s^2=d*q^2) :
    r % 2=0 ∧ s % 2=0 ∧ q % 2=0 := by
  have hd2 : d % 2=0 := by omega
  have hc0 : (c:ZMod 2)=0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mpr (by omega)
  have hd0 : (d:ZMod 2)=0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mpr (by omega)
  have hb1 : (b:ZMod 2)=1 := by
    have hh : ((b-1:ℤ):ZMod 2)=0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mpr (by omega)
    push_cast at hh
    exact sub_eq_zero.mp hh
  have hs0 : (s:ZMod 2)=0 := by
    have ht := congrArg (Int.cast : ℤ → ZMod 2) h2
    push_cast at ht
    rw [hb1,hd0,show (2:ZMod 2)=0 by decide] at ht
    simpa using ht
  have hr0 : (r:ZMod 2)=0 := by
    have ht := congrArg (Int.cast : ℤ → ZMod 2) h1
    push_cast at ht
    rw [hc0,hs0] at ht
    simpa using ht
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at hs0 hr0
  have hr : r % 2=0 := by omega
  have hs : s % 2=0 := by omega
  refine ⟨hr,hs,?_⟩
  obtain ⟨i,hi⟩ := (show (2:ℤ) ∣ r by omega)
  obtain ⟨j,hj⟩ := (show (2:ℤ) ∣ s by omega)
  have hq : d*q^2=4*(2*i*j+b*j^2) := by rw [← h2,hi,hj]; ring
  have hm : d*q^2 % 4=0 := by rw [hq]; omega
  rw [sq,Int.mul_emod,hd,Int.mul_emod q q] at hm
  have hh : q % 4=0 ∨ q % 4=1 ∨ q % 4=2 ∨ q % 4=3 := by omega
  rcases hh with h|h|h|h <;> rw [h] at hm <;> omega
private theorem int_impossible {a b c d : ℤ}
    (hb : b % 2=1) (hc : c % 2=0) (hd : d % 4=2)
    (q : ℤ) (hq : q≠0) (r s : ℤ)
    (h1 : r^2+a*s^2=c*q^2) (h2 : 2*r*s+b*s^2=d*q^2) : False := by
  obtain ⟨hr,hs,ht⟩ := int_sieve hb hc hd h1 h2
  obtain ⟨i,hi⟩ := (show (2:ℤ) ∣ r by omega)
  obtain ⟨j,hj⟩ := (show (2:ℤ) ∣ s by omega)
  obtain ⟨k,hk⟩ := (show (2:ℤ) ∣ q by omega)
  rw [hi,hj,hk] at h1 h2
  exact int_impossible (a:=a) hb hc hd k (by omega) i j
    (by linarith only [h1]) (by linarith only [h2])
termination_by q.natAbs
decreasing_by omega
abbrev QA (a b : ℤ) := QuadraticAlgebra ℚ (a:ℚ) (b:ℚ)
def incl (a b : ℤ) : QuadraticAlgebra ℤ a b →+* QA a b :=
  mapRingHom (Int.castRingHom ℚ) a b
theorem quadratic_no_square {a b : ℤ} (hb : b % 2=1)
    (v : QuadraticAlgebra ℤ a b) (hc : v.re % 2=0) (hd : v.im % 4=2)
    (y : QA a b) (he : y^2=incl a b v) : False := by
  obtain ⟨r,s⟩ := y
  rw [sq] at he
  have h1 := congrArg QuadraticAlgebra.re he
  have h2 := congrArg QuadraticAlgebra.im he
  change r*r+ (a:ℚ)*s*s = (v.re:ℚ) at h1
  change r*s + s*r + (b:ℚ)*s*s = (v.im:ℚ) at h2
  let q := (r.den:ℤ)*s.den
  let i := r.num*(s.den:ℤ)
  let j := s.num*(r.den:ℤ)
  have hq : q≠0 := by unfold q; positivity
  have hi : (i:ℚ)=r*q := by
    dsimp [i,q]; push_cast; rw [← Rat.mul_den_eq_num]; ring
  have hj : (j:ℚ)=s*q := by
    dsimp [j,q]; push_cast; rw [← Rat.mul_den_eq_num]; ring
  refine int_impossible (a:=a) hb hc hd q hq i j ?_ ?_
  · suffices (i:ℚ)^2+(a:ℚ)*(j:ℚ)^2=(v.re:ℚ)*(q:ℚ)^2 by exact_mod_cast this
    rw [hi,hj]; linear_combination (q:ℚ)^2*h1
  · suffices 2*(i:ℚ)*(j:ℚ)+(b:ℚ)*(j:ℚ)^2=(v.im:ℚ)*(q:ℚ)^2 by exact_mod_cast this
    rw [hi,hj]; linear_combination (q:ℚ)^2*h2
end FctCube10.AuditSelmer4
end
section
-- Cube10AuditSelmer4
namespace FctCube10.AuditSelmer4
open FctCube10.OddSelmer
abbrev Quad := V (ZMod 4)
def coord (A B C : ZMod 4) : Quad := (C,0,3*B,0,A)
private def good (v : Quad) : Prop :=
  (v.2.1=0 ∧ v.2.2.2.1=0 ∧ (v.2.2.2.2=0 ∨ v.2.2.2.2=1)) →
  (v.2.2.2.2=0 ∧ v.1=0 ∧ v.2.2.1=0) ∨
  (v.2.2.2.2=0 ∧ v.1=1 ∧ v.2.2.1=2) ∨
  (v.2.2.2.2=1 ∧ v.1=3 ∧ v.2.2.1=0)
private instance (v : Quad) : Decidable (good v) := by unfold good; infer_instance
set_option maxHeartbeats 6500000 in
set_option synthInstance.maxSize 2048 in
private theorem sieve4 :
    ∀ a b c d e : ZMod 4, let z := mul (a,b,c,d,e) (a,b,c,d,e)
    good (mul U z) ∧ good (mul (mul D U) z) := by decide +kernel
theorem mod4_cases {A B C : ZMod 4} (ha : A=0 ∨ A=1) (hp : A≠0 ∨ B≠0 ∨ C≠0)
    (z : Quad) (he : coord A B C=mul U (mul z z) ∨ coord A B C=mul (mul D U) (mul z z)) :
    (A=0 ∧ B=2 ∧ C=1) ∨ (A=1 ∧ B=0 ∧ C=3) := by
  obtain ⟨a,b,c,d,e⟩ := z
  obtain ⟨h₁,h₂⟩ := sieve4 a b c d e
  have hj : good (coord A B C) := by
    rcases he with h | h
    · rw [h]; exact h₁
    · rw [h]; exact h₂
  obtain hc | hc | hc := hj ⟨rfl,rfl,ha⟩
  · simp only [coord] at hc
    have hz : B=0 := (show ∀ b:ZMod 4, 3*b=0 → b=0 by decide +kernel) _ hc.2.2
    exact (hp.elim (· hc.1) (fun h => h.elim (· hz) (· hc.2.1))).elim
  · exact Or.inl ⟨hc.1, (show ∀ b:ZMod 4, 3*b=2 → b=2 by decide +kernel) B hc.2.2,hc.2.1⟩
  · exact Or.inr ⟨hc.1, (show ∀ b:ZMod 4, 3*b=0 → b=0 by decide +kernel) B hc.2.2,hc.2.1⟩
theorem mod4_linear {B C : ZMod 4} (hb : B=0 ∨ B=1 ∨ B=3)
    (hp : B≠0 ∨ C≠0) (z : Quad)
    (he : coord 0 B C=mul U (mul z z) ∨ coord 0 B C=mul (mul D U) (mul z z)) :
    False := by
  rcases mod4_cases (Or.inl rfl) (.inr hp) z he with h|h
  · rcases hb with rfl|rfl|rfl <;> exact absurd h.2.1 (by decide +kernel)
  · exact absurd h.1 (by decide +kernel)
end FctCube10.AuditSelmer4
end
section
-- Cube10AuditDirect
namespace FctCube10.AuditSelmer4
open QuadraticAlgebra
open FctCube10.OddSelmer
def HasPoint (A B C k : ℤ) : Prop :=
  ∀ (a b:ℤ) (x:QA a b), A*x^2+B*x+C=0 → ∃ y:QA a b, y^2=x^5+k
open Polynomial in
theorem hasPoint_of_mumford {A B C k : ℤ} (v : ℚ[X])
    (h : Polynomial.C (A:ℚ)*X^2+Polynomial.C (B:ℚ)*X+Polynomial.C (C:ℚ) ∣
      v^2 - (X^5+Polynomial.C (k:ℚ))) : HasPoint A B C k := by
  intro a b x hx
  obtain ⟨u,hu⟩ := h
  refine ⟨aeval x v,sub_eq_zero.mp ?_⟩
  have h' := congrArg (aeval x) hu
  simp only [map_sub,map_add,map_mul,map_pow,aeval_X,map_intCast,hx,zero_mul] at h'
  exact h'
private theorem omega_root (a b : ℤ) :
    (ω:QA a b)^2 = (a:QA a b)+(b:QA a b)*ω := by
  rw [sq,omega_mul_omega_eq_mk]
  ext <;> simp
private theorem inv_int {a b : ℤ} (m : ℤ) (hm : m ≠ 0) : ∃ r : QA a b, m*r=1 := by
  have H := (isUnit_iff_ne_zero.mpr (show (m:ℚ)≠0 by exact_mod_cast hm)).map (algebraMap ℚ (QA a b))
  rw [map_intCast] at H
  exact isUnit_iff_exists_inv.mp H
private theorem fifth_odd (m : ℤ) (hm : m % 2=1) : m^5 % 2=1 := by
  have h : (m:ZMod 2)=1 := by
    have hh : ((m-1:ℤ):ZMod 2)=0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mpr (by omega)
    push_cast at hh
    exact sub_eq_zero.mp hh
  have h5 : ((m^5-1:ℤ):ZMod 2)=0 := by push_cast; simp [h]
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h5
  omega
private theorem nonsquare {a b : ℤ} (hb : b % 2=1)
    (R S : ℤ) (hr : R % 2=0) (hs : S % 4=2) (v : QuadraticAlgebra ℤ a b)
    (y : QA a b) (he : y^2=(R:QA a b)+(S:QA a b)*ω+4*incl a b v) : False := by
  refine quadratic_no_square hb ((R:QuadraticAlgebra ℤ a b)+(S:QuadraticAlgebra ℤ a b)*ω+4*v)
    ?_ ?_ y ?_
  · simp; omega
  · simp; omega
  · have hw : incl a b ω=ω := rfl
    simp only [map_add,map_mul,map_intCast,map_ofNat,hw,he]
theorem exclude_reciprocal {A B C k : ℤ} (ha : A % 4=0) (han : A≠0) (hb : B % 4=2)
    (hc : C % 4=1) (h : HasPoint A B C k) : False := by
  obtain ⟨m,rfl⟩ := (show (4:ℤ) ∣ A by omega)
  obtain ⟨n,rfl⟩ := (show (2:ℤ) ∣ B by omega)
  let a := -m*C
  let b := -n
  let t : QA a b := ω
  have ht : t^2 + n*t + (m:QA a b)*C=0 := by
    have hh := omega_root a b
    change t^2= ((-m*C:ℤ):QA a b)+((-n:ℤ):QA a b)*t at hh
    push_cast at hh
    linear_combination hh
  obtain ⟨r,hr⟩ := inv_int (a:=a) (b:=b) (2*m) (by omega)
  push_cast at hr
  let x := -(t+n)*r
  have hx : 2*(m:QA a b)*x= -(t+n) := by
    dsimp [x]; linear_combination -(t+n)*hr
  have hxt : 2*t*x=C := by
    dsimp [x]; linear_combination -2*r*ht + C*hr
  have he : ((4*m:ℤ):QA a b)*x^2+((2*n:ℤ):QA a b)*x+C=0 := by
    push_cast
    linear_combination 2*x*hx - hxt
  obtain ⟨y,hy⟩ := h a b x he
  have hc5 := fifth_odd C (by omega)
  refine nonsquare (a:=a) (b:=b) (by dsimp [b]; omega) 0 (2*C^5) (by decide) (by omega)
    (16*(k:QuadraticAlgebra ℤ a b)*ω^6) ((2*t)^3*y) ?_
  have hw : incl a b ω=ω := rfl
  simp only [map_mul,map_pow,map_intCast,map_ofNat,hw,Int.cast_zero,zero_add]
  push_cast
  change ((2*t)^3*y)^2=2*(C:QA a b)^5*t+4*(16*(k:QA a b)*t^6)
  rw [mul_pow,hy]
  calc
    _ = 2*(2*t*x)^5*t+4*(16*(k:QA a b)*t^6) := by ring
    _ = _ := by rw [hxt]
theorem exclude_offset {A B C k : ℤ} (ha : A % 4=1) (hb : B % 4=0)
    (hc : C % 4=3) (hk : k % 2=1) (h : HasPoint A B C k) : False := by
  obtain ⟨n,rfl⟩ := (show (4:ℤ) ∣ B by omega)
  obtain ⟨m,hm⟩ := (show (4:ℤ) ∣ A+4*n+C by omega)
  let a := -A*m
  let b := -(A+2*n)
  let t : QA a b := ω
  have ht : t^2 + ((A:QA a b)+2*n)*t + (A:QA a b)*m=0 := by
    have hh := omega_root a b
    change t^2= ((-A*m:ℤ):QA a b)+((-(A+2*n):ℤ):QA a b)*t at hh
    push_cast at hh
    linear_combination hh
  obtain ⟨r,hr⟩ := inv_int (a:=a) (b:=b) A (by omega)
  let x := (A+2*t)*r
  have hx : (A:QA a b)*x= A+2*t := by
    dsimp [x]; linear_combination (A+2*t)*hr
  have he : (A:QA a b)*x^2+((4*n:ℤ):QA a b)*x+C=0 := by
    have hh := congrArg (Int.cast : ℤ → QA a b) hm
    push_cast at hh ⊢
    have hh' : (A:QA a b)*(A*x^2+4*n*x+C)=0 := by
      linear_combination (A*x+A+2*t+4*n)*hx+4*ht + A*hh
    linear_combination r*hh' - (A*x^2+4*n*x+C)*hr
  obtain ⟨y,hy⟩ := h a b x he
  have ha5 := fifth_odd A (by omega)
  have h0 : ((k+1)*A^6) % 2=0 := by
    rw [Int.mul_emod,show (k+1) % 2=0 by omega]; simp
  let T : QuadraticAlgebra ℤ a b := ω
  let W := 10*(A:QuadraticAlgebra ℤ a b)^4*T^2 + 20*(A:QuadraticAlgebra ℤ a b)^3*T^3+
           20*(A:QuadraticAlgebra ℤ a b)^2*T^4 + 8*(A:QuadraticAlgebra ℤ a b)*T^5
  refine nonsquare (a:=a) (b:=b) (by dsimp [b]; omega) ((k+1)*A^6) (10*A^5) h0 (by omega)
    W ((A:QA a b)^3*y) ?_
  have hw : incl a b ω=ω := rfl
  simp only [W,T,map_add,map_mul,map_pow,map_intCast,map_ofNat,hw]
  push_cast
  rw [mul_pow,hy]
  calc
    _ = (A:QA a b)*(A*x)^5+k*(A:QA a b)^6 := by ring
    _ = _ := by rw [hx]; dsimp [t]; ring
private theorem residue (n : ℤ) (m : ℕ) (hm : m<4) (h : (n:ZMod 4)=(m:ZMod 4)) : n % 4=m := by
  have hh := ZMod.val_intCast (n:=4) n
  rw [h, ZMod.val_natCast_of_lt hm] at hh
  omega
theorem direct_exclusion {A B C k : ℤ} (ha : A % 4=0 ∨ A % 4=1) (han : A≠0)
    (hp : (A:ZMod 4)≠0 ∨ (B:ZMod 4)≠0 ∨ (C:ZMod 4)≠0)
    (hk : k % 2=1) (h : HasPoint A B C k)
    (z : Quad) (he : coord A B C=mul U (mul z z) ∨ coord A B C=mul (mul D U) (mul z z)) :
    False := by
  have hA : (A:ZMod 4)=0 ∨ (A:ZMod 4)=1 := by
    rcases ha with h1|h1
    · exact Or.inl ((ZMod.intCast_zmod_eq_zero_iff_dvd _ 4).mpr (by omega))
    · have hh : ((A-1:ℤ):ZMod 4)=0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 4).mpr (by omega)
      push_cast at hh
      exact Or.inr (sub_eq_zero.mp hh)
  rcases mod4_cases hA hp z he with ⟨h1,h2,h3⟩|⟨h1,h2,h3⟩
  · exact exclude_reciprocal (residue A 0 (by decide) h1) han (residue B 2 (by decide) h2)
      (residue C 1 (by decide) h3) h
  · exact exclude_offset (residue A 1 (by decide) h1) (residue B 0 (by decide) h2)
      (residue C 3 (by decide) h3) hk h
end FctCube10.AuditSelmer4
end
section
-- Cube10AuditPlusTable
namespace FctCube10.AuditSelmer4
open FctCube10.OddSelmer
private def dgood (v : Quad) : Prop :=
  (v.2.1=0 ∧ v.2.2.2.1=0 ∧ (v.2.2.2.2=0 ∨ v.2.2.2.2=1)) →
  (v.2.2.2.2=0 ∧ v.1=0 ∧ v.2.2.1=0) ∨
  (v.2.2.2.2=1 ∧ ((v.1=2 ∧ (v.2.2.1=0 ∨ v.2.2.1=1)) ∨
    (v.1=3 ∧ v.2.2.1=3)))
private instance (v : Quad) : Decidable (dgood v) := by unfold dgood; infer_instance
set_option maxHeartbeats 4500000 in
set_option synthInstance.maxSize 2048 in
private theorem d_sieve4 :
    ∀ a b c d e : ZMod 4, dgood (mul D (mul (a,b,c,d,e) (a,b,c,d,e))) := by decide +kernel
def DShape (A B C : ZMod 4) : Prop :=
  A=1 ∧ ((C=2 ∧ (B=0 ∨ B=1)) ∨ (C=3 ∧ B=3))
instance (A B C : ZMod 4) : Decidable (DShape A B C) := by unfold DShape; infer_instance
theorem plus_d_cases {A B C : ZMod 4} (ha : A=0 ∨ A=1) (hp : A≠0 ∨ B≠0 ∨ C≠0)
    (z : Quad) (he : coord A (-B) C=mul D (mul z z)) : DShape A B C := by
  obtain ⟨a,b,c,d,e⟩ := z
  have hj : dgood (coord A (-B) C) := by rw [he]; exact d_sieve4 _ _ _ _ _
  obtain hc | hc := hj ⟨rfl,rfl,ha⟩
  · simp only [coord] at hc
    have hz : B=0 := (show ∀ b:ZMod 4, 3*(-b)=0 → b=0 by decide +kernel) _ hc.2.2
    exact (hp.elim (· hc.1) (fun h => h.elim (· hz) (· hc.2.1))).elim
  · have eB : 3*(-B)=B := (show ∀ b:ZMod 4, 3*(-b)=b by decide +kernel) _
    simpa only [DShape,coord,eB] using hc
end FctCube10.AuditSelmer4
end
section
-- Cube10AuditPositive
namespace FctCube10.AuditSelmer4
open QuadraticAlgebra
open FctCube10.OddSelmer
private def impossible4 (a b c d : ZMod 4) : Prop :=
  ∀ r s q : ZMod 4, r^2+a*s^2=c*q^2 → 2*r*s+b*s^2=d*q^2 →
    2*r=0 ∧ 2*s=0 ∧ 2*q=0
private instance (a b c d : ZMod 4) : Decidable (impossible4 a b c d) := by
  unfold impossible4; infer_instance
private theorem descent4 {a b c d : ℤ} (h : impossible4 a b c d)
    (q : ℤ) (hq : q≠0) (r s : ℤ)
    (h1 : r^2+a*s^2=c*q^2) (h2 : 2*r*s+b*s^2=d*q^2) : False := by
  have he1 := congrArg (Int.cast : ℤ → ZMod 4) h1
  have he2 := congrArg (Int.cast : ℤ → ZMod 4) h2
  push_cast at he1 he2
  obtain ⟨hr,hs,ht⟩ := h _ _ _ he1 he2
  have even (n : ℤ) (hn : 2*(n:ZMod 4)=0) : (2:ℤ) ∣ n := by
    have hu : ((2*n:ℤ):ZMod 4)=0 := by push_cast; exact hn
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at hu
    omega
  obtain ⟨i,hi⟩ := even r hr
  obtain ⟨j,hj⟩ := even s hs
  obtain ⟨k,hk⟩ := even q ht
  rw [hi,hj,hk] at h1 h2
  exact descent4 h k (by omega) i j (by linarith only [h1]) (by linarith only [h2])
termination_by q.natAbs
decreasing_by omega
private theorem no_square4 {a b : ℤ}
    (v : QuadraticAlgebra ℤ a b) (h : impossible4 a b v.re v.im)
    (y : QA a b) (he : y^2=incl a b v) : False := by
  obtain ⟨r,s⟩ := y
  rw [sq] at he
  have h1 := congrArg QuadraticAlgebra.re he
  have h2 := congrArg QuadraticAlgebra.im he
  change r*r+ (a:ℚ)*s*s = (v.re:ℚ) at h1
  change r*s + s*r + (b:ℚ)*s*s = (v.im:ℚ) at h2
  let q := (r.den:ℤ)*s.den
  let i := r.num*(s.den:ℤ)
  let j := s.num*(r.den:ℤ)
  have hq : q≠0 := by unfold q; positivity
  have hi : (i:ℚ)=r*q := by
    dsimp [i,q]; push_cast; rw [← Rat.mul_den_eq_num]; ring
  have hj : (j:ℚ)=s*q := by
    dsimp [j,q]; push_cast; rw [← Rat.mul_den_eq_num]; ring
  refine descent4 h q hq i j ?_ ?_
  · suffices (i:ℚ)^2+(a:ℚ)*(j:ℚ)^2=(v.re:ℚ)*(q:ℚ)^2 by exact_mod_cast this
    rw [hi,hj]; linear_combination (q:ℚ)^2*h1
  · suffices 2*(i:ℚ)*(j:ℚ)+(b:ℚ)*(j:ℚ)^2=(v.im:ℚ)*(q:ℚ)^2 by exact_mod_cast this
    rw [hi,hj]; linear_combination (q:ℚ)^2*h2
private theorem fifth_coord (a b : ℤ) :
    (ω:QuadraticAlgebra ℤ a b)^5 = ⟨2*a^2*b+a*b^3,a^2+3*a*b^2+b^4⟩ := by
  ext <;> simp [pow_succ] <;> ring
set_option maxHeartbeats 1800000 in
private theorem d_unsq : ∀ A B C : ZMod 4, DShape A B C →
    let a := -A*C
    let b := -B
    impossible4 a b (A*(2*a^2*b+a*b^3)+2187*A^6) (A*(a^2+3*a*b^2+b^4)) := by
  decide +kernel
theorem d_exclusion {A B C : ℤ} (ha : (A:ZMod 4)=0 ∨ (A:ZMod 4)=1) (han : A≠0)
    (hp : (A:ZMod 4)≠0 ∨ (B:ZMod 4)≠0 ∨ (C:ZMod 4)≠0)
    (h : HasPoint A B C 2187)
    (z : Quad) (he : coord A (-(B:ZMod 4)) C=mul D (mul z z)) : False := by
  have ds := plus_d_cases ha hp z he
  let a := -A*C
  let b := -B
  let t : QA a b := ω
  have ht : t^2+B*t+(A:QA a b)*C=0 := by
    rw [sq, show t*t=⟨(a:ℚ),(b:ℚ)⟩ from omega_mul_omega_eq_mk]
    ext <;> simp [t] <;> dsimp [a,b] <;> push_cast <;> ring
  have H := (isUnit_iff_ne_zero.mpr (show (A:ℚ)≠0 by exact_mod_cast han)).map (algebraMap ℚ (QA a b))
  rw [map_intCast] at H
  obtain ⟨r,hr⟩ := isUnit_iff_exists_inv.mp H
  let x := t*r
  have hx : (A:QA a b)*x=t := by dsimp [x]; linear_combination t*hr
  have hq : (A:QA a b)*x^2+B*x+C=0 := by
    have hh' : (A:QA a b)*(A*x^2+B*x+C)=0 := by
      linear_combination (A*x+t+B)*hx + ht
    linear_combination r*hh' - (A*x^2+B*x+C)*hr
  obtain ⟨y,hy⟩ := h a b x hq
  let V' : QuadraticAlgebra ℤ a b := (A:QuadraticAlgebra ℤ a b)*ω^5+2187*(A:QuadraticAlgebra ℤ a b)^6
  refine no_square4 V' ?_ ((A:QA a b)^3*y) ?_
  · unfold V'
    rw [fifth_coord,← Int.cast_pow A 6]
    simp only [re_add,im_add,re_mul,im_mul,re_intCast,im_intCast,re_ofNat,im_ofNat]
    simpa [a,b] using d_unsq _ _ _ ds
  · have hw : incl a b ω=ω := rfl
    simp only [V',map_add,map_mul,map_pow,map_intCast,map_ofNat,hw]
    push_cast
    rw [mul_pow,hy]
    calc
      _ = (A:QA a b)*(A*x)^5+2187*(A:QA a b)^6 := by ring
      _ = _ := by rw [hx]
end FctCube10.AuditSelmer4
end
section
-- Cube10AuditNormalize
namespace FctCube10.AuditSelmer4
open FctCube10.OddSelmer
inductive Tag | u | d | du
deriving DecidableEq
def base (R : Type*) [CommRing R] : Tag → V R
| .u => (1,2,-1,-1,0)
| .d => (27,0,27,0,9)
| .du => mul (27,0,27,0,9) (1,2,-1,-1,0)
def vec {R : Type*} [CommRing R] (A B C : R) : V R := (C,0,3*B,0,9*A)
def liftV (R : Type*) [CommRing R] (x : V ℤ) : V R := (x.1,x.2.1,x.2.2.1,x.2.2.2.1,x.2.2.2.2)
def scale (q : ℚ) (x : V ℚ) : V ℚ :=
  (q*x.1,q*x.2.1,q*x.2.2.1,q*x.2.2.2.1,q*x.2.2.2.2)
private theorem lift_mul (R : Type*) [CommRing R] (x y : V ℤ) :
    liftV R (mul x y)=mul (liftV R x) (liftV R y) := by
  obtain ⟨a,b,c,d,e⟩ := x
  obtain ⟨f,g,h,i,j⟩ := y
  dsimp [liftV,mul]; push_cast; rfl
private theorem lift_vec (R : Type*) [CommRing R] (A B C : ℤ) :
    liftV R (vec A B C)=vec (A:R) B C := by
  dsimp [liftV,vec]; push_cast; rfl
private theorem lift_base (R : Type*) [CommRing R] (t : Tag) :
    liftV R (base ℤ t)=base R t := by
  cases t <;> norm_num [base,liftV,mul]
private theorem lift_injective : Function.Injective (liftV ℚ) := by
  rintro ⟨a,b,c,d,e⟩ ⟨f,g,h,i,j⟩ he
  simpa [liftV] using he
private theorem scale_square (t : Tag) (q : ℚ) (z : V ℚ) :
    mul (base ℚ t) (mul (scale q z) (scale q z)) =
      scale (q^2) (mul (base ℚ t) (mul z z)) := by
  obtain ⟨a,b,c,d,e⟩ := z
  generalize base ℚ t = x
  obtain ⟨f,g,h,i,j⟩ := x
  dsimp [mul,scale]
  simp only [Prod.mk.injEq]
  repeat' apply And.intro
  all_goals ring
private theorem scale_vec (q A B C : ℚ) :
    scale q (vec A B C) = vec (q*A) (q*B) (q*C) := by
  simp [vec,scale,mul_left_comm]
set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 900000 in
private theorem reduced_two : ∀ t : Tag, ∀ a b c d e : ZMod 2,
    mul (base (ZMod 2) t) (mul (a,b,c,d,e) (a,b,c,d,e))=(0,0,0,0,0) →
      a=0 ∧ b=0 ∧ c=0 ∧ d=0 ∧ e=0 := by intro t; cases t <;> decide +kernel
private theorem exists_common (l : List ℚ) :
    ∃ q : ℕ, q≠0 ∧ ∀ x ∈ l, ∃ n : ℤ, (n:ℚ)=q*x := by
  induction l with
  | nil => exact ⟨1,one_ne_zero,by simp⟩
  | cons x l ih =>
    obtain ⟨q,hq,h⟩ := ih
    refine ⟨x.den*q,mul_ne_zero x.den_ne_zero hq,?_⟩
    intro y hy
    rcases List.mem_cons.mp hy with rfl|h'
    · refine ⟨y.num*(q:ℤ),?_⟩
      push_cast
      rw [← Rat.mul_den_eq_num]
      ring
    · obtain ⟨n,hn⟩ := h y h'
      refine ⟨x.den*n,?_⟩
      push_cast; rw [hn]; ring
private def Cleared (A B C : ℚ) (z : V ℚ) (q : ℕ) : Prop :=
  q≠0 ∧ ∃ a b c : ℤ, ∃ w : V ℤ, (a:ℚ)=(q:ℚ)^2*A ∧ (b:ℚ)=(q:ℚ)^2*B ∧
    (c:ℚ)=(q:ℚ)^2*C ∧ liftV ℚ w=scale q z
private theorem cleared_exists (A B C : ℚ) (z : V ℚ) : ∃ q : ℕ, Cleared A B C z q := by
  obtain ⟨r,s,t,u,v⟩ := z
  obtain ⟨q,hq,h⟩ := exists_common [A,B,C,r,s,t,u,v]
  obtain ⟨a,ha⟩ := h A (by simp)
  obtain ⟨b,hb⟩ := h B (by simp)
  obtain ⟨c,hc⟩ := h C (by simp)
  obtain ⟨r',hr⟩ := h r (by simp)
  obtain ⟨s',hs⟩ := h s (by simp)
  obtain ⟨t',ht⟩ := h t (by simp)
  obtain ⟨u',hu⟩ := h u (by simp)
  obtain ⟨v',hv⟩ := h v (by simp)
  refine ⟨q,hq,q*a,q*b,q*c,(r',s',t',u',v'),?_,?_,?_,?_⟩
  · push_cast; rw [ha]; ring
  · push_cast; rw [hb]; ring
  · push_cast; rw [hc]; ring
  · simp [liftV,scale,hr,hs,ht,hu,hv]
private theorem clear_integral {A B C : ℚ} {z:V ℚ} {t:Tag}
    (he : vec A B C=mul (base ℚ t) (mul z z))
    {q : ℕ} {a b c : ℤ} {w: V ℤ} (ha : (a:ℚ)=(q:ℚ)^2*A) (hb : (b:ℚ)=(q:ℚ)^2*B)
    (hc : (c:ℚ)=(q:ℚ)^2*C) (hw : liftV ℚ w=scale q z) :
    vec a b c=mul (base ℤ t) (mul w w) := by
  apply lift_injective
  rw [lift_vec,lift_mul,lift_mul,lift_base,hw,scale_square,←he,scale_vec,ha,hb,hc]
private theorem q_even {A B C : ℚ} (hm : A=1 ∨ B=1 ∨ B= -1 ∨ C=1)
    {q : ℕ} {a b c : ℤ} (ha : (a:ℚ)=(q:ℚ)^2*A) (hb : (b:ℚ)=(q:ℚ)^2*B)
    (hc : (c:ℚ)=(q:ℚ)^2*C) (da : (4:ℤ)∣a) (db : (4:ℤ)∣b) (dc : (4:ℤ)∣c) :
    (2:ℕ)∣q := by
  have hh : (4:ℤ) ∣ (q:ℤ)^2 := by
    rcases hm with h|h|h|h
    · rw [h,mul_one] at ha
      rw [← (show a=(q:ℤ)^2 by exact_mod_cast ha)]; exact da
    · rw [h,mul_one] at hb
      rw [← (show b=(q:ℤ)^2 by exact_mod_cast hb)]; exact db
    · rw [h,mul_neg_one] at hb
      rw [← dvd_neg,← (show b= -(q:ℤ)^2 by exact_mod_cast hb)]; exact db
    · rw [h,mul_one] at hc
      rw [← (show c=(q:ℤ)^2 by exact_mod_cast hc)]; exact dc
  have h2 : (2:ℤ)∣(q:ℤ)^2 := dvd_trans (by decide : (2:ℤ)∣4) hh
  exact_mod_cast (Int.prime_iff_natAbs_prime.mpr (by decide : Nat.Prime (2:ℤ).natAbs)).dvd_of_dvd_pow h2
private theorem halved {A B C : ℚ} {z:V ℚ} {t:Tag}
    (hm : A=1 ∨ B=1 ∨ B= -1 ∨ C=1)
    {q : ℕ} (hq:q≠0) {a b c : ℤ} {w:V ℤ}
    (ha : (a:ℚ)=(q:ℚ)^2*A) (hb : (b:ℚ)=(q:ℚ)^2*B)
    (hc : (c:ℚ)=(q:ℚ)^2*C) (hw : liftV ℚ w=scale q z)
    (he : vec a b c=mul (base ℤ t) (mul w w))
    (da : (a:ZMod 4)=0) (db : (b:ZMod 4)=0) (dc : (c:ZMod 4)=0) :
    ∃ q' < q, Cleared A B C z q' := by
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at da db dc
  obtain ⟨q',rfl⟩ := q_even hm ha hb hc da db dc
  obtain ⟨i,rfl⟩ := da
  obtain ⟨j,rfl⟩ := db
  obtain ⟨k,rfl⟩ := dc
  obtain ⟨r,s,x,u,v⟩ := w
  have h2 := congrArg (liftV (ZMod 2)) he
  rw [lift_vec,lift_mul,lift_mul,lift_base] at h2
  have h4 : (4:ZMod 2)=0 := by decide
  push_cast at h2
  rw [h4,zero_mul,zero_mul,zero_mul] at h2
  have h0 : vec (0:ZMod 2) 0 0=(0,0,0,0,0) := by simp [vec]
  rw [h0] at h2
  obtain ⟨hr,hs,hx,hu,hv⟩ := reduced_two t r s x u v h2.symm
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at hr hs hx hu hv
  obtain ⟨r',rfl⟩ := hr
  obtain ⟨s',rfl⟩ := hs
  obtain ⟨x',rfl⟩ := hx
  obtain ⟨u',rfl⟩ := hu
  obtain ⟨v',rfl⟩ := hv
  refine ⟨q',by omega,by omega,i,j,k,(r',s',x',u',v'),?_,?_,?_,?_⟩
  · push_cast at ha; linarith only [ha]
  · push_cast at hb; linarith only [hb]
  · push_cast at hc; linarith only [hc]
  · simp only [liftV,scale,Prod.mk.injEq,Int.cast_mul,Int.cast_ofNat,Nat.cast_mul,Nat.cast_ofNat] at hw ⊢
    obtain ⟨hr,hs,hx,hu,hv⟩ := hw
    exact ⟨by linarith only [hr], by linarith only [hs], by linarith only [hx],
      by linarith only [hu], by linarith only [hv]⟩
theorem normalize_witness {A B C : ℚ} {z:V ℚ} {t:Tag}
    (hm : A=1 ∨ B=1 ∨ B= -1 ∨ C=1)
    (he : vec A B C=mul (base ℚ t) (mul z z)) :
    ∃ q : ℕ, q≠0 ∧ ∃ a b c : ℤ, ∃ w : Quad,
      (a:ℚ)=(q:ℚ)^2*A ∧ (b:ℚ)=(q:ℚ)^2*B ∧ (c:ℚ)=(q:ℚ)^2*C ∧
      ((a:ZMod 4)≠0 ∨ (b:ZMod 4)≠0 ∨ (c:ZMod 4)≠0) ∧
      coord a b c=mul (base (ZMod 4) t) (mul w w) := by
  classical
  have h0 := cleared_exists A B C z
  obtain ⟨hq,a,b,c,w,ha,hb,hc,hw⟩ := Nat.find_spec h0
  have hi := clear_integral he ha hb hc hw
  refine ⟨_,hq,a,b,c,liftV (ZMod 4) w,ha,hb,hc,?_,?_⟩
  · by_contra! h
    obtain ⟨q',hsmall,hclr⟩ := halved hm hq ha hb hc hw hi h.1 h.2.1 h.2.2
    exact (Nat.find_min h0 hsmall) hclr
  · have e := congrArg (liftV (ZMod 4)) hi
    rw [lift_vec,lift_mul,lift_mul,lift_base] at e
    simpa only [vec,coord,show (9:ZMod 4)=1 by decide,one_mul] using e
end FctCube10.AuditSelmer4
end
section
-- Cube10AuditRational
namespace FctCube10.AuditSelmer4
open FctCube10.OddSelmer Polynomial
private theorem gettag {e:V ℚ} (he : e=(1,2,-1,-1,0) ∨ e=(27,0,27,0,9) ∨
    e=mul (27,0,27,0,9) (1,2,-1,-1,0)) : ∃ t:Tag, e=base ℚ t := by
  rcases he with h|h|h
  · exact ⟨.u,h⟩
  · exact ⟨.d,h⟩
  · exact ⟨.du,h⟩
private theorem sq4 (q:ℕ) : ((q:ℕ):ZMod 4)^2=0 ∨ ((q:ℕ):ZMod 4)^2=1 :=
  (show ∀ n:ZMod 4, n^2=0 ∨ n^2=1 by decide +kernel) _
private theorem linear_const {B C : ℚ} (hB : B=1 ∨ B= -1 ∨ (B=0 ∧ C=1))
    (t:Tag) (z:V ℚ) (he : vec 0 B C=mul (base ℚ t) (mul z z)) : False := by
  have hm : (0:ℚ)=1 ∨ B=1 ∨ B= -1 ∨ C=1 := by tauto
  obtain ⟨q,_,a,b,c,w,ha,hb,_,hp,h4⟩ := normalize_witness hm he
  have az : a=0 := by simpa using ha
  subst a
  rw [Int.cast_zero] at h4 hp
  have hp' : (b:ZMod 4)≠0 ∨ (c:ZMod 4)≠0 := hp.resolve_left (not_not.mpr rfl)
  have hb' : (b:ZMod 4)=0 ∨ (b:ZMod 4)=1 ∨ (b:ZMod 4)=3 := by
    have hq := sq4 q
    rcases hB with h|h|h
    · rw [h,mul_one] at hb
      have e : b=(q:ℤ)^2 := by exact_mod_cast hb
      rw [e]; push_cast; tauto
    · rw [h,mul_neg_one] at hb
      have e : b= -(q:ℤ)^2 := by exact_mod_cast hb
      rw [e]; push_cast
      rcases hq with e|e <;> rw [e] <;> decide +kernel
    · rw [h.1,mul_zero] at hb
      have e : b=0 := by exact_mod_cast hb
      simp [e]
  cases t with
  | u => exact mod4_linear hb' hp' w (.inl h4)
  | du => exact mod4_linear hb' hp' w (.inr h4)
  | d =>
    have eh : coord 0 (- (-(b:ZMod 4))) c=mul D (mul w w) := by rw [neg_neg]; exact h4
    have hs := plus_d_cases (.inl rfl) (Or.inr (by simpa using hp')) w eh
    exact absurd hs.1 (by decide)
private theorem leading {a : ℤ} {q : ℕ} (hq:q≠0) (ha:(a:ℚ)=(q:ℚ)^2*1) :
    a≠0 ∧ ((a:ZMod 4)=0 ∨ (a:ZMod 4)=1) ∧ (a % 4=0 ∨ a % 4=1) := by
  rw [mul_one] at ha
  have hh : a=(q:ℤ)^2 := by exact_mod_cast ha
  subst a
  have hs := sq4 q
  refine ⟨by positivity,by push_cast; exact hs,?_⟩
  have h := ZMod.val_intCast (n:=4) ((q:ℤ)^2)
  rw [Int.cast_pow,Int.cast_natCast] at h
  rcases hs with hq'|hq'
  · rw [hq',ZMod.val_zero] at h
    left; omega
  · rw [hq',show (1:ZMod 4).val=1 by decide] at h
    right; omega
private theorem scale_point {B C : ℚ} {k:ℤ} (v : ℚ[X])
    (h : X^2+Polynomial.C B*X+Polynomial.C C ∣ v^2-(X^5+Polynomial.C (k:ℚ)))
    {q:ℕ} {a b c:ℤ} (ha:(a:ℚ)=(q:ℚ)^2*1) (hb:(b:ℚ)=(q:ℚ)^2*B) (hc:(c:ℚ)=(q:ℚ)^2*C) (hq:q≠0) :
    HasPoint a b c k := by
  apply hasPoint_of_mumford v
  rw [ha,hb,hc,map_mul,map_mul,map_mul,map_one]
  have h0 : IsUnit (Polynomial.C ((q:ℚ)^2)) := (isUnit_iff_ne_zero.mpr (by positivity : (q:ℚ)^2 ≠ 0)).map Polynomial.C
  rw [show Polynomial.C ((q:ℚ)^2)*1*X^2+Polynomial.C ((q:ℚ)^2)*Polynomial.C B*X+
      Polynomial.C ((q:ℚ)^2)*Polynomial.C C = Polynomial.C ((q:ℚ)^2)*(X^2+Polynomial.C B*X+Polynomial.C C) by ring]
  obtain ⟨s,hs⟩ := isUnit_iff_exists_inv.mp h0
  refine dvd_trans ⟨s,?_⟩ h
  linear_combination -(X^2+Polynomial.C B*X+Polynomial.C C)*hs
private theorem signs {a b c k:ℤ} (h1:(a:ZMod 4)=0 ∨ (a:ZMod 4)=1)
    (h2:a % 4=0 ∨ a % 4=1) (hn:a≠0) (hk:k % 2=1)
    (hp : (a:ZMod 4)≠0 ∨ (b:ZMod 4)≠0 ∨ (c:ZMod 4)≠0) (h : HasPoint a (-b) c k)
    (z:Quad) (he : coord a b c=mul U (mul z z) ∨ coord a b c=mul (mul D U) (mul z z)) : False := by
  have hb : - (b:ZMod 4)=(b:ZMod 4) := by
    rcases mod4_cases h1 hp z he with ⟨_,e,_⟩|⟨_,e,_⟩ <;> rw [e] <;> decide
  exact direct_exclusion h2 hn (by simpa using hp) hk h z (by rw [Int.cast_neg,hb]; exact he)
theorem neg_quad {B C : ℚ} (v : ℚ[X])
    (h : X^2+Polynomial.C B*X+Polynomial.C C ∣ v^2-(X^5-2187)) (z : V ℚ)
    (he : (C,0,3*B,0,9)=mul (1,2,-1,-1,0) (mul z z)) : False := by
  have e : vec 1 B C=mul (base ℚ .u) (mul z z) := by simpa [vec,base] using he
  obtain ⟨q,hq,a,b,c,w,ha,hb,hc,hp,h4⟩ := normalize_witness (.inl rfl) e
  obtain ⟨hne,_,h2⟩ := leading hq ha
  have hV := scale_point (k:= -2187) v (by norm_num [sub_eq_add_neg] at h ⊢; exact h) ha hb hc hq
  exact direct_exclusion h2 hne hp (by decide) hV w (.inl h4)
theorem neg_linear (C : ℚ) (z : V ℚ) (he : (C,0,-3,0,0)=mul (1,2,-1,-1,0) (mul z z)) : False :=
  linear_const (B:= -1) (C:=C) (.inr (.inl rfl)) .u z (by simpa [vec,base] using he)
theorem neg_const (z : V ℚ) (he : (1,0,0,0,0)=mul (1,2,-1,-1,0) (mul z z)) : False :=
  linear_const (B:=0) (C:=1) (.inr (.inr ⟨rfl,rfl⟩)) .u z (by simpa [vec,base] using he)
theorem plus_quad {B C : ℚ} (v : ℚ[X])
    (h : X^2+Polynomial.C B*X+Polynomial.C C ∣ v^2-(X^5+2187)) (e z:V ℚ)
    (he : e=(1,2,-1,-1,0) ∨ e=(27,0,27,0,9) ∨ e=mul (27,0,27,0,9) (1,2,-1,-1,0))
    (hs : (C,0,-3*B,0,9)=mul e (mul z z)) : False := by
  obtain ⟨t,rfl⟩ := gettag he
  have e : vec 1 (-B) C=mul (base ℚ t) (mul z z) := by simpa [vec] using hs
  obtain ⟨q,hq,a,b,c,w,ha,hb,hc,hp,h4⟩ := normalize_witness (.inl rfl) e
  obtain ⟨hne,h1,h2⟩ := leading hq ha
  have hb' : ((-b:ℤ):ℚ)=(q:ℚ)^2*B := by rw [Int.cast_neg,hb]; ring
  have hV := scale_point (k:=2187) v (by norm_num; exact h) ha hb' hc hq
  cases t with
  | u => exact signs h1 h2 hne (by decide) hp hV w (.inl h4)
  | du => exact signs h1 h2 hne (by decide) hp hV w (.inr h4)
  | d => exact d_exclusion h1 hne (by simpa using hp) hV w (by rw [Int.cast_neg,neg_neg]; exact h4)
theorem plus_linear (C:ℚ) (e z:V ℚ)
    (he : e=(1,2,-1,-1,0) ∨ e=(27,0,27,0,9) ∨ e=mul (27,0,27,0,9) (1,2,-1,-1,0))
    (hs : (C,0,3,0,0)=mul e (mul z z)) : False := by
  obtain ⟨t,rfl⟩ := gettag he
  exact linear_const (B:=1) (C:=C) (.inl rfl) t z (by simpa [vec] using hs)
theorem plus_const (e z:V ℚ)
    (he : e=(1,2,-1,-1,0) ∨ e=(27,0,27,0,9) ∨ e=mul (27,0,27,0,9) (1,2,-1,-1,0))
    (hs : (1,0,0,0,0)=mul e (mul z z)) : False := by
  obtain ⟨t,rfl⟩ := gettag he
  exact linear_const (B:=0) (C:=1) (.inr (.inr ⟨rfl,rfl⟩)) t z (by simpa [vec] using hs)
end FctCube10.AuditSelmer4
end
section
-- Cube10AuditSlope
namespace FctCube10.Kum
set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 6000000 in
private theorem parity4 :
    ∀ a b f u v : ZMod 4, 2*a=2 → (2*b=2 ∨ f=2) →
    a^4*u^2 - a^3*f*v^2 = 0 →
    2*a^4*u*v+a^3*b*v^2=0 → 2*u=0 ∧ 2*v=0 := by
  decide +kernel
private theorem odd_clearing (a b f m u v : ℤ) (ha:a % 2=1) (hbf:b % 2=1 ∨ f % 4=2)
    (h0:a^4*u^2-a^3*f*v^2=m^2*(-b^3*f+2*a*b*f^2-2187*a^4))
    (h1:2*a^4*u*v+a^3*b*v^2=m^2*(b^4-3*a*b^2*f+a^2*f^2))
    (hm:m % 2=0) : (2:ℤ)∣u ∧ (2:ℤ)∣v := by
  have odd (n : ℤ) (h : n % 2=1) : 2*(n:ZMod 4)=2 := by
    have H : ((2*n-2:ℤ):ZMod 4)=0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 4).mpr (by omega)
    push_cast at H
    exact sub_eq_zero.mp H
  have even (n : ℤ) (h : 2*(n:ZMod 4)=0) : (2:ℤ)∣n := by
    have H : ((2*n:ℤ):ZMod 4)=0 := by push_cast; exact h
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at H
    omega
  have hh : 2*(b:ZMod 4)=2 ∨ (f:ZMod 4)=2 := by
    rcases hbf with h|h
    · exact .inl (odd _ h)
    have H : ((f-2:ℤ):ZMod 4)=0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 4).mpr (by omega)
    push_cast at H
    exact .inr (sub_eq_zero.mp H)
  have hsq : (m:ZMod 4)^2=0 := by
    obtain ⟨j,hj⟩ : (2:ℤ)∣m := by omega
    rw [hj,Int.cast_mul,Int.cast_ofNat,mul_pow,show (2:ZMod 4)^2=0 by decide,zero_mul]
  have h0' := congrArg (Int.cast : ℤ → ZMod 4) h0
  have h1' := congrArg (Int.cast : ℤ → ZMod 4) h1
  push_cast at h0' h1'
  rw [hsq,zero_mul] at h0' h1'
  obtain ⟨hu,hv⟩ := parity4 a b f u v (odd _ ha) hh h0' h1'
  exact ⟨even _ hu,even _ hv⟩
theorem slope_odd (S P c d:ℚ)
    (hc:c^2=(d^2-S^3+S*P)*P+S*P^2-2187)
    (hcd:2*c*d=P^2-2*S^2*P-(d^2-S^3+S*P)*S)
    (a b f:ℤ) (ha:a % 2=1) (hb:(b:ℚ)=a*S) (hf:(f:ℚ)=a*P)
    (hbf:b % 2=1 ∨ f % 4=2) : ∃ m n:ℤ, m % 2=1 ∧ (n:ℚ)=m*d := by
  classical
  let Clear (m:ℕ) : Prop := m≠0 ∧ ∃ u v:ℤ, (u:ℚ)=m*c ∧ (v:ℚ)=m*d
  have H : ∃ m:ℕ, Clear m := by
    refine ⟨c.den*d.den,mul_ne_zero c.den_ne_zero d.den_ne_zero,c.num*(d.den:ℤ),d.num*(c.den:ℤ),?_,?_⟩
    · push_cast; rw [← Rat.mul_den_eq_num]; ring
    · push_cast; rw [← Rat.mul_den_eq_num]; ring
  let m := Nat.find H
  obtain ⟨hm,u,v,hu,hv⟩ : Clear m := Nat.find_spec H
  refine ⟨m,v,?_,by push_cast; exact hv⟩
  by_contra h
  have h0 : a^4*u^2-a^3*f*v^2=(m:ℤ)^2*(-b^3*f+2*a*b*f^2-2187*a^4) := by
    suffices (a:ℚ)^4*u^2-(a:ℚ)^3*f*(v:ℚ)^2=(m:ℚ)^2*(-(b:ℚ)^3*f+2*a*b*(f:ℚ)^2-2187*(a:ℚ)^4) by
      exact_mod_cast this
    rw [hb,hf,hu,hv]
    linear_combination (m:ℚ)^2*(a:ℚ)^4*hc
  have h1 : 2*a^4*u*v+a^3*b*v^2=(m:ℤ)^2*(b^4-3*a*b^2*f+a^2*f^2) := by
    suffices 2*(a:ℚ)^4*u*v+(a:ℚ)^3*b*(v:ℚ)^2=(m:ℚ)^2*((b:ℚ)^4-3*a*(b:ℚ)^2*f+(a:ℚ)^2*(f:ℚ)^2) by
      exact_mod_cast this
    rw [hb,hf,hu,hv]
    linear_combination (m:ℚ)^2*(a:ℚ)^4*hcd
  obtain ⟨⟨u',eu⟩,⟨v',ev⟩⟩ := odd_clearing a b f m u v ha hbf h0 h1 (by omega)
  obtain ⟨j,hj⟩ : (2:ℕ)∣m := by omega
  apply (Nat.find_min H (show j < m by omega))
  refine ⟨by omega,u',v',?_,?_⟩
  · rw [eu,hj] at hu
    push_cast at hu
    linarith only [hu]
  · rw [ev,hj] at hv
    push_cast at hv
    linarith only [hv]
end FctCube10.Kum
end
section
-- Cube10AuditSharp
namespace FctCube10.Kum
def OddStart (x:Pt) : Prop :=
  ∃ z s p r : ℤ, z % 2=1 ∧ r % 2=1 ∧ s % 2=p % 2 ∧ Eqv x ((z:ℚ),(s:ℚ),(p:ℚ),(r:ℚ))
def Sharp (n:ℕ) (x:Pt) : Prop :=
  ∃ z s p r : ℤ, r % 2=1 ∧ s % 2=p % 2 ∧ (4:ℤ)^n∣s ∧ (4:ℤ)^n∣p ∧
    (∃ u:ℤ, u % 2=1 ∧ z=(4:ℤ)^n*u) ∧ Eqv x ((z:ℚ),(s:ℚ),(p:ℚ),(r:ℚ))
theorem OddStart.sharp {x:Pt} (h:OddStart x) : Sharp 0 x := by
  obtain ⟨z,s,p,r,hz,hr,hsp,he⟩ := h
  exact ⟨z,s,p,r,hr,hsp,by simp,by simp,⟨z,hz,by simp⟩,he⟩
theorem Sharp.ne_zero {n:ℕ} {x:Pt} (h:Sharp n x) : x.1≠0 := by
  obtain ⟨z,s,p,r,_,_,_,_,⟨u,hu,rfl⟩,q,hq,rfl⟩ := h
  have hn : u≠0 := by omega
  change q*((((4:ℤ)^n*u):ℤ):ℚ) ≠ 0
  exact mul_ne_zero hq (by exact_mod_cast mul_ne_zero (pow_ne_zero n (show (4:ℤ)≠0 by decide)) hn)
private theorem oddcast {a:ℤ} (ha:a % 2=1) : (a:ZMod 2)=1 := by
  have h : ((a-1:ℤ):ZMod 2)=0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mpr (by omega)
  push_cast at h; exact sub_eq_zero.mp h
private theorem first_sharp (k:ℤ) (hk:k % 2=1) (z s p r f:ℤ)
    (hr:r % 2=1) (hsp:s % 2=p % 2) (Z S P:ℤ) (hu:Z % 2=1)
    (hz:z=f*Z) (hs:s=f*S) (hp:p=f*P) :
    ∃ u : ℤ, u % 2=1 ∧ D0 k z s p r = f*4*u := by
  refine ⟨4*k*p^2*z*Z - 4*k*p*s^2*Z - 8*k*r*s*z*Z + k*s^3*S + 2*p^2*P*r - P*r^2*s + r^3*Z,
    ?_,by rw [D0,hz,hs,hp]; ring⟩
  have h : ((s-p:ℤ):ZMod 2)=0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mpr (by omega)
  rw [hs,hp] at h
  push_cast at h
  have h0 := sub_eq_zero.mp h
  have ht : (4*k*p^2*z*Z - 4*k*p*s^2*Z - 8*k*r*s*z*Z + k*s^3*S + 2*p^2*P*r -
      P*r^2*s + r^3*Z - 1 : ℤ) % 2=0 := by
    apply Int.emod_eq_zero_of_dvd
    change ((2:ℕ):ℤ) ∣ _
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [oddcast hk,oddcast hu,oddcast hr,show (2:ZMod 2)=0 by decide,show (4:ZMod 2)=0 by decide,
      show (8:ZMod 2)=0 by decide,hs,Int.cast_mul]
    simp only [zero_mul,sub_zero,zero_add,add_zero,one_mul,one_pow,mul_one]
    exact (show ∀ f s p:ZMod 2,f*s=f*p → (f*s)^3*s-p*(f*s)+1-1=0 by decide +kernel) _ _ _ h0
  omega
theorem Sharp.dub (k:ℤ) (hk:k % 2=1) {n:ℕ} {x y:Pt} (h:Sharp n x)
    (he:Eqv y (Kum.dub k x)) : Sharp (n+1) y := by
  obtain ⟨z,s,p,r,hr,hsp,⟨S,hS⟩,⟨P,hP⟩,⟨Z,hu,hZ⟩,e⟩ := h
  have h1 : (4:ℤ)^(n+1)∣D1 k z s p r := by
    refine ⟨4*k^2*z^3*Z+8*k*p^2*s*Z-4*k*p*r*z*Z+2*k*p*s^2*S+2*k*r*s^2*Z+p*P*r^2+r^3*S,?_⟩
    rw [D1,pow_succ (4:ℤ) n,hZ,hS,hP]; ring
  have h2 : (4:ℤ)^(n+1)∣D2 k z s p r := by
    refine ⟨-8*k^2*s*z^2*Z-4*k*p^3*Z+3*k*p^2*s*S-6*k*p*r*s*Z-3*k*r^2*z*Z-2*k*r*s^2*S+P*r^3,?_⟩
    rw [D2,pow_succ (4:ℤ) n,hZ,hS,hP]; ring
  have hh : (2:ℤ) ∣ (4:ℤ)^(n+1) := dvd_trans (by decide : (2:ℤ)∣4) (dvd_pow_self _ (by omega))
  have h1' := dvd_trans hh h1
  have h2' := dvd_trans hh h2
  refine ⟨D0 k z s p r,D1 k z s p r,D2 k z s p r,D3 k z s p r,integral_dub _ _ _ _ _ hr,
    by omega,h1,h2,?_,?_⟩
  · rw [pow_succ]
    exact first_sharp k hk z s p r _ hr hsp Z S P hu hZ hS hP
  · have h := he.trans (e.dub_eqv k)
    simp only [Kum.dub,D0,D1,D2,D3] at h ⊢
    push_cast
    exact h
theorem trivial_of_zero_first {G:Type*} [Group G] (κ:G → Pt)
    (hval:∀ j, IntegralPoint (κ j)) (hdbl:∀ j, Eqv (κ (j^2)) (dub (-2187) (κ j)))
    (step:∀ j, OddStart (κ j) ∨ ∃ y:G, j=y^2) (j:G) (hzero:(κ j).1=0) :
    Eqv (κ j) (0,0,0,1) := by
  have hk : ((-2187:ℤ):ℚ)= -2187 := by norm_num
  have hs (n:ℕ) (x:G) (hx:OddStart (κ x)) : Sharp n (κ (x^(2^n))) := by
    induction n with
    | zero => simpa using hx.sharp
    | succ n ih =>
      rw [pow_succ,pow_mul]
      exact ih.dub (-2187) (by decide) (by rw [hk]; exact hdbl _)
  have ht (n:ℕ) : ∃ x:G, j=x^(2^n) := by
    induction n with
    | zero => exact ⟨j,by simp⟩
    | succ n ih =>
      obtain ⟨x,hx⟩ := ih
      rcases step x with h|⟨y,rfl⟩
      · rw [hx] at hzero
        exact ((hs n x h).ne_zero hzero).elim
      · exact ⟨y,by rw [pow_succ',pow_mul,hx]⟩
  have hdepth (n:ℕ) (x:G) : Depth n (κ (x^(2^n))) := by
    induction n with
    | zero => simpa [IntegralPoint] using hval x
    | succ n ih =>
      rw [pow_succ,pow_mul]
      exact (ih.dub (-2187)).eqv (by rw [hk];exact hdbl _)
  apply infinite_depth
  intro n
  obtain ⟨x,hx⟩ := ht n
  rw [hx]
  exact hdepth n x
end FctCube10.Kum
end
section
-- Cube10AuditWitness
namespace FctCube10.Kum
open FctCube10.OddSelmer FctCube10.AuditSelmer4
open Polynomial QuadraticAlgebra
theorem negDlinear (C:ℚ) (z:V ℚ) (he:(C,0,-3,0,0)=mul (27,0,27,0,9) (mul z z)) :
    False := by
  have hh : vec 0 (-1) C = mul (base ℚ .d) (mul z z) := by simpa [vec,base] using he
  obtain ⟨q,_,a,b,c,w,ha,_,_,hp,h4⟩ := normalize_witness (.inr (.inr (.inl rfl))) hh
  have az : a=0 := by simpa using ha
  subst a
  rw [Int.cast_zero] at h4 hp
  have eh : coord 0 (- (-(b:ZMod 4))) c=mul D (mul w w) := by rw [neg_neg]; exact h4
  have hs := plus_d_cases (.inl rfl) (by simpa using hp) w eh
  exact absurd hs.1 (by decide)
theorem negDconst (z:V ℚ) (he:(1,0,0,0,0)=mul (27,0,27,0,9) (mul z z)) :
    False := by
  have hh : vec 0 0 1 = mul (base ℚ .d) (mul z z) := by simpa [vec,base] using he
  obtain ⟨q,_,a,b,c,w,ha,_,_,hp,h4⟩ := normalize_witness (.inr (.inr (.inr rfl))) hh
  have az : a=0 := by simpa using ha
  subst a
  rw [Int.cast_zero] at h4 hp
  have eh : coord 0 (- (-(b:ZMod 4))) c=mul D (mul w w) := by rw [neg_neg]; exact h4
  have hs := plus_d_cases (.inl rfl) (by simpa using hp) w eh
  exact absurd hs.1 (by decide)
theorem d_start {S P:ℚ} (z:V ℚ) (he:(P,0,-3*S,0,9)=mul (27,0,27,0,9) (mul z z)) :
    ∃ a b f:ℤ, a % 2=1 ∧ (b:ℚ)=a*S ∧ (f:ℚ)=a*P ∧ (b % 2=1 ∨ f % 4=2) := by
  have hh : vec 1 (-S) P = mul (base ℚ .d) (mul z z) := by simpa [vec,base] using he
  obtain ⟨q,_,a,b,c,w,ha,hb,hc,hp,h4⟩ := normalize_witness (.inl rfl) hh
  rw [mul_one] at ha
  have e : a=(q:ℤ)^2 := by exact_mod_cast ha
  have ha4 : (a:ZMod 4)=0 ∨ (a:ZMod 4)=1 := by
    rw [e]; push_cast
    exact (show ∀ x:ZMod 4,x^2=0 ∨ x^2=1 by decide +kernel) _
  have eh : coord a (- (-(b:ZMod 4))) c=mul D (mul w w) := by rw [neg_neg]; exact h4
  have hs := plus_d_cases ha4 (by simpa using hp) w eh
  have h1 : (a:ZMod 4)=1 := hs.1
  have ha0 := ZMod.val_intCast (n:=4) a
  rw [h1,show (1:ZMod 4).val=1 by decide] at ha0
  refine ⟨a,-b,c,by omega,by rw [Int.cast_neg,hb,ha];ring,by rw [hc,ha],?_⟩
  rcases hs.2 with ⟨h2,_⟩|⟨_,h3⟩
  · have h := ZMod.val_intCast (n:=4) c
    rw [h2,show (2:ZMod 4).val=2 by decide] at h
    right;omega
  · have h := ZMod.val_intCast (n:=4) (-b)
    rw [Int.cast_neg,h3,show (3:ZMod 4).val=3 by decide] at h
    left;omega
theorem neg_relations (S P c d:ℚ)
    (h:X^2-Polynomial.C S*X+Polynomial.C P ∣
      (Polynomial.C c+Polynomial.C d*X)^2-(X^5-2187)) :
    c^2=(d^2-S^3+S*P)*P+S*P^2-2187 ∧
    2*c*d=P^2-2*S^2*P-(d^2-S^3+S*P)*S := by
  let t : QuadraticAlgebra ℚ (-P) S := ω
  have ht : t^2-algebraMap ℚ _ S*t+algebraMap ℚ _ P=0 := by
    rw [sq,show t*t=⟨-P,S⟩ from omega_mul_omega_eq_mk]
    ext <;> simp [t]
  obtain ⟨q,hq⟩ := h
  have he := congrArg (aeval t) hq
  simp only [map_add,map_sub,map_pow,map_mul,aeval_X,aeval_C,ht,zero_mul,map_ofNat] at he
  have h1 := congrArg QuadraticAlgebra.re he
  have h2 := congrArg QuadraticAlgebra.im he
  simp [t,pow_succ] at h1 h2
  exact ⟨by linear_combination h1, by linear_combination h2⟩
theorem odd_start_of_slope (S P c d:ℚ)
    (hc:c^2=(d^2-S^3+S*P)*P+S*P^2-2187)
    (hcd:2*c*d=P^2-2*S^2*P-(d^2-S^3+S*P)*S)
    (a b f:ℤ) (ha:a % 2=1) (hb:(b:ℚ)=a*S) (hf:(f:ℚ)=a*P)
    (m n:ℤ) (hm:m % 2=1) (hn:(n:ℚ)=m*d) :
    OddStart (1,S,P,d^2-S^3+S*P) := by
  let R := d^2-S^3+S*P
  have hd : d^2=R+S^3-S*P := by unfold R; ring
  have h0 : c^2=R*P+S*P^2+((-2187:ℤ):ℚ) := by unfold R; push_cast; simpa [sub_eq_add_neg] using hc
  have hpt := valid_eqs (-2187) (Or.inr rfl) S P R c d h0 hd hcd
  obtain ⟨z,s,p,r,hr,_,_,_,he⟩ := hpt
  obtain ⟨q,_,hq⟩ := he.symm
  simp only [Prod.smul_mk,smul_eq_mul,Prod.mk.injEq,mul_one] at hq
  obtain ⟨hZ,hS,hP,hR⟩ := hq
  subst q
  have hodd : z % 2=1 := by
    have h : a^3*m^2*r=z*(a^3*n^2-m^2*b^3+m^2*b*f*a) := by
      suffices (a:ℚ)^3*m^2*r=z*((a:ℚ)^3*n^2-m^2*b^3+m^2*b*f*a) by exact_mod_cast this
      rw [hR,hb,hf,hn]; dsimp [R]; ring
    have odd (u:ℤ) (hu:u % 2=1) : Odd u := ⟨u/2,by omega⟩
    have hh := ((odd a ha).pow (n:=3) |>.mul ((odd m hm).pow (n:=2))).mul (odd r hr)
    rw [h] at hh
    obtain ⟨j,hj⟩ := hh
    by_contra ht
    have h2 : (2:ℤ)∣ z*(a^3*n^2-m^2*b^3+m^2*b*f*a) := dvd_mul_of_dvd_left (by omega) _
    omega
  have hsp : s % 2=p % 2 := by
    have hsurf : surface (-2187) z s p r =0 := by
      suffices surface (-2187:ℚ) z s p r=0 by
        unfold surface at this ⊢
        exact_mod_cast this
      rw [hS,hP,hR,surface]
      change 2*c*d=P^2-2*S^2*P-R*S at hcd
      change c^2=R*P+S*P^2-2187 at hc
      linear_combination (z:ℚ)^4 *
        (4*d^2*hc+4*(R*P+S*P^2-2187)*hd-(2*c*d+(P^2-2*S^2*P-R*S))*hcd)
    have h := congrArg (Int.cast : ℤ → ZMod 2) hsurf
    obtain ⟨i,hi⟩ := (show ∃i:ℤ,r=2*i+1 from ⟨r/2,by omega⟩)
    rw [surface,hi] at h
    push_cast at h
    rw [show (2:ZMod 2)=0 by decide,show (4:ZMod 2)=0 by decide] at h
    have hsq : (p:ZMod 2)^2=p := (show ∀ x:ZMod 2,x^2=x by decide +kernel) _
    have heq : (s:ZMod 2)=(p:ZMod 2) := by simpa [hsq,sub_eq_zero] using h
    have hval := congrArg ZMod.val heq
    have hs := ZMod.val_intCast (n:=2) s
    have hp := ZMod.val_intCast (n:=2) p
    omega
  exact ⟨z,s,p,r,hodd,hr,hsp,he⟩
end FctCube10.Kum
end
section
-- Cube10AuditOddStart
namespace FctCube10.Kum
open FctCube10.OddSelmer Polynomial
theorem oddStart (S P c d:ℚ)
    (h:X^2-C S*X+C P ∣ (C c+C d*X)^2-(X^5-2187))
    (z:V ℚ) (he:(P,0,-3*S,0,9)=mul (27,0,27,0,9) (mul z z)) :
    OddStart (1,S,P,d^2-S^3+S*P) := by
  obtain ⟨hc,hcd⟩ := neg_relations S P c d h
  obtain ⟨a,b,f,ha,hb,hf,hbf⟩ := d_start z he
  obtain ⟨m,n,hm,hn⟩ := slope_odd S P c d hc hcd a b f ha hb hf hbf
  exact odd_start_of_slope S P c d hc hcd a b f ha hb hf m n hm hn
end FctCube10.Kum
end
