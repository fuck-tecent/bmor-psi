import Conjectures.Goldbach.FctCube10.Cubic
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.FieldTheory.KummerPolynomial
import Mathlib.Data.Rat.Lemmas
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.Polynomial.Eisenstein.Basic
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed
import Mathlib.RingTheory.Adjoin.PowerBasis
import Mathlib.Tactic
import Mathlib.RingTheory.Discriminant
import Mathlib.NumberTheory.NumberField.Discriminant.Defs
import Mathlib.RingTheory.Ideal.Norm.AbsNorm
import Mathlib.RingTheory.Polynomial.Eisenstein.IsIntegral
import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.NumberTheory.NumberField.ClassNumber
import Mathlib.Analysis.Real.Pi.Bounds

section
-- C10ZeroSeed
open NumberField
namespace FctCube10.PureCubic.Five.ZeroSeed
noncomputable section
set_option maxHeartbeats 1100000 in
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩
set_option maxHeartbeats 1100000 in
def seed (u v p q r : ℤ) : Prop := fifth (p,q,r) = (0,8*u,-8*v)
set_option maxHeartbeats 1100000 in
theorem ev_inj : Function.Injective ev := by
  rintro ⟨p,q,r⟩ ⟨u,v,w⟩ h
  have h' := coordinates_unique A_relation (p:=p-u) (q:=q-v) (r:=r-w) (by
    simp only [ev] at h; push_cast; linear_combination h)
  exact Prod.ext (sub_eq_zero.mp h'.1) (Prod.ext (sub_eq_zero.mp h'.2.1) (sub_eq_zero.mp h'.2.2))
set_option maxHeartbeats 1100000 in
theorem ev_fifth (x : Tr ℤ) : ev (fifth x) = (ev x)^5 := by
  unfold fifth
  rw [ev_mul,ev_mul,ev_mul]
  ring
set_option maxHeartbeats 1100000 in
theorem of_extract {u v : ℤ} {α : K} (he : (u:K)-v*a=eps 0*α^5) :
    ∃ p q r : ℤ, seed u v p q r := by
  obtain ⟨k,t,hk,h⟩ := integral_lift (by decide) he
  have h5 : k=5 := by omega
  subst k
  let β := A^2*((1-A)*t)
  have hβ : β^5=8*u*A-8*v*A^2 := by
    have h10 : A^10=8*A := by
      rw [show (10:ℕ)=3*3+1 by decide,pow_succ,pow_mul,sub_eq_zero.mp A_relation]
      norm_num
    unfold β
    rw [mul_pow,←pow_mul,show (2:ℕ)*5=10 by decide,h10,mul_pow,←h]
    ring
  obtain ⟨p,q,r,hb⟩ := integralCoordinates β
  refine ⟨p,q,r,ev_inj ?_⟩
  rw [ev_fifth]
  simp only [ev,←hb, hβ]
  push_cast
  ring
set_option maxHeartbeats 1100000 in
def trace5 (p q r : ℤ) : ℤ :=
  p^5+40*p^3*q*r+20*p^2*q^3+40*p^2*r^3+120*p*q^2*r^2+20*q^4*r+40*q*r^4
set_option maxHeartbeats 1100000 in
theorem trace_zero {u v p q r : ℤ} (hs : seed u v p q r) : trace5 p q r=0 := by
  have h := congrArg Prod.fst hs
  dsimp [fifth,mul] at h
  unfold trace5
  linear_combination h
set_option maxHeartbeats 1100000 in
private theorem no_cube {l : ℕ} [Fact (Nat.Prime l)] {k : ℤ} (hk : k≠0)
    (hv : padicValRat l (k:ℚ)=1) {p q : ℤ} (hq : q≠0) (he : p^3 + k*q^3 = 0) : False := by
  have heq : (-(p:ℚ))^3=(k:ℚ)*q^3 := by
    have H : (p:ℚ)^3+(k:ℚ)*q^3=0 := by exact_mod_cast he
    linear_combination -H
  have h := congrArg (padicValRat l) heq
  rw [padicValRat.pow,padicValRat.mul (by exact_mod_cast hk) (pow_ne_zero _ (by exact_mod_cast hq)),
    padicValRat.pow,hv] at h
  norm_num at h
  omega
set_option maxHeartbeats 1100000 in
private theorem val_5 {k : ℕ} (hk : 5 ∣ k) (hk' : ¬25 ∣ k) :
    padicValRat 5 (k:ℚ) = 1 := by
  have hm : multiplicity 5 k=1 := multiplicity_eq_of_dvd_of_not_dvd hk hk'
  simpa using (padicValRat.of_nat (p:=5) (n:=k)).trans (congrArg Nat.cast hm)
set_option maxHeartbeats 1100000 in
theorem trace_nonzero {u v p q r : ℤ} (hu : u≠0) (hv : v≠0) (hs : seed u v p q r) :
    p≠0 := by
  intro hp
  subst p
  have h : 20*q*r*(q^3+2*r^3)=0 := by
    have H := trace_zero hs
    unfold trace5 at H
    linear_combination H
  have hq : q≠0 := by
    intro hq;subst q
    have hh := congrArg (fun x : Tr ℤ => x.2.2) hs
    simp [fifth,mul] at hh
    exact hv (by omega)
  have hr : r≠0 := by
    intro hr;subst r
    have hh := congrArg (fun x : Tr ℤ => x.2.1) hs
    simp [fifth,mul] at hh
    exact hu (by omega)
  exact no_cube (l:=2) (k:=2) (by decide) (padicValRat.self (by decide)) hr
    ((mul_eq_zero.mp h).resolve_left (mul_ne_zero (mul_ne_zero (by decide) hq) hr))
set_option maxHeartbeats 1100000 in
theorem qr_ne {p q r : ℤ} (hp : p≠0) (h : trace5 p q r=0) : q≠0 ∧ r≠0 := by
  unfold trace5 at h
  constructor
  · intro hq;subst q
    have H : p^2*(p^3+40*r^3)=0 := by linear_combination h
    have he := (mul_eq_zero.mp H).resolve_left (pow_ne_zero _ hp)
    have hr : r≠0 := by intro hr;subst r;simp [hp] at he
    exact no_cube (l:=5) (k:=40) (by decide) (val_5 (k:=40) (by decide) (by decide)) hr he
  · intro hr;subst r
    have H : p^2*(p^3+20*q^3)=0 := by linear_combination h
    have he := (mul_eq_zero.mp H).resolve_left (pow_ne_zero _ hp)
    have hq : q≠0 := by intro hq;subst q;simp [hp] at he
    exact no_cube (l:=5) (k:=20) (by decide) (val_5 (k:=20) (by decide) (by decide)) hq he
end
end FctCube10.PureCubic.Five.ZeroSeed
end
section
-- C10ZeroQuotient
namespace FctCube10.PureCubic.Five.ZeroSeed
noncomputable section
set_option maxHeartbeats 1400000 in
def newton (d e g : ℚ) : ℚ := d^5-5*d^3*e+5*d*e^2+5*d^2*g-5*e*g
set_option maxHeartbeats 1400000 in
def disc (d e g : ℚ) : ℚ := d^2*e^2-4*e^3-4*d^3*g-27*g^2+18*d*e*g
set_option maxHeartbeats 1400000 in
def rhs (x : ℚ) := 3*(100*x^5-200*x^3+180*x^2-60*x+7)
set_option maxHeartbeats 1400000 in
def ratio (p q r : ℤ) : ℚ := 3*((p:ℚ)^2-2*q*r)/(3*p:ℚ)^2
set_option maxHeartbeats 1400000 in
theorem trace_newton (p q r : ℤ) :
    newton (3*p) (3*((p:ℚ)^2-2*q*r)) (N (p:ℚ) q r) = 3*(trace5 p q r:ℚ) := by
  unfold newton N trace5
  push_cast
  ring
set_option maxHeartbeats 1400000 in
theorem cubic_disc (p q r : ℚ) :
    disc (3*p) (3*(p^2-2*q*r)) (N p q r) = -3*(6*(q^3-2*r^3))^2 := by
  unfold disc N
  ring
set_option maxHeartbeats 1400000 in
theorem project_newton {d e g : ℚ} (hd : d≠0) (hn : newton d e g=0) :
    newton 1 (e/d^2) (g/d^3)=0 := by
  unfold newton at hn ⊢
  field_simp [hd]
  linear_combination hn
set_option maxHeartbeats 1400000 in
theorem project_disc {d e g h : ℚ} (hd : d≠0) (hs : disc d e g= -3*h^2) :
    disc 1 (e/d^2) (g/d^3)= -3*(h/d^3)^2 := by
  unfold disc at hs ⊢
  field_simp [hd]
  linear_combination hs
set_option maxHeartbeats 1400000 in
theorem eliminate {x t h : ℚ} (hn : newton 1 x t=0) (hs : disc 1 x t= -3*h^2) :
    x ≠ 1 ∧ (15*(1-x)*h)^2=rhs x := by
  unfold newton at hn
  unfold disc at hs
  constructor
  · intro he; rw [he] at hn;exact one_ne_zero (show (1:ℚ)=0 by linear_combination hn)
  · unfold rhs
    linear_combination 75*(1-x)^2*hs-3*(45*x^2-25*x+t*(135*x-135)+7)*hn
set_option maxHeartbeats 1400000 in
theorem ratio_ne {p q r : ℤ} (hp : p ≠ 0) (hq : q ≠ 0) (hr : r ≠ 0) :
    ratio p q r ≠ 1/3 := by
  have hp' : (p:ℚ) ≠ 0 := by exact_mod_cast hp
  have hq' : (q:ℚ) ≠ 0 := by exact_mod_cast hq
  have hr' : (r:ℚ) ≠ 0 := by exact_mod_cast hr
  intro h
  unfold ratio at h
  field_simp [hp'] at h
  apply mul_ne_zero hq' hr'
  linear_combination -h/2
set_option maxHeartbeats 1400000 in
theorem curve_of_seed {u v p q r : ℤ} (hu : u≠0) (hv : v≠0) (hs : seed u v p q r) :
    p≠0 ∧ q≠0 ∧ r≠0 ∧ ratio p q r ≠ 1 ∧ ratio p q r ≠ 1/3 ∧
      ∃ y : ℚ, y^2=rhs (ratio p q r) := by
  have hp := trace_nonzero hu hv hs
  have ht := trace_zero hs
  obtain ⟨hq,hr⟩ := qr_ne hp ht
  have hd : (3*p:ℚ) ≠ 0 := mul_ne_zero (by norm_num) (by exact_mod_cast hp)
  have hn := trace_newton p q r
  rw [ht,Int.cast_zero,mul_zero] at hn
  obtain ⟨hx,hy⟩ := eliminate (project_newton hd hn) (project_disc hd (cubic_disc p q r))
  exact ⟨hp,hq,hr,hx,ratio_ne hp hq hr,_,hy⟩
set_option maxHeartbeats 1400000 in
theorem quotient_of_alpha {u v : ℤ} (hu : u≠0) (hv : v≠0) {α : K}
    (he : (u:K)-v*a=eps 0*α^5) :
    ∃ x y : ℚ, x≠1 ∧ x≠1/3 ∧ y^2=rhs x := by
  obtain ⟨p,q,r,hs⟩ := of_extract he
  obtain ⟨_,_,_,hx,hx',y,hy⟩ := curve_of_seed hu hv hs
  exact ⟨_,y,hx,hx',hy⟩
set_option maxHeartbeats 1400000 in
def Cut : Prop := ∀ x y : ℚ, y^2=rhs x → x=1 ∨ x=1/3
set_option maxHeartbeats 1400000 in
theorem nonzero_extract (hc : Cut) {u v z : ℤ} (hu : u≠0) (hv : v≠0)
    (hcop : IsCoprime u v) (hodd : u % 2=1) (hz : ¬(3:ℤ)∣z) (he : u^3-2*v^3=z^5) :
    ∃ (s : ℤ) (α : K), -2≤s ∧ s≤2 ∧ s≠0 ∧ α≠0 ∧ (u:K)-v*a=eps s*α^5 := by
  obtain ⟨s,α,hl,hr,ha,hh⟩ := extract hcop hodd hz he
  refine ⟨s,α,hl,hr,?_,ha,hh⟩
  intro hs;subst s
  obtain ⟨x,y,hx,hx',h⟩ := quotient_of_alpha hu hv hh
  exact (hc x y h).elim hx hx'
end
end FctCube10.PureCubic.Five.ZeroSeed
end
section
-- C10ZeroModel
open Polynomial NumberField Module Algebra
namespace FctCube10.PureCubic.Five.ZeroSeed.Model
noncomputable section
set_option maxHeartbeats 2400000 in
set_option maxRecDepth 7000 in
def g (R : Type) [CommRing R] : R[X] :=
  X^5-180000*X^3+48600000*X^2-4860000000*X+170100000000
set_option maxHeartbeats 2400000 in
set_option maxRecDepth 7000 in
def parab (R : Type) [CommRing R] : R[X] := 30*X^2-8000*X+510000
set_option maxHeartbeats 2400000 in
set_option maxRecDepth 7000 in
theorem shape {R : Type} [CommRing R] :
    g R - parab R^2=(X-300)^2*(X-100)^3 := by unfold g parab; ring
set_option maxHeartbeats 2400000 in
set_option maxRecDepth 7000 in
theorem to_model {x y : ℚ} (h : y^2=rhs x) :
    (90000*y)^2=(g ℚ).eval (300*x) := by
  simp only [g,eval_add,eval_sub,eval_pow,eval_mul,eval_ofNat,eval_X]
  unfold rhs at h
  linear_combination 8100000000*h
set_option maxHeartbeats 2400000 in
set_option maxRecDepth 7000 in
theorem from_model {X Y : ℚ} (h : Y^2=(g ℚ).eval X) :
    (Y/90000)^2=rhs (X/300) := by
  simp only [g,eval_add,eval_sub,eval_pow,eval_mul,eval_ofNat,eval_X] at h
  unfold rhs
  linear_combination h/8100000000
set_option maxHeartbeats 2400000 in
set_option maxRecDepth 7000 in
def E : ℚ[X] := X^5-C 2
set_option maxHeartbeats 2400000 in
set_option maxRecDepth 7000 in
theorem irr_E : Irreducible E := by
  apply irreducible_X_pow_sub_C_of_prime (by decide : Nat.Prime 5)
  intro x h
  have hh := congrArg (padicValRat 2) h
  have h2 : padicValRat 2 (2:ℚ)=1 := padicValRat.self (by decide : 1<2)
  rw [padicValRat.pow,h2] at hh
  norm_num at hh
  omega
set_option maxHeartbeats 2400000 in
set_option maxRecDepth 7000 in
instance : Fact (Irreducible E) := ⟨irr_E⟩
set_option maxHeartbeats 2400000 in
set_option maxRecDepth 7000 in
abbrev L := AdjoinRoot E
set_option maxHeartbeats 2400000 in
set_option maxRecDepth 7000 in
def w : L := AdjoinRoot.root E
set_option maxHeartbeats 2400000 in
set_option maxRecDepth 7000 in
theorem w5 : w^5 = 2 := by
  have hh : w^5 = algebraMap ℚ L (2:ℚ) := root_X_pow_sub_C_pow 5 (2:ℚ)
  rw [hh,map_ofNat]
set_option maxHeartbeats 2400000 in
set_option maxRecDepth 7000 in
theorem degree_L : finrank ℚ L = 5 := by
  rw [(AdjoinRoot.powerBasis irr_E.ne_zero).finrank]
  change E.natDegree = 5
  rw [E,natDegree_X_pow_sub_C]
set_option maxHeartbeats 2400000 in
set_option maxRecDepth 7000 in
def γ : L := -30*w*(2*w^3 + 3*w^2 +4*w +4)
set_option maxHeartbeats 2400000 in
set_option maxRecDepth 7000 in
theorem root_rational : γ * (2-w)^2=300*(1-2*w) := by
  unfold γ
  linear_combination (150-60*w)*w5
set_option maxHeartbeats 2400000 in
set_option maxRecDepth 7000 in
theorem root_g : aeval γ (g ℚ) = 0 := by
  simp only [g,map_sub,map_add,map_mul,map_pow,map_ofNat,aeval_X]
  unfold γ
  linear_combination -24300000*(32*w^15+240*w^14+1040*w^13+3320*w^12+8330*w^11+
    17267*w^10+30420*w^9+46420*w^8+61360*w^7+70740*w^6+70838*w^5+61200*w^4+
    44200*w^3+26400*w^2+12000*w+3500)*w5
set_option maxHeartbeats 2400000 in
set_option maxRecDepth 7000 in
theorem recover_w :
    γ^4+100*γ^3-170250*γ^2+31500000*γ-1674000000=6750000*w := by
  unfold γ
  linear_combination 135000*(96*w^11+576*w^10+2064*w^9+5520*w^8+11270*w^7+
    18768*w^6+26088*w^5+30852*w^4+29300*w^3+23080*w^2+14025*w+6200)*w5
set_option maxHeartbeats 2400000 in
set_option maxRecDepth 7000 in
theorem generate : adjoin ℚ ({γ}:Set L)=⊤ := by
  apply PowerBasis.adjoin_eq_top_of_gen_mem_adjoin (B:=AdjoinRoot.powerBasis irr_E.ne_zero)
  change w ∈ _
  have h : γ ∈ adjoin ℚ ({γ}:Set L) := subset_adjoin (Set.mem_singleton _)
  have hs : 6750000*w ∈ adjoin ℚ ({γ}:Set L) := by
    rw [←recover_w]
    exact sub_mem (add_mem (sub_mem (add_mem (pow_mem h _) (mul_mem (ofNat_mem _ _) (pow_mem h _)))
      (mul_mem (ofNat_mem _ _) (pow_mem h _))) (mul_mem (ofNat_mem _ _) h)) (ofNat_mem _ _)
  have hh := mul_mem ((adjoin ℚ ({γ}:Set L)).algebraMap_mem ((6750000:ℚ)⁻¹)) hs
  rw [map_inv₀,map_ofNat,inv_mul_cancel_left₀ (by norm_num)] at hh
  exact hh
set_option maxHeartbeats 2400000 in
set_option maxRecDepth 7000 in
def pb : PowerBasis ℚ L := PowerBasis.ofAdjoinEqTop (IsIntegral.of_finite ℚ γ) generate
set_option maxHeartbeats 2400000 in
set_option maxRecDepth 7000 in
theorem pb_gen : pb.gen=γ := rfl
set_option maxHeartbeats 2400000 in
set_option maxRecDepth 7000 in
theorem monic_g : (g ℚ).Monic := by unfold g; monicity!
set_option maxHeartbeats 2400000 in
set_option maxRecDepth 7000 in
theorem degree_g : (g ℚ).natDegree=5 := by unfold g; compute_degree!
set_option maxHeartbeats 2400000 in
set_option maxRecDepth 7000 in
theorem minpoly_g : minpoly ℚ γ=g ℚ := by
  refine (minpoly.unique_of_degree_le_degree_minpoly _ _ monic_g root_g ?_).symm
  rw [← pb_gen,pb.degree_minpoly,← pb.finrank,degree_L,
    degree_eq_natDegree monic_g.ne_zero,degree_g]
set_option maxHeartbeats 2400000 in
set_option maxRecDepth 7000 in
theorem irr_g : Irreducible (g ℚ) := by
  rw [← minpoly_g]
  exact minpoly.irreducible (IsIntegral.of_finite ℚ γ)
set_option maxHeartbeats 2400000 in
set_option maxRecDepth 7000 in
def equiv_g : AdjoinRoot (g ℚ) ≃ₐ[ℚ] L :=
  AdjoinRoot.equiv' _ pb (by rw [pb_gen,minpoly_g,AdjoinRoot.aeval_eq,AdjoinRoot.mk_self])
    root_g
set_option maxHeartbeats 2400000 in
set_option maxRecDepth 7000 in
theorem equiv_g_root : equiv_g (AdjoinRoot.root (g ℚ))=γ := by
  change (AdjoinRoot.liftAlgHom (g ℚ) (Algebra.ofId ℚ L) γ root_g) (AdjoinRoot.root (g ℚ)) = γ
  exact AdjoinRoot.liftAlgHom_root _ _ _ _
end
end FctCube10.PureCubic.Five.ZeroSeed.Model
end
section
-- C10ZeroLocal
open Polynomial NumberField Module Algebra
namespace FctCube10.PureCubic.Five.ZeroSeed.Model.Local
set_option maxHeartbeats 5200000 in
set_option maxRecDepth 8500 in
set_option synthInstance.maxSize 2048 in
abbrev V (R : Type*) := R × R × R × R × R
set_option maxHeartbeats 5200000 in
set_option maxRecDepth 8500 in
set_option synthInstance.maxSize 2048 in
def mul {R : Type*} [CommRing R] (x y : V R) : V R :=
  let (a,b,c,d,e) := x
  let (f,g,h,i,j) := y
  (a*f+2*(b*j+c*i+d*h+e*g), a*g+b*f+2*(c*j+d*i+e*h),
   a*h+b*g+c*f+2*(d*j+e*i), a*i+b*h+c*g+d*f+2*e*j,
   a*j+b*i+c*h+d*g+e*f)
set_option maxHeartbeats 5200000 in
set_option maxRecDepth 8500 in
set_option synthInstance.maxSize 2048 in
def ev {R : Type*} [CommRing R] (t : R) (x : V R) : R :=
  let (a,b,c,d,e) := x
  a + b*t + c*t^2 + d*t^3 + e*t^4
set_option maxHeartbeats 5200000 in
set_option maxRecDepth 8500 in
set_option synthInstance.maxSize 2048 in
theorem mul_spec {R : Type*} [CommRing R] (t : R) (ht : t^5=2) (x y : V R) :
    ev t x * ev t y = ev t (mul x y) := by
  rcases x with ⟨a,b,c,d,e⟩
  rcases y with ⟨f,g,h,i,j⟩
  dsimp [ev,mul]
  linear_combination (b*j+c*i+d*h+e*g+(c*j+d*i+e*h)*t+(d*j+e*i)*t^2+e*j*t^3)*ht
set_option maxHeartbeats 5200000 in
set_option maxRecDepth 8500 in
set_option synthInstance.maxSize 2048 in
def U : V (ZMod 4) := (-1,1,0,0,0)
set_option maxHeartbeats 5200000 in
set_option maxRecDepth 8500 in
set_option synthInstance.maxSize 2048 in
def V₁ : V (ZMod 4) := (-1,0,1,1,0)
set_option maxHeartbeats 5200000 in
set_option maxRecDepth 8500 in
set_option synthInstance.maxSize 2048 in
def P : V (ZMod 4) := (9,-6,3,0,0)
set_option maxHeartbeats 5200000 in
set_option maxRecDepth 8500 in
set_option synthInstance.maxSize 2048 in
def Q : V (ZMod 4) := (1,120,120,90,60)
set_option maxHeartbeats 5200000 in
set_option maxRecDepth 8500 in
set_option synthInstance.maxSize 2048 in
def cls (x : V (ZMod 4)) (b : Bool) := if b then x else (1,0,0,0,0)
set_option maxHeartbeats 5200000 in
set_option maxRecDepth 8500 in
set_option synthInstance.maxSize 2048 in
def prod (i j k l : Bool) := mul (mul (cls U i) (cls V₁ j)) (mul (cls P k) (cls Q l))
set_option maxHeartbeats 5200000 in
set_option maxRecDepth 8500 in
set_option synthInstance.maxSize 2048 in
theorem independent :
    ∀ a b c d e : ZMod 4, ∀ i j k l : Bool,
      mul (a,b,c,d,e) (a,b,c,d,e) = prod i j k l →
       i = false ∧ j = false ∧ k = false ∧ l = false := by decide +kernel
set_option maxHeartbeats 5200000 in
set_option maxRecDepth 8500 in
set_option synthInstance.maxSize 2048 in
theorem units {R : Type*} [CommRing R] {t : R} (h : t^5=2) :
    (t-1)*(t^4+t^3+t^2+t+1)=1 ∧ (t^3+t^2-1)*(t^4-t^3+t^2-1)=1 := by
  constructor
  · linear_combination h
  · linear_combination t^2*h
set_option maxHeartbeats 5200000 in
set_option maxRecDepth 8500 in
set_option synthInstance.maxSize 2048 in
theorem pointP : (810000:ℚ)^2=(g ℚ).eval 300 := by
  norm_num [g]
set_option maxHeartbeats 5200000 in
set_option maxRecDepth 8500 in
set_option synthInstance.maxSize 2048 in
theorem pointR : (10000:ℚ)^2=(g ℚ).eval 100 := by
  norm_num [g]
set_option maxHeartbeats 5200000 in
set_option maxRecDepth 8500 in
set_option synthInstance.maxSize 2048 in
theorem pointQ_mod8 : (g ℤ).eval 1 % 8 = 1 := by
  norm_num [g]
set_option maxHeartbeats 5200000 in
set_option maxRecDepth 8500 in
set_option synthInstance.maxSize 2048 in
theorem pointP_square : (300-γ)*((2-w)/10)^2=ev w (9,-6,3,0,0) := by
  dsimp [ev]
  linear_combination -root_rational/100
set_option maxHeartbeats 5200000 in
set_option maxRecDepth 8500 in
set_option synthInstance.maxSize 2048 in
theorem pointQ_eval : 1-γ=ev w (1,120,120,90,60) := by
  dsimp [ev,γ]
  ring
end FctCube10.PureCubic.Five.ZeroSeed.Model.Local
end
section
-- C10ZeroSieve
namespace FctCube10.PureCubic.Five.ZeroSeed.Model.Sieve
open Local
set_option maxHeartbeats 7800000 in
set_option maxRecDepth 10000 in
set_option synthInstance.maxSize 2048 in
inductive Tag | u | uv | pv
deriving DecidableEq
set_option maxHeartbeats 7800000 in
set_option maxRecDepth 10000 in
set_option synthInstance.maxSize 2048 in
def base (R : Type*) [CommRing R] : Tag → V R
  | .u => (-1,1,0,0,0)
  | .uv => (1,-1,-1,0,1)
  | .pv => (-3,6,6,3,-3)
set_option maxHeartbeats 7800000 in
set_option maxRecDepth 10000 in
set_option synthInstance.maxSize 2048 in
def form {R : Type*} [CommRing R] (i : Tag) (z : V R) := Local.mul (base R i) (Local.mul z z)
set_option maxHeartbeats 7800000 in
set_option maxRecDepth 10000 in
set_option synthInstance.maxSize 2048 in
def A₁ {R : Type*} [CommRing R] (z : V R) := z.2.1-z.2.2.1
set_option maxHeartbeats 7800000 in
set_option maxRecDepth 10000 in
set_option synthInstance.maxSize 2048 in
def T₁ {R : Type*} [CommRing R] (z : V R) := z.2.2.2.1-z.2.2.2.2
set_option maxHeartbeats 7800000 in
set_option maxRecDepth 10000 in
set_option synthInstance.maxSize 2048 in
def E₁ {R : Type*} [CommRing R] (z : V R) := z.2.2.1-4*A₁ z-4*T₁ z
set_option maxHeartbeats 7800000 in
set_option maxRecDepth 10000 in
set_option synthInstance.maxSize 2048 in
def E₂ {R : Type*} [CommRing R] (z : V R) := z.2.2.2.1-4*A₁ z-3*T₁ z
set_option maxHeartbeats 7800000 in
set_option maxRecDepth 10000 in
set_option synthInstance.maxSize 2048 in
abbrev R₈ := ZMod 8
set_option maxHeartbeats 7800000 in
set_option maxRecDepth 10000 in
set_option synthInstance.maxSize 2048 in
def ok (z:V R₈) : Prop := E₁ z = 0 ∧ E₂ z = 0 ∧ (A₁ z = 0 ∨ A₁ z = 2 ∨ A₁ z = 6)
set_option maxHeartbeats 7800000 in
set_option maxRecDepth 10000 in
set_option synthInstance.maxSize 2048 in
instance (z:V R₈) : Decidable (ok z) := by unfold ok;infer_instance
set_option maxHeartbeats 7800000 in
set_option maxRecDepth 10000 in
set_option synthInstance.maxSize 2048 in
def evens (z:V R₈) : Prop := 4*z.1=0 ∧ 4*z.2.1=0 ∧ 4*z.2.2.1=0 ∧ 4*z.2.2.2.1=0 ∧ 4*z.2.2.2.2=0
set_option maxHeartbeats 7800000 in
set_option maxRecDepth 10000 in
set_option synthInstance.maxSize 2048 in
instance (z:V R₈) : Decidable (evens z) := by unfold evens;infer_instance
set_option maxHeartbeats 7800000 in
set_option maxRecDepth 10000 in
set_option synthInstance.maxSize 2048 in
def ρ (a:ZMod 4) : R₈ := a.val
set_option maxHeartbeats 7800000 in
set_option maxRecDepth 10000 in
set_option synthInstance.maxSize 2048 in
theorem table (i:Tag) : ∀ a b c d e:ZMod 4,
    ok (form i (ρ a,ρ b,ρ c,ρ d,ρ e)) → evens (ρ a,ρ b,ρ c,ρ d,ρ e) := by
  cases i <;> decide +kernel
set_option maxHeartbeats 7800000 in
set_option maxRecDepth 10000 in
set_option synthInstance.maxSize 2048 in
theorem lift8 : ∀ x:R₈, ∃ y:ZMod 4, ∃ z:R₈, x=ρ y+4*z := by decide +kernel
set_option maxHeartbeats 7800000 in
set_option maxRecDepth 10000 in
set_option synthInstance.maxSize 2048 in
theorem unlift (i:Tag) (z:V R₈) (h:ok (form i z)) : evens z := by
  obtain ⟨a,b,c,d,e⟩ := z
  obtain ⟨a,u,rfl⟩ := lift8 a
  obtain ⟨b,v,rfl⟩ := lift8 b
  obtain ⟨c,w,rfl⟩ := lift8 c
  obtain ⟨d,x,rfl⟩ := lift8 d
  obtain ⟨e,y,rfl⟩ := lift8 e
  have hh : (8:R₈)=0 := by decide
  have he : Local.mul (ρ a+4*u,ρ b+4*v,ρ c+4*w,ρ d+4*x,ρ e+4*y)
      (ρ a+4*u,ρ b+4*v,ρ c+4*w,ρ d+4*x,ρ e+4*y) =
      Local.mul (ρ a,ρ b,ρ c,ρ d,ρ e) (ρ a,ρ b,ρ c,ρ d,ρ e) := by
    simp only [Local.mul,Prod.mk.injEq]
    repeat' apply And.intro
    all_goals ring_nf
    all_goals simp only [hh,show (16:R₈)=0 by decide,show (32:R₈)=0 by decide,show (64:R₈)=0 by decide,mul_zero,zero_add,add_zero]
  have hz := table i a b c d e (by unfold form at h ⊢;rwa [he] at h)
  have h4 (s t:R₈) : 4*(s+4*t)=4*s := by linear_combination 2*t*hh
  simpa only [evens,h4] using hz
end FctCube10.PureCubic.Five.ZeroSeed.Model.Sieve
end
section
-- C10ZeroNormalize
namespace FctCube10.PureCubic.Five.ZeroSeed.Model.Sieve
open Local
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 7800 in
def liftV (R : Type*) [CommRing R] (x : V ℤ) : V R := (x.1,x.2.1,x.2.2.1,x.2.2.2.1,x.2.2.2.2)
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 7800 in
def scale (q : ℚ) (x : V ℚ) : V ℚ :=
  (q*x.1,q*x.2.1,q*x.2.2.1,q*x.2.2.2.1,q*x.2.2.2.2)
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 7800 in
private theorem lift_mul (R : Type*) [CommRing R] (x y : V ℤ) :
    liftV R (Local.mul x y)=Local.mul (liftV R x) (liftV R y) := by
  obtain ⟨a,b,c,d,e⟩ := x
  obtain ⟨f,g,h,i,j⟩ := y
  dsimp [liftV,Local.mul]; push_cast; rfl
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 7800 in
theorem lift_form (R : Type*) [CommRing R] (i : Tag) (z:V ℤ) :
    liftV R (form i z) = form i (liftV R z) := by
  rw [form,lift_mul,lift_mul]
  have h : liftV R (base ℤ i)=base R i := by cases i <;> norm_num [base,liftV]
  rw [h]; rfl
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 7800 in
theorem scale_form (i : Tag) (q : ℚ) (z : V ℚ) :
    form i (scale q z) = scale (q^2) (form i z) := by
  obtain ⟨a,b,c,d,e⟩ := z
  unfold form
  generalize base ℚ i = x
  obtain ⟨f,g,h,k,j⟩ := x
  dsimp [Local.mul,scale]
  simp only [Prod.mk.injEq]
  repeat' apply And.intro
  all_goals ring
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 7800 in
private theorem even_of_zmod {a : ℤ} (h:4*(a:R₈)=0) : 2∣a := by
  have hh : ((4*a:ℤ):R₈)=0 := by push_cast;exact h
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at hh
  norm_num at hh
  omega
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 7800 in
private theorem good_square {d:ℤ} (h:IsSquare (10*d)) :
    (d:R₈)=0 ∨ (d:R₈)=2 ∨ (d:R₈)=6 := by
  let φ : ZMod 16 →+* R₈ := ZMod.castHom (by decide : 8 ∣ 16) R₈
  have hf : ∀ x y:ZMod 16, 10*x = y*y → φ x=0 ∨ φ x=2 ∨ φ x=6 := by
    unfold φ; decide +kernel
  obtain ⟨b,hb⟩ := h
  have ht := congrArg (fun n : ℤ => (n:ZMod 16)) hb
  simp only [Int.cast_mul,Int.cast_ofNat] at ht
  simpa only [map_intCast] using hf d b ht
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 7800 in
private theorem good_square_sign {d:ℤ} (h:IsSquare (10*d) ∨ IsSquare (-(10*d))) :
    (d:R₈)=0 ∨ (d:R₈)=2 ∨ (d:R₈)=6 := by
  rcases h with h|h
  · exact good_square h
  rw [←mul_neg] at h
  have ht := good_square h
  rw [Int.cast_neg] at ht
  exact (by decide +kernel : ∀ x : R₈, -x=0 ∨ -x=2 ∨ -x=6 → x=0 ∨ x=2 ∨ x=6) _ ht
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 7800 in
private theorem evens_of_relations {i:Tag} {z:V ℤ} (h1:E₁ (form i (liftV ℚ z))=0)
    (h2:E₂ (form i (liftV ℚ z))=0) (h3:IsSquare (10*A₁ (form i (liftV ℚ z))) ∨ IsSquare (-(10*A₁ (form i (liftV ℚ z))))) :
    evens (liftV R₈ z) := by
  apply unlift i
  rw [← lift_form] at h1 h2 h3 ⊢
  generalize form i z = y at h1 h2 h3 ⊢
  obtain ⟨p,q,r,s,t⟩ := y
  dsimp [E₁,E₂,A₁,T₁,liftV] at h1 h2 h3
  have h1' : r-4*(q-r)-4*(s-t)=0 := by exact_mod_cast h1
  have h2' : s-4*(q-r)-3*(s-t)=0 := by exact_mod_cast h2
  have h3' : IsSquare (10*(q-r)) ∨ IsSquare (-(10*(q-r))) := by
    rw [←Rat.isSquare_intCast_iff,←Rat.isSquare_intCast_iff (z:=-(10*(q-r)))]
    push_cast;exact h3
  refine ⟨?_,?_,?_⟩
  · simpa only [E₁,A₁,T₁,liftV,Int.cast_sub,Int.cast_mul,Int.cast_ofNat,Int.cast_zero]
      using congrArg (fun n:ℤ => (n:R₈)) h1'
  · simpa only [E₂,A₁,T₁,liftV,Int.cast_sub,Int.cast_mul,Int.cast_ofNat,Int.cast_zero]
      using congrArg (fun n:ℤ => (n:R₈)) h2'
  · simpa only [A₁,liftV,Int.cast_sub] using good_square_sign h3'
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 7800 in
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
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 7800 in
private def size (z:V ℤ) := z.1.natAbs+z.2.1.natAbs+z.2.2.1.natAbs+z.2.2.2.1.natAbs+z.2.2.2.2.natAbs
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 7800 in
private theorem primitive (z : V ℚ) (hz:z≠0) :
    ∃ w : V ℤ, ∃ q : ℚ, q≠0 ∧ liftV ℚ w=scale q z ∧ ¬evens (liftV R₈ w) := by
  classical
  let Good (n:ℕ) := ∃ w : V ℤ, size w=n ∧ ∃ q:ℚ, q≠0 ∧ liftV ℚ w=scale q z
  have hg : ∃ n, Good n := by
    unfold Good
    obtain ⟨r,s,t,u,v⟩ := z
    obtain ⟨q,hq,h⟩ := exists_common [r,s,t,u,v]
    obtain ⟨r',hr⟩ := h r (by simp)
    obtain ⟨s',hs⟩ := h s (by simp)
    obtain ⟨t',ht⟩ := h t (by simp)
    obtain ⟨u',hu⟩ := h u (by simp)
    obtain ⟨v',hv⟩ := h v (by simp)
    refine ⟨_,(r',s',t',u',v'),rfl,q,by positivity,?_⟩
    simp [liftV,scale,hr,hs,ht,hu,hv]
  obtain ⟨⟨a,b,c,d,e⟩,he,q,hq,h⟩ := Nat.find_spec hg
  refine ⟨_,q,hq,h,?_⟩
  intro ht
  obtain ⟨h1,h2,h3,h4,h5⟩ := ht
  obtain ⟨a',rfl⟩ := even_of_zmod (a:=a) h1
  obtain ⟨b',rfl⟩ := even_of_zmod (a:=b) h2
  obtain ⟨c',rfl⟩ := even_of_zmod (a:=c) h3
  obtain ⟨d',rfl⟩ := even_of_zmod (a:=d) h4
  obtain ⟨e',rfl⟩ := even_of_zmod (a:=e) h5
  have hg' : Good (size (a',b',c',d',e')) := by
    refine ⟨_,rfl,q/2,by positivity,?_⟩
    dsimp [liftV,scale] at h ⊢
    simp only [Prod.mk.injEq] at h ⊢
    obtain ⟨h1,h2,h3,h4,h5⟩ := h
    push_cast at h1 h2 h3 h4 h5
    refine ⟨?_,?_,?_,?_,?_⟩ <;> linarith
  have hle := Nat.find_min' hg hg'
  simp only [size,Int.natAbs_mul,show (2:ℤ).natAbs=2 by decide] at he hle
  obtain ⟨r,s,t,u,v⟩ := z
  simp [liftV,scale,show a'=0 by omega,show b'=0 by omega,show c'=0 by omega,
    show d'=0 by omega,show e'=0 by omega,hq] at h
  apply hz
  obtain ⟨hr,hs,ht,hu,hv⟩ := h
  subst r;subst s;subst t;subst u;subst v
  rfl
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 7800 in
theorem exclude {i:Tag} {z:V ℚ} (hz:z≠0)
    (h1:E₁ (form i z)=0) (h2:E₂ (form i z)=0) (h3:IsSquare (10*A₁ (form i z)) ∨ IsSquare (-(10*A₁ (form i z)))) : False := by
  obtain ⟨w,q,_,hw,hn⟩ := primitive z hz
  apply hn
  apply evens_of_relations (i:=i)
  · rw [hw,scale_form]
    dsimp [E₁,A₁,T₁,scale] at *
    linear_combination q^2*h1
  · rw [hw,scale_form]
    dsimp [E₂,A₁,T₁,scale] at *
    linear_combination q^2*h2
  · rw [hw,scale_form]
    rcases h3 with ⟨k,hk⟩|⟨k,hk⟩
    · left; refine ⟨q*k,?_⟩
      dsimp [A₁,scale] at *
      linear_combination q^2*hk
    · right;refine ⟨q*k,?_⟩
      dsimp [A₁,scale] at *
      linear_combination q^2*hk
end FctCube10.PureCubic.Five.ZeroSeed.Model.Sieve
end
section
-- C10ZeroMax
open Polynomial Algebra NumberField Module
namespace FctCube10.PureCubic.Five.ZeroSeed.Model.Pure
noncomputable def F : ℤ[X] := X^5-C 2
theorem monic_F : F.Monic := by unfold F; monicity!
theorem degree_F : F.natDegree=5 := by unfold F; compute_degree!
theorem eisenstein_F : F.IsEisensteinAt (Ideal.span {(2:ℤ)}) := by
  constructor
  · rw [monic_F.leadingCoeff, Ideal.mem_span_singleton]; decide
  · intro n hn
    rw [degree_F] at hn
    rw [Ideal.mem_span_singleton]
    interval_cases n <;> norm_num [F,coeff_X_pow,coeff_C_mul_X_pow]
  · rw [Ideal.span_singleton_pow,Ideal.mem_span_singleton]
    norm_num [F,coeff_X_pow,coeff_C_mul_X_pow]
theorem irreducible_F : Irreducible F :=
  eisenstein_F.irreducible ((Ideal.span_singleton_prime (by decide : (2:ℤ) ≠ 0)).mpr
    (Int.prime_iff_natAbs_prime.mpr (by decide))) monic_F.isPrimitive (by rw [degree_F]; decide)
variable {O : Type*} [CommRing O]
theorem aeval_F {b : O} (hb : b^5-2=0) : aeval b F = 0 := by
  rw [F,map_sub,map_pow,aeval_C,aeval_X,map_ofNat]; exact hb
theorem integral_b {b : O} (hb : b^5-2=0) : IsIntegral ℤ b :=
  ⟨F,monic_F,aeval_F hb⟩
variable [IsDomain O] [CharZero O]
theorem minpoly_b {b : O} (hb : b^5-2=0) : minpoly ℤ b = F := by
  have hi := integral_b hb
  have hd : minpoly ℤ b ∣ F := minpoly.isIntegrallyClosed_dvd hi (aeval_F hb)
  have hd' : F ∣ minpoly ℤ b := (minpoly.irreducible hi).dvd_symm irreducible_F hd
  exact (minpoly.IsIntegrallyClosed.unique_of_degree_le_degree_minpoly monic_F (aeval_F hb)
    (degree_le_of_dvd hd' (minpoly.ne_zero hi))).symm
abbrev K := L
noncomputable def a : K := w
theorem a_relation : a^5-2=0 := sub_eq_zero.mpr w5
theorem degree : finrank ℚ K=5 := degree_L
noncomputable def A : 𝓞 K := ⟨a,integral_b a_relation⟩
theorem A_relation : A^5-2=0 := by
  apply RingOfIntegers.coe_injective
  simpa only [map_sub,map_add,map_mul,map_pow,map_ofNat,map_zero] using
    (show (algebraMap (𝓞 K) K A)^5-2=0 from a_relation)
noncomputable def pb : PowerBasis ℚ K := AdjoinRoot.powerBasis irr_E.ne_zero
theorem pb_gen : pb.gen = a := rfl
theorem dim : pb.dim = 5 := pb.finrank.symm.trans degree
theorem a5 : a^5 = 2 := sub_eq_zero.mp a_relation
theorem A5 : A^5 = 2 := sub_eq_zero.mp A_relation
noncomputable def G : ℤ[X] :=
  X^5+C 10*X^4+C 40*X^3+C 80*X^2+C 80*X^1+C 30
theorem monic_G : G.Monic := by unfold G; monicity!
theorem degree_G : G.natDegree=5 := by unfold G; compute_degree!
theorem eisenstein_G : G.IsEisensteinAt (Ideal.span {(5:ℤ)}) := by
  constructor
  · rw [monic_G.leadingCoeff, Ideal.mem_span_singleton]; decide
  · intro n hn
    rw [degree_G] at hn
    rw [Ideal.mem_span_singleton]
    interval_cases n <;> norm_num [G,coeff_X,coeff_X_pow,coeff_C_mul_X_pow]
  · rw [Ideal.span_singleton_pow,Ideal.mem_span_singleton]
    norm_num [G,coeff_X,coeff_X_pow,coeff_C_mul_X_pow]
theorem irreducible_G : Irreducible G :=
  eisenstein_G.irreducible ((Ideal.span_singleton_prime (by decide : (5:ℤ) ≠ 0)).mpr
    (Int.prime_iff_natAbs_prime.mpr (by decide))) monic_G.isPrimitive (by rw [degree_G]; decide)
theorem aeval_G : aeval (a-2) G = 0 := by
  simp only [G,map_add,map_mul,map_pow,aeval_X,map_ofNat]
  linear_combination a_relation
theorem int_shift : IsIntegral ℤ (a-2) := ⟨G,monic_G,aeval_G⟩
theorem minpoly_shift : minpoly ℤ (a-2) = G := by
  have hi := int_shift
  have hd : minpoly ℤ (a-2) ∣ G := minpoly.isIntegrallyClosed_dvd hi aeval_G
  have hd' : G ∣ minpoly ℤ (a-2) := (minpoly.irreducible hi).dvd_symm irreducible_G hd
  exact (minpoly.IsIntegrallyClosed.unique_of_degree_le_degree_minpoly monic_G aeval_G
    (degree_le_of_dvd hd' (minpoly.ne_zero hi))).symm
theorem shift_adjoin (R : Type*) [CommRing R] [Algebra R K] :
    adjoin R ({a-2}:Set K) = adjoin R ({a}:Set K) := by
  apply le_antisymm
  · apply adjoin_le
    exact Set.singleton_subset_iff.mpr (sub_mem
      (subset_adjoin (Set.mem_singleton a)) (ofNat_mem _ _))
  · apply adjoin_le
    have h : a-2 ∈ adjoin R ({a-2}:Set K) := subset_adjoin (Set.mem_singleton _)
    exact Set.singleton_subset_iff.mpr (by simpa using add_mem h (ofNat_mem _ 2))
noncomputable def pbShift : PowerBasis ℚ K :=
  PowerBasis.ofAdjoinEqTop int_shift.tower_top (by rw [shift_adjoin]; exact pb.adjoin_gen_eq_top)
theorem pbShift_gen : pbShift.gen = a-2 := rfl
theorem minpoly_Q_a : minpoly ℚ a = X^5-C 2 := by
  rw [minpoly.isIntegrallyClosed_eq_field_fractions' ℚ (integral_b a_relation), minpoly_b a_relation]
  rw [F,Polynomial.map_sub,Polynomial.map_pow,Polynomial.map_X,Polynomial.map_C]; norm_num
theorem norm_Q_a : Algebra.norm ℚ a = 2 := by
  rw [← pb_gen,Algebra.PowerBasis.norm_gen_eq_coeff_zero_minpoly,dim,pb_gen,minpoly_Q_a]
  norm_num [coeff_X_pow]
theorem discr_power : Algebra.discr ℚ pb.basis = 50000 := by
  have hh : aeval a (minpoly ℚ a).derivative = (5:K)*a^4 := by
    rw [minpoly_Q_a,derivative_sub,derivative_X_pow,derivative_C]
    norm_num
  have hn : Algebra.norm ℚ (5:K) = 5^5 := by
    simpa [degree] using (Algebra.norm_natCast (S:=K) ℚ 5)
  rw [Algebra.discr_powerBasis_eq_norm,degree,pb_gen,hh,map_mul,map_pow,hn,norm_Q_a]
  norm_num
theorem in_adjoin {x : K} (hx : IsIntegral ℤ x) : x ∈ adjoin ℤ ({a}:Set K) := by
  have h1 := Algebra.discr_mul_isIntegral_mem_adjoin ℚ (B:=pb) (integral_b
    (show pb.gen^5-2=0 from a_relation)) hx
  rw [discr_power,pb_gen] at h1
  have h2 : (5:ℤ)^5 • ((2:ℤ)^4 • x) ∈ adjoin ℤ ({pbShift.gen}:Set K) := by
    rw [pbShift_gen,shift_adjoin,show (5:ℤ)^5 • ((2:ℤ)^4 • x) = (50000:ℚ) • x by
      rw [← mul_smul,zsmul_eq_mul,Algebra.smul_def]; norm_num]
    exact h1
  have h3 := mem_adjoin_of_smul_prime_pow_smul_of_minpoly_isEisensteinAt (B:=pbShift)
    (Int.prime_iff_natAbs_prime.mpr (by decide : Nat.Prime (5:ℤ).natAbs))
    int_shift (hx.smul ((2:ℤ)^4)) h2 (by rw [pbShift_gen,minpoly_shift]; exact eisenstein_G)
  rw [pbShift_gen,shift_adjoin] at h3
  refine mem_adjoin_of_smul_prime_pow_smul_of_minpoly_isEisensteinAt (B:=pb)
    (Int.prime_iff_natAbs_prime.mpr (by decide : Nat.Prime (2:ℤ).natAbs))
    (integral_b a_relation) hx h3 ?_
  rw [pb_gen,minpoly_b a_relation]
  exact eisenstein_F
theorem maximal_order : IsIntegralClosure (adjoin ℤ ({a}:Set K)) ℤ K := by
  refine ⟨Subtype.val_injective,fun {x} => ⟨fun h => ⟨⟨x,in_adjoin h⟩,rfl⟩,?_⟩⟩
  rintro ⟨y,rfl⟩
  exact (adjoin_le_integralClosure (integral_b a_relation)) y.property
theorem A_adjoin : adjoin ℤ ({A}:Set (𝓞 K)) = ⊤ := by
  apply top_unique
  intro x _
  have h := in_adjoin x.isIntegral_coe
  rw [Algebra.adjoin_singleton_eq_range_aeval] at h ⊢
  obtain ⟨P,hP⟩ := h
  refine ⟨P,RingOfIntegers.coe_injective ?_⟩
  change algebraMap (𝓞 K) K (aeval A P) = _
  rw [← aeval_algebraMap_apply]
  exact hP
theorem discr_K : NumberField.discr K = 50000 := by
  have hi : IsIntegral ℤ pb.gen := integral_b a_relation
  have hmin := minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hi
  apply Int.cast_injective (α:=ℚ)
  rw [NumberField.coe_discr]
  convert (Algebra.discr_eq_discr_of_toMatrix_coeff_isIntegral K
    (b:=integralBasis K) (b':=pb.basis) ?_ ?_).trans discr_power using 1
  · intro i j
    rw [Basis.toMatrix_apply,pb.basis_eq_pow]
    let y : 𝓞 K := ⟨pb.gen^j.val,hi.pow j.val⟩
    change IsIntegral ℤ ((integralBasis K).repr (algebraMap (𝓞 K) K y) i)
    rw [NumberField.integralBasis_repr_apply]
    exact isIntegral_algebraMap
  · intro i j
    rw [Basis.toMatrix_apply,NumberField.integralBasis_apply]
    have had := in_adjoin (RingOfIntegers.basis K j).isIntegral_coe
    rw [Algebra.adjoin_singleton_eq_range_aeval] at had
    obtain ⟨P,hP⟩ := had
    change aeval pb.gen P = _ at hP
    rw [← hP,aeval_eq_sum_range,map_sum,Finset.sum_apply']
    refine IsIntegral.sum _ fun n _ => ?_
    rw [Algebra.smul_def,IsScalarTower.algebraMap_apply ℤ ℚ K,← Algebra.smul_def,
      map_smul,algebraMap_smul]
    exact (PowerBasis.repr_gen_pow_isIntegral hi hmin _ _).smul _
end FctCube10.PureCubic.Five.ZeroSeed.Model.Pure
end
section
-- C10ZeroDiscr
open Polynomial NumberField
namespace FctCube10.PureCubic.Five.ZeroSeed.Model
noncomputable section
set_option maxHeartbeats 2200000 in
set_option maxRecDepth 8000 in
private theorem step {f g h p : ℤ[X]} {n : ℕ} {c d : ℤ}
    (hf : C d*f = C c*h+g*p) (hg : g.natDegree≤n+1)
    (hh : h.natDegree≤n) (hp : p.natDegree≤1) :
    d^(n+1)*resultant f g (n+2) (n+1) =
    c^(n+1)*((-1)^((n+1)*2)*g.coeff (n+1)^2*((-1)^(n*(n+1))*resultant g h (n+1) n)) := by
  rw [← resultant_C_mul_left,hf,resultant_add_mul_left _ _ _ _ _ (by omega) hg,
    resultant_C_mul_left,resultant_add_left_deg _ _ _ _ _ hh,resultant_comm h g]
set_option maxHeartbeats 2200000 in
set_option maxRecDepth 8000 in
private def g4 : ℤ[X] := X^4-C 108000*X^2+C 19440000*X-C 972000000
set_option maxHeartbeats 2200000 in
set_option maxRecDepth 8000 in
private def g3 : ℤ[X] := -X^3+C 405*X^2-C 54000*X+C 2362500
set_option maxHeartbeats 2200000 in
set_option maxRecDepth 8000 in
private def g2 : ℤ[X] := C 3*X^2-C 100*X-C 22500
set_option maxHeartbeats 2200000 in
set_option maxRecDepth 8000 in
private def g1 : ℤ[X] := C 23175-C 221*X
set_option maxHeartbeats 2200000 in
set_option maxRecDepth 8000 in
private theorem d4 : g4.natDegree≤4 := by unfold g4;compute_degree!
set_option maxHeartbeats 2200000 in
set_option maxRecDepth 8000 in
private theorem d3 : g3.natDegree≤3 := by unfold g3;compute_degree!
set_option maxHeartbeats 2200000 in
set_option maxRecDepth 8000 in
private theorem d2 : g2.natDegree≤2 := by unfold g2;compute_degree!
set_option maxHeartbeats 2200000 in
set_option maxRecDepth 8000 in
private theorem d1 : g1.natDegree≤1 := by unfold g1;compute_degree!
set_option maxHeartbeats 2200000 in
set_option maxRecDepth 8000 in
private theorem r21 : resultant g2 g1 2 1=151875 := by
  have hh : C (48841:ℤ)*g2=C 151875*1+g1*(-663*X-47425) := by
    simp only [g1,g2,map_ofNat];ring
  have hs := step (n:=0) hh d1 (by simp) (by compute_degree!)
  norm_num [show g1.coeff 1= -221 by simp [g1]] at hs
  omega
set_option maxHeartbeats 2200000 in
set_option maxRecDepth 8000 in
private theorem r32 : resultant g3 g2 3 2=67500000000 := by
  have hh : C (9:ℤ)*g3=C 2000*g1+g2*(1115-3*X) := by
    simp only [g3,g2,g1,map_ofNat];ring
  have hs := step (n:=1) hh d2 d1 (by compute_degree!)
  norm_num [r21,show g2.coeff 2=3 by simp [g2,coeff_X,coeff_X_pow]] at hs
  omega
set_option maxHeartbeats 2200000 in
set_option maxRecDepth 8000 in
private theorem r43 : resultant g4 g3 4 3=20759414062500000000 := by
  have hh : C (1:ℤ)*g4=C 675*g2+g3*(-X-405) := by
    simp only [g4,g3,g2,map_one,map_ofNat];ring
  have hs := step (n:=2) hh d3 d2 (by compute_degree!)
  norm_num [r32,show g3.coeff 3= -1 by simp [g3,coeff_X,coeff_X_pow]] at hs
  exact hs
set_option maxHeartbeats 2200000 in
set_option maxRecDepth 8000 in
private theorem r54 : resultant (g ℤ) g4 5 4=557885504160000000000000000000000000000 := by
  have hh : C (1:ℤ)*g ℤ=C 72000*g3+g4*X := by
    simp only [g,g4,g3,map_one,map_ofNat];ring
  have hs := step (n:=3) hh d4 d3 (by simp)
  norm_num [r43,show g4.coeff 4=1 by simp [g4,coeff_X,coeff_X_pow]] at hs
  exact hs
set_option maxHeartbeats 2200000 in
set_option maxRecDepth 8000 in
theorem degree_gZ : (g ℤ).natDegree=5 := by unfold g;compute_degree!
set_option maxHeartbeats 2200000 in
set_option maxRecDepth 8000 in
theorem monic_gZ : (g ℤ).Monic := by unfold g;monicity!
set_option maxHeartbeats 2200000 in
set_option maxRecDepth 8000 in
theorem discr_gZ : (g ℤ).discr = 2^32*3^20*5^33 := by
  have hg : derivative (g ℤ)=C 5*g4 := by
    simp [g,g4,derivative_sub,derivative_add,map_ofNat]
    ring
  have hs := resultant_deriv (f:=g ℤ) (natDegree_pos_iff_degree_pos.mp (by rw [degree_gZ]; decide))
  rw [degree_gZ,monic_gZ.leadingCoeff,hg,show 5-1=(4:ℕ) by decide,
    resultant_C_mul_right,r54] at hs
  norm_num at hs ⊢
  exact hs.symm
end
end FctCube10.PureCubic.Five.ZeroSeed.Model
end
section
-- C10ZeroIdeal
open NumberField NumberField.InfinitePlace Module Ideal Polynomial
open scoped nonZeroDivisors Real
namespace FctCube10.PureCubic.Five.ZeroSeed.Model.Pure
theorem reduce_inside (J : Ideal (𝓞 K)) (k : ℕ) (hJ : A-k ∈ J)
    (x : 𝓞 K) : ∃ z : ℤ, x-z ∈ J := by
  have hx : x ∈ Algebra.adjoin ℤ ({A}:Set (𝓞 K)) := by rw [A_adjoin]; trivial
  induction hx using Algebra.adjoin_induction with
  | mem y hy =>
    obtain rfl := Set.mem_singleton_iff.mp hy
    exact ⟨k,by simpa using hJ⟩
  | algebraMap z => exact ⟨z,by simp⟩
  | add x y _ _ h1 h2 =>
    obtain ⟨u,hu⟩ := h1
    obtain ⟨v,hv⟩ := h2
    refine ⟨u+v,?_⟩
    rw [Int.cast_add,add_sub_add_comm]
    exact J.add_mem hu hv
  | mul x y _ _ h1 h2 =>
    obtain ⟨u,hu⟩ := h1
    obtain ⟨v,hv⟩ := h2
    refine ⟨u*v,?_⟩
    rw [Int.cast_mul,show x*y-(u:𝓞 K)*v = y*(x-u)+u*(y-v) by ring]
    exact J.add_mem (J.mul_mem_left _ hu) (J.mul_mem_left _ hv)
theorem linear_eq {I : Ideal (𝓞 K)} (hI : I.IsPrime)
    {p : ℕ} (hp : Nat.Prime p) (hpm : (p:𝓞 K) ∈ I)
    (k : ℕ) (ha : A-k ∈ I) :
    I = Ideal.span {(p:𝓞 K),A-k} := by
  let J := Ideal.span {(p:𝓞 K),A-k}
  have hj : J ≤ I := by
    apply Ideal.span_le.mpr
    exact Set.insert_subset hpm (Set.singleton_subset_iff.mpr ha)
  have h0 : (p:ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have h1 := (Ideal.span_singleton_prime h0).mpr
    (Int.prime_iff_natAbs_prime.mpr (by simpa using hp))
  have he : Ideal.span {(p:ℤ)} = Ideal.comap (algebraMap ℤ (𝓞 K)) I := by
    apply (h1.isMaximal (mt Ideal.span_singleton_eq_bot.mp h0)).eq_of_le
      (hI.comap _).ne_top
    rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_comap]
    simpa using hpm
  refine le_antisymm ?_ hj
  intro x hx
  obtain ⟨z,hz⟩ := reduce_inside J k (Ideal.subset_span (by simp)) x
  have hzi : (z:𝓞 K) ∈ I := by simpa using I.sub_mem hx (hj hz)
  have hzz : z ∈ Ideal.span {(p:ℤ)} := by rw [he, Ideal.mem_comap]; exact hzi
  obtain ⟨r,rfl⟩ := Ideal.mem_span_singleton.mp hzz
  have hm : (((p:ℤ)*r:ℤ):𝓞 K) ∈ J := by
    rw [Int.cast_mul,Int.cast_natCast]
    exact J.mul_mem_right _ (Ideal.subset_span (by simp))
  simpa using J.add_mem hz hm
noncomputable def pbZ : PowerBasis ℤ (𝓞 K) :=
  PowerBasis.ofAdjoinEqTop' (integral_b A_relation) A_adjoin
theorem pbZ_gen : pbZ.gen = A := by
  exact PowerBasis.ofAdjoinEqTop'_gen (integral_b A_relation) A_adjoin
theorem real_places : nrRealPlaces K=1 := by
  classical
  have hreal : nrRealPlaces K ≤ 1 := by
    apply Fintype.card_le_one_iff.mpr
    intro v w
    apply Subtype.ext
    apply (embedding_injective K)
    let f := embedding_of_isReal v.prop
    let g := embedding_of_isReal w.prop
    have h : f.toRatAlgHom = g.toRatAlgHom := by
      apply pb.algHom_ext
      change f a = g a
      apply (Odd.strictMono_pow (R:=ℝ) (by decide : Odd 5)).injective
      change (f a)^5 = (g a)^5
      rw [← map_pow,← map_pow,a5,map_ofNat,map_ofNat]
    apply DFunLike.ext
    intro x
    rw [← embedding_of_isReal_apply v.prop,← embedding_of_isReal_apply w.prop]
    exact congrArg Complex.ofReal (DFunLike.congr_fun h x)
  have hc := (card_add_two_mul_card_eq_rank K).trans degree
  omega
theorem complex_places : nrComplexPlaces K=2 := by
  have hc := (card_add_two_mul_card_eq_rank K).trans degree
  rw [real_places] at hc; omega
theorem minkowski_bound :
    (4/π)^2 * ((Nat.factorial 5:ℝ) / (5:ℝ)^5 * Real.sqrt |((50000:ℤ):ℝ)|) < 14 := by
  have hs : Real.sqrt 50000 < 224 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have hpi : (3.14:ℝ)^2 < π^2 := by gcongr; exact Real.pi_gt_d2
  norm_num [Nat.factorial]
  rw [div_pow,div_mul_eq_mul_div,div_lt_iff₀ (by positivity)]
  linarith only [hpi, hs]
variable {R : Type*} [CommRing R]
private theorem two_generators (p q g a b v z : R) (h : a*p+b*q=g)
    (h1 : p=g*v) (h2 : q=g*z) :
    Ideal.span {p,q} = Ideal.span {g} := by
  refine le_antisymm (Ideal.span_le.mpr ?_) ((Ideal.span_singleton_le_iff_mem _).mpr ?_)
  · intro x hx
    rw [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl|rfl
    · exact Ideal.mem_span_singleton.mpr ⟨v,h1⟩
    · exact Ideal.mem_span_singleton.mpr ⟨z,h2⟩
  · exact Ideal.mem_span_pair.mpr ⟨a,b,h⟩
theorem ideal_2 (t : R) (h : t^5=2) :
    Ideal.span {(2:R), t-0} = Ideal.span {t} := by
  refine two_generators _ _ _ 0 (1) (t^4) (1) ?_ ?_ ?_
  · ring
  · linear_combination (-1)*h
  · ring
theorem ideal_3 (t : R) (h : t^5=2) :
    Ideal.span {(3:R), t-2} = Ideal.span {t + 1} := by
  refine two_generators _ _ _ 1 (1) (t^4 - t^3 + t^2 - t + 1) (-t^4 + t^3 - t^2 + t) ?_ ?_ ?_
  · ring
  · linear_combination (-1)*h
  · linear_combination (1)*h
theorem ideal_5 (t : R) (h : t^5=2) :
    Ideal.span {(5:R), t-2} = Ideal.span {t^2 + 1} := by
  refine two_generators _ _ _ 1 (t + 2) (t^4 + 2*t^3 - t^2 - 2*t + 1) (-t^3 + t) ?_ ?_ ?_
  · ring
  · linear_combination (-t - 2)*h
  · linear_combination (1)*h
theorem ideal_7 (t : R) (h : t^5=2) :
    Ideal.span {(7:R), t-4} = Ideal.span {t^3 - 1} := by
  refine two_generators _ _ _ 9 (t^2 + 4*t + 16) (2*t^4 + t^3 + 4*t^2 + 2*t + 1) (-t^4 - 2*t^2 - t) ?_ ?_ ?_
  · ring
  · linear_combination (-2*t^2 - t - 4)*h
  · linear_combination (t^2 + 2)*h
theorem ideal_13 (t : R) (h : t^5=2) :
    Ideal.span {(13:R), t-6} = Ideal.span {t^4 - t^2 + 1} := by
  refine two_generators _ _ _ 97 (t^3 + 6*t^2 + 35*t + 210) (4*t^4 - 2*t^3 + t^2 + 6*t - 3) (-2*t^4 + t^3 - 3*t + 2) ?_ ?_ ?_
  · ring
  · linear_combination (-4*t^3 + 2*t^2 + 3*t - 8)*h
  · linear_combination (2*t^3 - t^2 - 2*t + 4)*h
theorem residue_control :
    (∀ p : ℕ, p.Prime → p < 14 → p=2 ∨ p=3 ∨ p=5 ∨ p=7 ∨ p=11 ∨ p=13) := by
  intro p hp hb
  interval_cases p <;> first | decide | exact absurd hp (by decide)
theorem root_7 : ∀ t : ZMod 7, t^5=2 → t=4 := by decide +kernel
theorem root_11 : ∀ t : ZMod 11, t^5≠2 := by decide +kernel
theorem root_13 : ∀ t : ZMod 13, t^5=2 → t=6 := by decide +kernel
end FctCube10.PureCubic.Five.ZeroSeed.Model.Pure
end
section
-- C10ZeroPID
open NumberField NumberField.InfinitePlace Module Ideal
open scoped nonZeroDivisors Real
namespace FctCube10.PureCubic.Five.ZeroSeed.Model.Pure
theorem exists_root {I : Ideal (𝓞 K)} {p : ℕ} (hp : p.Prime)
    (hI : I.absNorm=p) :
    ∃ t : ZMod p, t^5=2 ∧ ∀ k : ℕ, t=(k:ZMod p) → A-k ∈ I := by
  rw [Ideal.absNorm_eq_natCard] at hI
  let : Finite ((𝓞 K) ⧸ I) := Nat.finite_of_card_ne_zero (hI.trans_ne hp.ne_zero)
  let := Fintype.ofFinite ((𝓞 K) ⧸ I)
  rw [Nat.card_eq_fintype_card] at hI
  let e := (ZMod.ringEquivOfPrime _ hp hI).symm
  let q := Ideal.Quotient.mk I
  refine ⟨e (q A), ?_, ?_⟩
  · rw [← map_pow,← map_pow,A5,map_ofNat,map_ofNat]
  · intro k hk
    apply (Ideal.Quotient.eq_zero_iff_mem).mp
    apply e.injective
    change e (q (A-k)) = _
    rw [map_sub,map_natCast,map_sub,map_natCast,map_zero,hk,sub_self]
theorem degree_one_three {I : Ideal (𝓞 K)} (hI : I.IsPrime) (hI0 : I ≠ ⊥)
    (h3 : (3:𝓞 K) ∈ I) (n : ℕ) (hn : 0<n)
    (he : I.absNorm=3^n) (hb : I.absNorm<14) : A-2 ∈ I := by
  let := hI.isMaximal hI0
  let := Ideal.Quotient.field I
  have hcard : Nat.card ((𝓞 K) ⧸ I) = 3^n := by rw [← Ideal.absNorm_eq_natCard];exact he
  let : Finite ((𝓞 K) ⧸ I) := Nat.finite_of_card_ne_zero (hcard.trans_ne (by positivity))
  let := Fintype.ofFinite ((𝓞 K) ⧸ I)
  let φ := Ideal.Quotient.mk I
  let x := -φ A
  have h0 : φ 3=0 := Ideal.Quotient.eq_zero_iff_mem.mpr h3
  rw [map_ofNat] at h0
  have hx : x^5=1 := by
    change (-φ A)^5=1
    rw [neg_pow,←map_pow,A5,map_ofNat]
    linear_combination -h0
  have hx0 : x≠0 := by intro h; rw [h] at hx; simp at hx
  have hx1 : x=1 := by
    by_contra hne
    have : Fact (Nat.Prime 5) := ⟨by decide⟩
    have horder := orderOf_dvd_of_pow_eq_one (FiniteField.pow_card_sub_one_eq_one x hx0)
    rw [orderOf_eq_prime hx hne,← Nat.card_eq_fintype_card,hcard] at horder
    have hn' : n<3 := by
      apply (Nat.pow_lt_pow_iff_right (by decide : 1<3)).mp
      rw [←he];omega
    interval_cases n <;> exact absurd horder (by decide)
  change -φ A=1 at hx1
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  change φ (A-2)=0
  rw [map_sub,map_ofNat]
  linear_combination -hx1-h0
theorem principal_small {I : Ideal (𝓞 K)} (hI : I.IsPrime) (hI0 : I ≠ ⊥)
    (hb : I.absNorm<14) : Submodule.IsPrincipal I := by
  let := hI.isMaximal hI0
  obtain ⟨p,n,hn,hpm,hp,he⟩ := Ideal.exists_prime_and_absNorm_eq_pow I
  have hpn : p<14 := lt_of_le_of_lt (Nat.le_self_pow (by omega : n≠0) p) (he ▸ hb)
  by_cases h2 : p=2
  · subst p
    have h : A ∈ I := hI.mem_of_pow_mem (n:=5) (by rw [A5];simpa using hpm)
    have hlin := linear_eq hI hp hpm 0 (by simpa using h)
    rw [Nat.cast_zero] at hlin
    exact ⟨⟨_,hlin.trans (ideal_2 A A5)⟩⟩
  by_cases h3 : p=3
  · subst p
    have h := degree_one_three hI hI0 (by simpa using hpm) n hn he hb
    exact ⟨⟨_, (linear_eq hI hp hpm 2 (by simpa using h)).trans (ideal_3 A A5)⟩⟩
  by_cases h5 : p=5
  · subst p
    have h : A-2 ∈ I := by
      apply hI.mem_of_pow_mem (n:=5)
      rw [show (A-2)^5=5*(-2*A^4+8*A^3-16*A^2+16*A-6) by linear_combination A5]
      exact I.mul_mem_right _ (by simpa using hpm)
    exact ⟨⟨_, (linear_eq hI hp hpm 2 (by simpa using h)).trans (ideal_5 A A5)⟩⟩
  have hge : 7≤p := by
    rcases residue_control p hp hpn with h|h|h|h|h|h <;> omega
  have hn1 : n=1 := by
    by_contra hs
    have hn2 : 2≤n := by omega
    have h49 : 7^2 ≤ p^n := by gcongr <;> omega
    omega
  rw [hn1,pow_one] at he
  obtain ⟨t,ht,htk⟩ := exists_root hp he
  rcases residue_control p hp hpn with rfl|rfl|rfl|rfl|rfl|rfl
  · omega
  · omega
  · omega
  · exact ⟨⟨_, (linear_eq hI hp hpm 4 (htk 4 (root_7 t ht))).trans (ideal_7 A A5)⟩⟩
  · exact absurd ht (root_11 t)
  · exact ⟨⟨_, (linear_eq hI hp hpm 6 (htk 6 (root_13 t ht))).trans (ideal_13 A A5)⟩⟩
theorem quintic_pid : IsPrincipalIdealRing (𝓞 K) := by
  apply NumberField.RingOfIntegers.isPrincipalIdealRing_of_isPrincipal_of_norm_le_of_isPrime
  intro I hI hN
  apply principal_small hI (nonZeroDivisors.ne_zero I.prop)
  rw [degree,complex_places,discr_K] at hN
  have h : (Ideal.absNorm (I:Ideal (𝓞 K)) : ℝ) < 14 := hN.trans_lt minkowski_bound
  exact_mod_cast h
theorem class_number_one : NumberField.classNumber K = 1 :=
  NumberField.classNumber_eq_one_iff.mpr quintic_pid
end FctCube10.PureCubic.Five.ZeroSeed.Model.Pure
end
