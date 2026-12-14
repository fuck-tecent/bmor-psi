import Conjectures.Goldbach.FctCube8.P07
import Conjectures.Goldbach.FctCube8.P14
import Conjectures.Goldbach.FctCube8.P09
import Mathlib.SetTheory.Cardinal.Finite
import Conjectures.Goldbach.FctCube8.P02
import Mathlib.Tactic.FieldSimp
import Conjectures.Goldbach.FctCube8.P03
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.NumberTheory.Height.NumberField
import Conjectures.Goldbach.FctCube8.P10
import Conjectures.Goldbach.FctCube8.P05
import Mathlib.RingTheory.EuclideanDomain
import Mathlib.RingTheory.DedekindDomain.AdicValuation.Valuation
import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Fin

/- FctCube8RankBridge -/
section Bundled_FctCube8RankBridge

namespace FctCube8
open FctCube8.K12
open FctCube8.C5.E7 (curve)

theorem cube8_of_cross_ranks [DecidableEq K12F]
    (hr7 : Module.Finite ℤ (curve (Tower.gamma7 (g (f b)) (g t) w0)).Point ∧
      Module.finrank ℤ (curve (Tower.gamma7 (g (f b)) (g t) w0)).Point ≤ 4)
    (hr9 : Module.Finite ℤ (curve (Tower.gamma9 (g (f b)) (g t) w0)).Point ∧
      Module.finrank ℤ (curve (Tower.gamma9 (g (f b)) (g t) w0)).Point ≤ 4) :
    ∀ x y z : ℕ, 1 < x → 1 < y → 1 < z →
      Nat.Coprime x y → Nat.Coprime x z → Nat.Coprime y z →
      (x^2+y^3=z^8 ∨ x^2+z^8=y^3 ∨ y^3+z^8=x^2) →
      max (x^2) (max (y^3) (z^8)) ≤ 902576261010649 :=
  cutoff_from_classification K4.class1999 (C31.Test.class2003_of_ranks hr7 hr9)

end FctCube8

end Bundled_FctCube8RankBridge

/- TowerNorm -/
section Bundled_TowerNorm

namespace FctCube8.Tower
variable {R : Type} [CommRing R] {b t w : R}

set_option maxHeartbeats 1000000 in
theorem norm_P (hb : b^3=2) (ht : t^2=b-1)  :
    P b t * P b (-t) = 1+b := by
  unfold P
  linear_combination (-1)*ht +
    (b)*hb

set_option maxHeartbeats 1000000 in
theorem norm_m (hb : b^3=2) (ht : t^2=b-1)  :
    m b t * m b (-t) = -1 := by
  unfold m
  linear_combination (-b^2 - 4*b - 4)*ht +
    (b - 3)*hb

set_option maxHeartbeats 1000000 in
theorem norm_B (hb : b^3=2) (ht : t^2=b-1)  :
    B b t * B b (-t) = b := by
  unfold B
  linear_combination (-b^4 - 2*b^3 - 3*b^2 - 2*b - 1)*ht +
    (-b^2 - b - 1)*hb

set_option maxHeartbeats 1000000 in
theorem norm_h (hb : b^3=2) (ht : t^2=b-1)  :
    h b t * h b (-t) = b-1 := by
  unfold h
  linear_combination (-b^4 + 2*b^3 - 3*b^2 + 2*b - 1)*ht +
    (-b^2 + 4*b - 3)*hb

set_option maxHeartbeats 1000000 in
theorem norm_PQ (hb : b^3=2) (ht : t^2=b-1)  :
    P b t * Q b t = 1+b := by
  unfold P Q
  linear_combination (-1)*ht +
    (b)*hb

set_option maxHeartbeats 1000000 in
theorem D0_eq (hb : b^3=2) (ht : t^2=b-1)  :
    D0 b t = b * P b t * m b t * h b t := by
  unfold D0 P m h
  linear_combination (b^6 + 2*b^4 + 2*b^3 + 2*b^2 - 5*b + t*(-b^4 - b^3 + b^2 - 2*b))*ht +
    (b^4*t + b^3*(-3*t - 1) + 4*b^2 - 3*b - t)*hb

set_option maxHeartbeats 1000000 in
theorem norm_WP (hb : b^3=2) (ht : t^2=b-1) (hw : w^2=D0 b t) :
    WP b t w * WP b t (-w) = 16 * P b t := by
  unfold WP P
  unfold D0 at hw
  linear_combination (-4*b^4*t^2 - 8*b^3*t^2 - 16*b^3*t - 4*b^2*t^2 - 16*b^2*t - 16*b^2)*hw +
    (4*b^6 + 4*b^5 - 4*b^4 - 36*b^3 - 28*b^2 + t*(-8*b^4 - 16*b^3 - 8*b^2))*ht +
    (4*b^4 + b^2*(8*t - 8) + b*(-8*t - 8) - 8*t - 8)*hb

set_option maxHeartbeats 1000000 in
theorem norm_Wh (hb : b^3=2) (ht : t^2=b-1) (hw : w^2=D0 b t) :
    Wh b t w * Wh b t (-w) = 16 * h b t := by
  unfold Wh h
  unfold D0 at hw
  linear_combination (-4*b^2)*hw +
    (4*b^2 + 16*b + 16)*ht +
    (8*b - 8*t - 8)*hb

set_option maxHeartbeats 1000000 in
theorem norm_Wm (hb : b^3=2) (ht : t^2=b-1) (hw : w^2=D0 b t) :
    Wm b t w * Wm b t (-w) = 16 * (-b * m b t) := by
  unfold Wm m
  unfold D0 at hw
  linear_combination (-4*b^4*t^2 - 16*b^3*t^2 - 32*b^2*t^2 - 16*b^2*t - 32*b*t^2 - 32*b*t - 16*t^2 - 32*t - 16)*hw +
    (4*b^6 + 12*b^5 + 20*b^4 - 48*b^2 - 80*b + t*(-8*b^4 - 32*b^3 - 64*b^2 - 64*b - 32) - 64)*ht +
    (4*b^4 + 8*b^3 + b^2*(8 - 8*t) + b*(-16*t - 8) - 32)*hb

set_option maxHeartbeats 1000000 in
theorem norm_WB (hb : b^3=2) (ht : t^2=b-1) (hw : w^2=D0 b t) :
    WB b t w * WB b t (-w) = 16 * (-B b t) := by
  unfold WB B
  unfold D0 at hw
  linear_combination (-4*b^2*t^2)*hw +
    (8*b^4 + 4*b^3 - 8*b^2*t + 20*b^2 + 16*b + 16)*ht +
    (8*b^2 - 8*b*t - 8*t + 8)*hb

set_option maxHeartbeats 1000000 in
theorem norm_gamma7Num (hb : b^3=2) (ht : t^2=b-1) (hw : w^2=D0 b t) :
    gamma7Num b t w * gamma7Num b t (-w) = 4 * (-b^2-(1+b+b^2)*t) := by
  unfold gamma7Num
  unfold D0 at hw
  linear_combination (-b^4*t^2 - 4*b^3*t^2 - 2*b^3*t - 8*b^2*t^2 - 8*b^2*t - b^2 - 8*b*t^2 - 12*b*t - 4*b - 4*t^2 - 8*t - 4)*hw +
    (b^6 + 3*b^5 + 5*b^4 - 2*b^3 - 15*b^2 - 24*b + t*(-2*b^4 - 8*b^3 - 16*b^2 - 16*b - 8) - 12)*ht +
    (b^4 + 2*b^3 + 2*b^2 - 4*b - 2*t - 6)*hb

set_option maxHeartbeats 1000000 in
theorem norm2_gamma7Num (hb : b^3=2) (ht : t^2=b-1)  :
    (-b^2-(1+b+b^2)*t) * (-b^2-(1+b+b^2)*(-t)) = -(1-b+b^2) := by
  linear_combination (-b^4 - 2*b^3 - 3*b^2 - 2*b - 1)*ht +
    (-b^2 - 1)*hb

set_option maxHeartbeats 1000000 in
theorem norm_gamma9Num (hb : b^3=2) (ht : t^2=b-1) (hw : w^2=D0 b t) :
    gamma9Num b t w * gamma9Num b t (-w) = 4 * (2*b+b^2-(3+3*b+b^2)*t) := by
  unfold gamma9Num
  unfold D0 at hw
  linear_combination (-4*b^4 + 8*b^3*t - 4*b^3 - 4*b^2*t^2 + 4*b^2*t + 7*b^2 - 8*b*t + 4*b - 4)*hw +
    (4*b^4 + 12*b^3 - 8*b^2*t + 9*b^2 - 12*b + 4)*ht +
    (4*b^3 + b^2*(4 - 8*t) + b*(-4*t - 2) - 2*t + 2)*hb

set_option maxHeartbeats 1000000 in
theorem norm2_gamma9Num (hb : b^3=2) (ht : t^2=b-1)  :
    (2*b+b^2-(3+3*b+b^2)*t) * (2*b+b^2-(3+3*b+b^2)*(-t)) = -(1-b+b^2) := by
  linear_combination (-b^4 - 6*b^3 - 15*b^2 - 18*b - 9)*ht +
    (-b^2 - 4*b - 5)*hb

end FctCube8.Tower

end Bundled_TowerNorm

/- TowerFinite -/
section Bundled_TowerFinite

namespace FctCube8.Tower

abbrev FourBits := Bool × Bool × Bool × Bool
abbrev TwoBits := Bool × Bool

theorem fourBitsCard : Nat.card FourBits ≤ 16 := by
  rw [Nat.card_eq_fintype_card]
  simp [FourBits]
theorem twoBitsCard : Nat.card TwoBits ≤ 4 := by
  rw [Nat.card_eq_fintype_card]
  simp [TwoBits]

def primary2 (nine e p q v a c d f : Bool) : Prop :=
  f = false ∧ a=d ∧
  if nine then (e ^^ p ^^ v ^^ a) = false ∧ (e ^^ q ^^ v ^^ c) = false
  else e=q ∧ (e ^^ p ^^ a ^^ c) = false

def dual2 (i p q u v a c d f : Bool) : Prop :=
  a=false ∧ f=false ∧ p=q ∧ i=u ∧ i=v ∧ i=c ∧ i=d

theorem reduce6_masks (e i q u v : Bool) (h3 : q=false ∧ (e ^^ i ^^ v)=false)
    (hr : (e ^^ u ^^ v)=false) : q=false ∧ e=(i ^^ v) ∧ u=i := by
  revert e i q u v
  decide +kernel

theorem reduce_primary_masks (nine e p q v a c d f : Bool)
    (hr : d=false ∧ (e ^^ v ^^ c)=false) (h2 : primary2 nine e p q v a c d f) :
    e=(v ^^ c) ∧ p=(if nine then c else v) ∧ q=(if nine then false else v ^^ c) ∧
    a=false ∧ d=false ∧ f=false := by
  obtain ⟨rfl,h⟩ := hr
  obtain ⟨rfl,rfl,h2⟩ := h2
  revert nine e p q v c
  decide +kernel

theorem reduce_dual_masks (i p q u v a c d f : Bool) (h3 : a=false ∧ d=f)
    (h2 : dual2 i p q u v a c d f) :
    p=q ∧ i=false ∧ u=false ∧ v=false ∧ a=false ∧ c=false ∧ d=false ∧ f=false := by
  obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ := h2
  simp_all

variable {R : Type} [CommRing R]

def primaryClasses (nine : Bool) (b t w : R) (j : FourBits) : R :=
  let (i,u,v,c) := j
  class12 b t w (v ^^ c) i (if nine then c else v) (if nine then false else v ^^ c)
    u v false c false false

def dualClasses (b t w : R) (j : TwoBits) : R :=
  class12 b t w j.1 false j.2 j.2 false false false false false false

theorem reduce_primary {nine e i p q u v a c d f : Bool} {b t w x z : R}
    (he : x=class12 b t w e i p q u v a c d f * z^2)
    (hr : d=false ∧ (e ^^ v ^^ c)=false) (h2 : primary2 nine e p q v a c d f) :
    ∃ j : FourBits, ∃ z : R, x = primaryClasses nine b t w j * z^2 := by
  obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩ := reduce_primary_masks nine e p q v a c d f hr h2
  exact ⟨(i,u,v,c),z,he⟩

theorem reduce_dual {e i p q u v a c d f : Bool} {b t w x z : R}
    (he : x=class12 b t w e i p q u v a c d f * z^2)
    (h3 : a=false ∧ d=f) (h2 : dual2 i p q u v a c d f) :
    ∃ j : TwoBits, ∃ z : R, x = dualClasses b t w j * z^2 := by
  obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ := reduce_dual_masks i p q u v a c d f h3 h2
  exact ⟨(e,p),z,he⟩

end FctCube8.Tower

end Bundled_TowerFinite

/- FctTowerStrip -/
section Bundled_FctTowerStrip

namespace FctCube8.Tower

variable {K L : Type} [Field K] [Field L]

def Complete3 (b : K) : Prop :=
  ∀ x : K, Supported x → ∃ e i j k : Bool, ∃ z : K,
    x=(-1:K)^e.toNat*b^i.toNat*(1+b)^j.toNat*(b-1)^k.toNat*z^2

def Complete6 (b t : K) : Prop :=
  ∀ x : K, Supported x → ∃ e i p q u v k : Bool, ∃ z : K,
    x=class6 b t e i p q u v k*z^2

def Complete12 (b t w : K) : Prop :=
  ∀ x : K, Supported x → ∃ e i p q u v a c d j : Bool, ∃ z : K,
    x=class12 b t w e i p q u v a c d j*z^2

def NormFilter6 (b t : K) : Prop :=
  ∀ {e i p q u v k : Bool} {x y z : K}, z≠0 →
    class6 b t e i p q u v k*z^2=x^2-D0 b t*y^2 →
      q=false ∧ (e ^^ i ^^ v)=false

theorem bit_pair (x : K) (a b : Bool) :
    x^a.toNat*x^b.toNat=x^(a ^^ b).toNat*(x^(a && b).toNat)^2 := by
  cases a <;> cases b <;> simp [pow_two]

theorem minus_bit_pair (a b : Bool) :
    (-1:K)^a.toNat*(-1:K)^b.toNat=(-1:K)^(a ^^ b).toNat := by
  cases a <;> cases b <;> simp

namespace Quad

variable {f : K →+* L} (q : Quad f)

theorem norm_form {x : L} {n : K} (h : x*q.σ x=f n) :
    ∃ a b : K, n=a^2-q.d*b^2 := by
  obtain ⟨a,b,he⟩ := q.rep x
  refine ⟨a,b,f.injective ?_⟩
  rw [←h,he,map_add,map_mul,q.σf,q.σf,q.σr,map_sub,map_mul,map_pow,map_pow,←q.r_sq]
  ring

theorem strip [CharZero L] {x c : L} {z : K} (hx : x≠0) (hs : Supported x)
    (hc : Supported c) (he : x*q.σ x=c*q.σ c*(f z)^2) :
    ∃ a : K, Supported a ∧ ∃ w : L, x=c*f a*w^2 := by
  have hn : c*q.σ c≠0 := by
    intro hn
    rw [hn,zero_mul] at he
    exact mul_ne_zero hx ((map_ne_zero_iff q.σ q.σ.injective).mpr hx) he
  have hc0 := left_ne_zero_of_mul hn
  have he' : x/c*q.σ (x/c)=f z^2 := by
    rw [map_div₀,div_mul_div_comm,he,mul_div_cancel_left₀ _ hn]
  obtain ⟨a,ha,w,hw⟩ := q.square_norm_descent (div_ne_zero hx hc0) (hs.div hc) he'
  exact ⟨a,ha,w,by rw [mul_assoc]; exact (div_eq_iff hc0).mp hw |>.trans (mul_comm _ _)⟩

end Quad
end FctCube8.Tower

end Bundled_FctTowerStrip

/- FctTowerCuts -/
section Bundled_FctTowerCuts

namespace FctCube8.Tower

variable {K : Type} [Field K]

abbrev SixBits := Bool × Bool × Bool × Bool × Bool × Bool

def primaryKey (b t w : K) (j : FourBits) : K :=
  let (i,u,v,c) := j
  (-1:K)^(v ^^ c).toNat*b^i.toNat*(m b t)^u.toNat*(B b t)^v.toNat*(Wh b t w)^c.toNat

def dualKey (b t : K) (j : TwoBits) : K :=
  (-1:K)^j.1.toNat*(Q b t)^j.2.toNat

def primaryRes (b t w : K) (j : TwoBits) : K :=
  class12 b t w false false j.1 j.2 false false false false false false

def dualRes (b t w : K) (j : SixBits) : K :=
  let (i,p,u,v,c,d) := j
  class12 b t w false i p false u v false c d d

def PrimaryCut (b t w δ : K) : Prop :=
  ∀ {p q : Bool} {x y z : K}, (x≠0 ∨ y≠0) →
    z^2=primaryRes b t w (p,q)*x^4+(2*δ)*x^2*y^2+(2*δ^2/primaryRes b t w (p,q))*y^4 →
      p=false ∧ q=false

def DualCut (b t w δ : K) : Prop :=
  ∀ {i p u v c d : Bool} {x y z : K}, (x≠0 ∨ y≠0) →
    z^2=dualRes b t w (i,p,u,v,c,d)*x^4+((-4)*δ)*x^2*y^2+
      ((-4)*δ^2/dualRes b t w (i,p,u,v,c,d))*y^4 →
      i=false ∧ p=false ∧ u=false ∧ v=false ∧ c=false ∧ d=false

theorem primaryRes_mul (b t w : K) (s r : TwoBits) :
    ∃ j, ∃ z : K, primaryRes b t w s*primaryRes b t w r=primaryRes b t w j*z^2 := by
  obtain ⟨p,q⟩ := s
  obtain ⟨P',Q'⟩ := r
  refine ⟨(p ^^ P',q ^^ Q'),(P b t)^(p && P').toNat*(Q b t)^(q && Q').toNat,?_⟩
  simp only [primaryRes,class12,Bool.toNat_false,pow_zero,one_mul,mul_one]
  rw [mul_mul_mul_comm,bit_pair,bit_pair]
  ring

theorem dualRes_eq (b t w : K) (i p u v c d : Bool) :
    dualRes b t w (i,p,u,v,c,d)=b^i.toNat*(P b t)^p.toNat*(m b t)^u.toNat*
      (B b t)^v.toNat*(Wh b t w)^c.toNat*(Wm b t w*WB b t w)^d.toNat := by
  simp only [dualRes,class12,Bool.toNat_false,pow_zero,one_mul,mul_one,mul_pow,mul_assoc]

set_option maxHeartbeats 1200000 in
theorem dualRes_mul (b t w : K) (s r : SixBits) :
    ∃ j, ∃ z : K, dualRes b t w s*dualRes b t w r=dualRes b t w j*z^2 := by
  obtain ⟨i,p,u,v,c,d⟩ := s
  obtain ⟨I,P',U,V,C,D⟩ := r
  refine ⟨(i ^^ I,p ^^ P',u ^^ U,v ^^ V,c ^^ C,d ^^ D),
    b^(i && I).toNat*(P b t)^(p && P').toNat*(m b t)^(u && U).toNat*
    (B b t)^(v && V).toNat*(Wh b t w)^(c && C).toNat*(Wm b t w*WB b t w)^(d && D).toNat,?_⟩
  rw [dualRes_eq,dualRes_eq,dualRes_eq]
  calc
    _ = (b^i.toNat*b^I.toNat)*((P b t)^p.toNat*(P b t)^P'.toNat)*
      ((m b t)^u.toNat*(m b t)^U.toNat)*((B b t)^v.toNat*(B b t)^V.toNat)*
      ((Wh b t w)^c.toNat*(Wh b t w)^C.toNat)*
      ((Wm b t w*WB b t w)^d.toNat*(Wm b t w*WB b t w)^D.toNat) := by ring
    _ = _ := by rw [bit_pair,bit_pair,bit_pair,bit_pair,bit_pair,bit_pair]; ring

end FctCube8.Tower

end Bundled_FctTowerCuts

/- FctKummerResidual -/
section Bundled_FctKummerResidual

noncomputable section
namespace FctCube8.Kummer
open WeierstrassCurve WeierstrassCurve.Affine

variable {K : Type*} [Field K] {a b c : K}

def Soluble (a b c : K) : Prop :=
  ∃ x y z : K, (x≠0 ∨ y≠0) ∧ z^2=c*x^4+a*x^2*y^2+(b/c)*y^4

variable [DecidableEq K]

@[simp] theorem val_neg (P : (curve a b).Point) : val (-P)=val P := by
  cases P <;> rfl

theorem soluble_of_val (hb : b≠0) {P : (curve a b).Point} {z : K}
    (he : val P=c*z^2) : Soluble a b c := by
  have hn := val_ne_zero hb P
  rw [he] at hn
  obtain ⟨hc,hz2⟩ := mul_ne_zero_iff.mp hn
  have hz : z≠0 := fun h => hz2 (by rw [h,zero_pow (by decide)])
  cases P with
  | zero =>
    change 1=c*z^2 at he
    refine ⟨z,0,z,Or.inl hz,?_⟩
    simp only [zero_pow (by decide : 2≠0),zero_pow (by decide : 4≠0),mul_zero,add_zero]
    linear_combination z^2*he
  | some x y g =>
    rw [val_some] at he
    by_cases hx : x=0
    · rw [ite_eq_left hx] at he
      refine ⟨0,1,z,Or.inr one_ne_zero,?_⟩
      simp only [zero_pow (by decide : 2≠0),zero_pow (by decide : 4≠0),one_pow,
        mul_zero,mul_one,zero_add]
      exact (eq_div_iff hc).mpr ((mul_comm _ _).trans he.symm)
    rw [ite_eq_right hx] at he
    refine ⟨z,1,y/(c*z),Or.inl hz,?_⟩
    have h := eqn.mp g.1
    rw [he] at h
    field_simp
    linear_combination h

private theorem equal_of_difference {G H : Type*} [AddCommGroup G] [AddCommGroup H]
    (f : G →+ H) (x y : G) (h : f (x + -y)=0) : f x=f y := by
  rw [←sub_eq_add_neg,map_sub] at h
  exact sub_eq_zero.mp h

variable {I J : Type*}

theorem equal_in_fibre (hb : b≠0) (R : J → K)
    (join : ∀ j k, ∃ l, ∃ s : K, R j*R k=R l*s^2)
    (cut : ∀ j, Soluble a b (R j) → R j=1)
    {P Q : (curve a b).Point} {u v : K} {j k : J}
    (hp : val P=c*R j*u^2) (hq : val Q=c*R k*v^2) :
    alpha a hb P=alpha a hb Q := by
  have h := sc_add hb P (-Q)
  rw [←sc_mul] at h
  obtain ⟨t,ht⟩ := (sc_eq _ _).mp h
  change val (P + -Q)=val P*val (-Q)*t^2 at ht
  obtain ⟨l,s,hs⟩ := join j k
  have he : val (P + -Q)=R l*(c*u*v*t*s)^2 := by
    rw [ht,hp,val_neg,hq]
    linear_combination (c*u*v*t)^2*hs
  have hc := cut l (soluble_of_val hb he)
  rw [hc,one_mul] at he
  exact equal_of_difference (H:=Additive (classes K)) (alpha a hb) P Q
    ((alpha_eq_zero_iff hb _).mpr ⟨_,he⟩)

theorem residual_range_bound [Finite I] (a : K) (hb : b≠0) (C : I → K) (R : J → K)
    (cover : ∀ P : (curve a b).Point, ∃ i j, ∃ z : K, val P=C i*R j*z^2)
    (join : ∀ j k, ∃ l, ∃ s : K, R j*R k=R l*s^2)
    (cut : ∀ j, Soluble a b (R j) → R j=1) :
    Finite (image a hb) ∧ Nat.card (image a hb) ≤ Nat.card I := by
  classical
  let tag (i : I) (P : (curve a b).Point) := ∃ j, ∃ z : K, val P=C i*R j*z^2
  have h (i : I) : ∃ x : K, ∀ P : (curve a b).Point, tag i P → ∃ z : K, val P=x*z^2 := by
    by_cases ht : ∃ Q, tag i Q
    · obtain ⟨Q,k,v,hq⟩ := ht
      refine ⟨val Q,?_⟩
      rintro P ⟨j,u,hp⟩
      exact (alpha_eq_iff hb P Q).mp (equal_in_fibre hb R join cut hp hq)
    exact ⟨1,fun P hp => (ht ⟨P,hp⟩).elim⟩
  apply range_bound a hb (fun i => (h i).choose)
  intro P
  obtain ⟨i,hi⟩ := cover P
  exact ⟨i,(h i).choose_spec P hi⟩

end FctCube8.Kummer

end
end Bundled_FctKummerResidual

/- TowerUnit -/
section Bundled_TowerUnit

namespace FctCube8.Tower
variable {K : Type} [Field K]
variable {x y z b t w : K}

theorem away_one : AwayUnit (1:K) := fun A _ _ => map_one A.valuation
theorem away_two : AwayUnit (2:K) := fun _ h _ => h
theorem away_three : AwayUnit (3:K) := fun _ _ h => h

theorem AwayUnit.neg (hx : AwayUnit x) : AwayUnit (-x) := by
  intro A h2 h3
  rw [A.valuation.map_neg,hx A h2 h3]

theorem AwayUnit.mul (hx : AwayUnit x) (hy : AwayUnit y) : AwayUnit (x*y) := by
  intro A h2 h3
  rw [map_mul,hx A h2 h3,hy A h2 h3,one_mul]

theorem AwayUnit.div (hx : AwayUnit x) (hy : AwayUnit y) : AwayUnit (x/y) := by
  intro A h2 h3
  rw [map_div₀,hx A h2 h3,hy A h2 h3,div_one]

theorem AwayUnit.pow (hx : AwayUnit x) (n : ℕ) : AwayUnit (x^n) := by
  intro A h2 h3
  rw [map_pow,hx A h2 h3,one_pow]

theorem AwayUnit.mem (hx : AwayUnit x) {A : ValuationSubring K}
    (h2 : A.valuation 2 = 1) (h3 : A.valuation 3 = 1) : x ∈ A :=
  (A.valuation_le_one_iff x).mp (hx A h2 h3).le

theorem AwayUnit.of_pow {n : ℕ} (hx : AwayUnit (x^n)) (hn : n ≠ 0) : AwayUnit x := by
  intro A h2 h3
  have h := hx A h2 h3
  rw [map_pow] at h
  rcases lt_trichotomy (A.valuation x) 1 with hl|hl|hl
  · exact ((pow_lt_one₀ zero_le hl hn).ne h).elim
  · exact hl
  · exact ((one_lt_pow₀ hl hn).ne h.symm).elim

theorem away_of_factor (he : x*y=z) (hz : AwayUnit z)
    (h : ∀ A : ValuationSubring K, A.valuation 2 = 1 → A.valuation 3 = 1 → x ∈ A ∧ y ∈ A) :
    AwayUnit x := by
  intro A h2 h3
  obtain ⟨h1,h2'⟩ := h A h2 h3
  have hx := (A.valuation_le_one_iff x).mpr h1
  have hy := (A.valuation_le_one_iff y).mpr h2'
  have hu : A.valuation x * A.valuation y = 1 := by rw [←map_mul,he,hz A h2 h3]
  exact le_antisymm hx (hu ▸ (mul_le_of_le_one_right zero_le hy : A.valuation x * A.valuation y ≤ A.valuation x))

theorem away_b (hb : b^3=2) : AwayUnit b :=
  AwayUnit.of_pow (x:=b) (n:=3) (by rw [hb]; exact away_two) (by decide)

theorem away_eta (hb : b^3=2) : AwayUnit (b-1) := by
  apply away_of_factor (show (b-1)*(1+b+b^2) = 1 by linear_combination hb) away_one
  intro A h2 h3
  have hb' := (away_b hb).mem h2 h3
  constructor <;>
    repeat' first
     | assumption
     | exact one_mem _
     | exact ofNat_mem _ _
     | apply add_mem
     | apply sub_mem
     | apply mul_mem
     | apply neg_mem
     | apply pow_mem

theorem away_pi (hb : b^3=2) : AwayUnit (1+b) := by
  apply away_of_factor (show (1+b)*(1-b+b^2) = 3 by linear_combination hb) away_three
  intro A h2 h3
  have hb' := (away_b hb).mem h2 h3
  constructor <;>
    repeat' first
     | assumption
     | exact one_mem _
     | exact ofNat_mem _ _
     | apply add_mem
     | apply sub_mem
     | apply mul_mem
     | apply neg_mem
     | apply pow_mem

theorem away_pi' (hb : b^3=2) : AwayUnit (1-b+b^2) := by
  apply away_of_factor (show (1-b+b^2)*(1+b) = 3 by linear_combination hb) away_three
  intro A h2 h3
  have hb' := (away_b hb).mem h2 h3
  constructor <;>
    repeat' first
     | assumption
     | exact one_mem _
     | exact ofNat_mem _ _
     | apply add_mem
     | apply sub_mem
     | apply mul_mem
     | apply neg_mem
     | apply pow_mem

theorem away_t (hb : b^3=2) (ht : t^2=b-1) : AwayUnit t :=
  AwayUnit.of_pow (x:=t) (n:=2) (by rw [ht]; exact away_eta hb) (by decide)

theorem away_P (hb : b^3=2) (ht : t^2=b-1) : AwayUnit (P b t) := by
  apply away_of_factor (norm_PQ hb ht) (away_pi hb)
  intro A h2 h3
  have hb' := (away_b hb).mem h2 h3
  have ht' := (away_t hb ht).mem h2 h3
  unfold P Q
  constructor <;>
    repeat' first
     | assumption
     | exact one_mem _
     | exact ofNat_mem _ _
     | apply add_mem
     | apply sub_mem
     | apply mul_mem
     | apply neg_mem
     | apply pow_mem

theorem away_Q (hb : b^3=2) (ht : t^2=b-1) : AwayUnit (Q b t) := by
  apply away_of_factor ((mul_comm _ _).trans (norm_PQ hb ht)) (away_pi hb)
  intro A h2 h3
  have hb' := (away_b hb).mem h2 h3
  have ht' := (away_t hb ht).mem h2 h3
  unfold P Q
  constructor <;>
    repeat' first
     | assumption
     | exact one_mem _
     | exact ofNat_mem _ _
     | apply add_mem
     | apply sub_mem
     | apply mul_mem
     | apply neg_mem
     | apply pow_mem

theorem away_m (hb : b^3=2) (ht : t^2=b-1) : AwayUnit (m b t) := by
  apply away_of_factor (norm_m hb ht) away_one.neg
  intro A h2 h3
  have hb' := (away_b hb).mem h2 h3
  have ht' := (away_t hb ht).mem h2 h3
  unfold m
  constructor <;>
    repeat' first
     | assumption
     | exact one_mem _
     | exact ofNat_mem _ _
     | apply add_mem
     | apply sub_mem
     | apply mul_mem
     | apply neg_mem
     | apply pow_mem

theorem away_B (hb : b^3=2) (ht : t^2=b-1) : AwayUnit (B b t) := by
  apply away_of_factor (norm_B hb ht) (away_b hb)
  intro A h2 h3
  have hb' := (away_b hb).mem h2 h3
  have ht' := (away_t hb ht).mem h2 h3
  unfold B
  constructor <;>
    repeat' first
     | assumption
     | exact one_mem _
     | exact ofNat_mem _ _
     | apply add_mem
     | apply sub_mem
     | apply mul_mem
     | apply neg_mem
     | apply pow_mem

theorem away_h (hb : b^3=2) (ht : t^2=b-1) : AwayUnit (h b t) := by
  apply away_of_factor (norm_h hb ht) (away_eta hb)
  intro A h2 h3
  have hb' := (away_b hb).mem h2 h3
  have ht' := (away_t hb ht).mem h2 h3
  unfold h
  constructor <;>
    repeat' first
     | assumption
     | exact one_mem _
     | exact ofNat_mem _ _
     | apply add_mem
     | apply sub_mem
     | apply mul_mem
     | apply neg_mem
     | apply pow_mem

theorem away_D0 (hb : b^3=2) (ht : t^2=b-1) : AwayUnit (D0 b t) := by
  rw [D0_eq hb ht]
  exact (((away_b hb).mul (away_P hb ht)).mul (away_m hb ht)).mul (away_h hb ht)

theorem away_w (hb : b^3=2) (ht : t^2=b-1) (hw : w^2=D0 b t) : AwayUnit w :=
  AwayUnit.of_pow (x:=w) (n:=2) (by rw [hw]; exact away_D0 hb ht) (by decide)

theorem away_16 : AwayUnit (16:K) := by
  rw [show (16:K)=(2:K)^4 by ring]
  exact away_two.pow 4

theorem away_WP (hb : b^3=2) (ht : t^2=b-1) (hw : w^2=D0 b t) : AwayUnit (WP b t w) := by
  apply away_of_factor (norm_WP hb ht hw) (away_16.mul (away_P hb ht))
  intro A h2 h3
  have hb' := (away_b hb).mem h2 h3
  have ht' := (away_t hb ht).mem h2 h3
  have hw' := (away_w hb ht hw).mem h2 h3
  unfold WP
  constructor <;>
    repeat' first
     | assumption
     | exact one_mem _
     | exact ofNat_mem _ _
     | apply add_mem
     | apply sub_mem
     | apply mul_mem
     | apply neg_mem
     | apply pow_mem

theorem away_Wh (hb : b^3=2) (ht : t^2=b-1) (hw : w^2=D0 b t) : AwayUnit (Wh b t w) := by
  apply away_of_factor (norm_Wh hb ht hw) (away_16.mul (away_h hb ht))
  intro A h2 h3
  have hb' := (away_b hb).mem h2 h3
  have ht' := (away_t hb ht).mem h2 h3
  have hw' := (away_w hb ht hw).mem h2 h3
  unfold Wh
  constructor <;>
    repeat' first
     | assumption
     | exact one_mem _
     | exact ofNat_mem _ _
     | apply add_mem
     | apply sub_mem
     | apply mul_mem
     | apply neg_mem
     | apply pow_mem

theorem away_Wm (hb : b^3=2) (ht : t^2=b-1) (hw : w^2=D0 b t) : AwayUnit (Wm b t w) := by
  apply away_of_factor (norm_Wm hb ht hw) (away_16.mul ((away_b hb).neg.mul (away_m hb ht)))
  intro A h2 h3
  have hb' := (away_b hb).mem h2 h3
  have ht' := (away_t hb ht).mem h2 h3
  have hw' := (away_w hb ht hw).mem h2 h3
  unfold Wm
  constructor <;>
    repeat' first
     | assumption
     | exact one_mem _
     | exact ofNat_mem _ _
     | apply add_mem
     | apply sub_mem
     | apply mul_mem
     | apply neg_mem
     | apply pow_mem

theorem away_WB (hb : b^3=2) (ht : t^2=b-1) (hw : w^2=D0 b t) : AwayUnit (WB b t w) := by
  apply away_of_factor (norm_WB hb ht hw) (away_16.mul (away_B hb ht).neg)
  intro A h2 h3
  have hb' := (away_b hb).mem h2 h3
  have ht' := (away_t hb ht).mem h2 h3
  have hw' := (away_w hb ht hw).mem h2 h3
  unfold WB
  constructor <;>
    repeat' first
     | assumption
     | exact one_mem _
     | exact ofNat_mem _ _
     | apply add_mem
     | apply sub_mem
     | apply mul_mem
     | apply neg_mem
     | apply pow_mem
end FctCube8.Tower

end Bundled_TowerUnit

/- TowerGamma -/
section Bundled_TowerGamma

namespace FctCube8.Tower
variable {K : Type} [Field K] {b t w : K}

theorem away_gamma7 (hb : b^3=2) (ht : t^2=b-1) (hw : w^2=D0 b t) :
    AwayUnit (gamma7 b t w) := by
  have h6 : AwayUnit (-b^2-(1+b+b^2)*t) := by
    apply away_of_factor (norm2_gamma7Num hb ht) (away_pi' hb).neg
    intro A h2 h3
    have hb' := (away_b hb).mem h2 h3
    have ht' := (away_t hb ht).mem h2 h3
    constructor <;>
      repeat' first
       | assumption
       | exact one_mem _
       | exact ofNat_mem _ _
       | apply add_mem
       | apply sub_mem
       | apply mul_mem
       | apply neg_mem
       | apply pow_mem
  have h4 : AwayUnit (4:K) := by rw [show (4:K)=(2:K)^2 by ring]; exact away_two.pow 2
  unfold gamma7
  apply AwayUnit.div _ away_two
  apply away_of_factor (norm_gamma7Num hb ht hw) (h4.mul h6)
  intro A h2 h3
  have hb' := (away_b hb).mem h2 h3
  have ht' := (away_t hb ht).mem h2 h3
  have hw' := (away_w hb ht hw).mem h2 h3
  unfold gamma7Num
  constructor <;>
    repeat' first
     | assumption
     | exact one_mem _
     | exact ofNat_mem _ _
     | apply add_mem
     | apply sub_mem
     | apply mul_mem
     | apply neg_mem
     | apply pow_mem

theorem away_gamma9 (hb : b^3=2) (ht : t^2=b-1) (hw : w^2=D0 b t) :
    AwayUnit (gamma9 b t w) := by
  have h6 : AwayUnit (2*b+b^2-(3+3*b+b^2)*t) := by
    apply away_of_factor (norm2_gamma9Num hb ht) (away_pi' hb).neg
    intro A h2 h3
    have hb' := (away_b hb).mem h2 h3
    have ht' := (away_t hb ht).mem h2 h3
    constructor <;>
      repeat' first
       | assumption
       | exact one_mem _
       | exact ofNat_mem _ _
       | apply add_mem
       | apply sub_mem
       | apply mul_mem
       | apply neg_mem
       | apply pow_mem
  have h4 : AwayUnit (4:K) := by rw [show (4:K)=(2:K)^2 by ring]; exact away_two.pow 2
  unfold gamma9
  apply AwayUnit.div _ away_two
  apply away_of_factor (norm_gamma9Num hb ht hw) (h4.mul h6)
  intro A h2 h3
  have hb' := (away_b hb).mem h2 h3
  have ht' := (away_t hb ht).mem h2 h3
  have hw' := (away_w hb ht hw).mem h2 h3
  unfold gamma9Num
  constructor <;>
    repeat' first
     | assumption
     | exact one_mem _
     | exact ofNat_mem _ _
     | apply add_mem
     | apply sub_mem
     | apply mul_mem
     | apply neg_mem
     | apply pow_mem

theorem primary_supported {δ x y : K} (hδ : AwayUnit δ)
    (he : y^2=x^3+2*δ*x^2+2*δ^2*x) : Supported x := by
  apply elliptic_x (a:=2*δ) (fun A h2 h3 => (away_two.mul hδ A h2 h3).le)
    (away_two.mul (hδ.pow 2)) (y:=y)
  linear_combination he

theorem dual_supported {δ x y : K} (hδ : AwayUnit δ)
    (he : y^2=x^3+(-4)*δ*x^2+(-4)*δ^2*x) : Supported x := by
  have h4 : AwayUnit (-4:K) := by
    rw [show (-4:K) = -((2:K)^2) by ring]
    exact (away_two.pow 2).neg
  apply elliptic_x (a:=(-4)*δ) (fun A h2 h3 => (h4.mul hδ A h2 h3).le)
    (h4.mul (hδ.pow 2)) (y:=y)
  linear_combination he
end FctCube8.Tower

end Bundled_TowerGamma

/- FctTowerProjection -/
section Bundled_FctTowerProjection

noncomputable section
namespace FctCube8.Tower
open Kummer WeierstrassCurve WeierstrassCurve.Affine

variable {K : Type} [Field K] {b t w δ : K}

def ThreeMask (b t w δ : K) : Prop :=
  ∀ {e i p q u v a c d j : Bool} {x y z A : K}, (A=2 ∨ A= -4) → x≠0 →
    x=class12 b t w e i p q u v a c d j*z^2 → y^2=x*(x^2+A*δ*x+A*δ^2) →
      a=false ∧ d=j

def SignMask (b t w δ : K) : Prop :=
  ∀ {e i p q u v a c d j : Bool} {x y z : K}, x≠0 →
    y^2=x*(x^2+2*δ*x+2*δ^2) → x=class12 b t w e i p q u v a c d j*z^2 →
      d=false ∧ (e ^^ v ^^ c)=false

private theorem parity_bit : ∀ e v c : Bool, (e ^^ v ^^ c)=false → e=(v ^^ c) := by
  decide +kernel

variable [DecidableEq K]

theorem primary_cover (hb : b^3=2) (hδ : AwayUnit δ) (hs : Complete12 b t w)
    (h3 : ThreeMask b t w δ) (hr : SignMask b t w δ)
    (G : (curve (2*δ) (2*δ^2)).Point) :
    ∃ i j, ∃ z : K, val G=primaryKey b t w i*primaryRes b t w j*z^2 := by
  cases G with
  | zero =>
    refine ⟨(false,false,false,false),(false,false),1,?_⟩
    simp [←Point.zero_def,primaryKey,primaryRes,class12]
  | some x y g =>
    rw [val_some]
    by_cases hx : x=0
    · rw [ite_eq_left hx]
      refine ⟨(true,false,false,false),(false,false),b*δ,?_⟩
      simp [primaryKey,primaryRes,class12]
      linear_combination -δ^2*hb
    rw [ite_eq_right hx]
    have he := eqn.mp g.1
    have h' : y^2=x*(x^2+2*δ*x+2*δ^2) := by linear_combination he
    obtain ⟨e,i,p,q,u,v,a,c,d,j,z,hz⟩ := hs x (primary_supported hδ he)
    have hA := h3 (Or.inl rfl) hx hz h'
    have hB := hr hx h' hz
    have hE := parity_bit e v c hB.2
    rw [hE,hA.1,←hA.2,hB.1] at hz
    refine ⟨(i,u,v,c),(p,q),z,?_⟩
    rw [hz]
    simp only [primaryKey,primaryRes,class12,Bool.toNat_false,pow_zero,mul_one,one_mul]
    ring

theorem dual_cover (hδ : AwayUnit δ) (hs : Complete12 b t w) (h3 : ThreeMask b t w δ)
    (G : (curve ((-4)*δ) ((-4)*δ^2)).Point) :
    ∃ i j, ∃ z : K, val G=dualKey b t i*dualRes b t w j*z^2 := by
  cases G with
  | zero =>
    refine ⟨(false,false),(false,false,false,false,false,false),1,?_⟩
    simp [←Point.zero_def,dualKey,dualRes,class12]
  | some x y g =>
    rw [val_some]
    by_cases hx : x=0
    · rw [ite_eq_left hx]
      refine ⟨(true,false),(false,false,false,false,false,false),2*δ,?_⟩
      simp [dualKey,dualRes,class12]
      ring
    rw [ite_eq_right hx]
    have he := eqn.mp g.1
    have h' : y^2=x*(x^2+(-4)*δ*x+(-4)*δ^2) := by linear_combination he
    obtain ⟨e,i,p,q,u,v,a,c,d,j,z,hz⟩ := hs x (dual_supported hδ he)
    have hA := h3 (Or.inr rfl) hx hz h'
    rw [hA.1,←hA.2] at hz
    refine ⟨(e,q),(i,p,u,v,c,d),z,?_⟩
    rw [hz]
    simp only [dualKey,dualRes,class12,Bool.toNat_false,pow_zero,mul_one,one_mul]
    ring

theorem primary_range (hb : b^3=2) (hδ : AwayUnit δ) (hs : Complete12 b t w)
    (h3 : ThreeMask b t w δ) (hr : SignMask b t w δ) (hc : PrimaryCut b t w δ)
    (h2 : 2*δ^2≠0) :
    Finite (Kummer.image (2*δ) h2) ∧ Nat.card (Kummer.image (2*δ) h2) ≤ 16 := by
  have cut : ∀ j, Soluble (2*δ) (2*δ^2) (primaryRes b t w j) → primaryRes b t w j=1 := by
    rintro ⟨p,q⟩ ⟨x,y,z,hn,he⟩
    obtain ⟨rfl,rfl⟩ := hc (p:=p) (q:=q) hn he
    simp [primaryRes,class12]
  obtain ⟨hf,h⟩ := residual_range_bound (2*δ) h2 _ _ (primary_cover hb hδ hs h3 hr)
    (primaryRes_mul b t w) cut
  exact ⟨hf,h.trans fourBitsCard⟩

theorem dual_range (hδ : AwayUnit δ) (hs : Complete12 b t w)
    (h3 : ThreeMask b t w δ) (hc : DualCut b t w δ) (h4 : (-4)*δ^2≠0) :
    Finite (Kummer.image ((-4)*δ) h4) ∧ Nat.card (Kummer.image ((-4)*δ) h4) ≤ 4 := by
  have cut : ∀ j, Soluble ((-4)*δ) ((-4)*δ^2) (dualRes b t w j) → dualRes b t w j=1 := by
    rintro ⟨i,p,u,v,c,d⟩ ⟨x,y,z,hn,he⟩
    obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩ := hc (i:=i) (p:=p) (u:=u) (v:=v) (c:=c) (d:=d) hn he
    simp [dualRes,class12]
  obtain ⟨hf,h⟩ := residual_range_bound ((-4)*δ) h4 _ _ (dual_cover hδ hs h3)
    (dualRes_mul b t w) cut
  exact ⟨hf,h.trans twoBitsCard⟩

end FctCube8.Tower

end
end Bundled_FctTowerProjection

/- C5GeneralRank -/
section Bundled_C5GeneralRank

noncomputable section
namespace FctCube8.C5
open WeierstrassCurve WeierstrassCurve.Affine Height Module
open FctCube8.QuarticReduce FctCube8.QuarticDescent

variable {K : Type*} [Field K] [CharZero K] [DecidableEq K]
  [AdmissibleAbsValues K] [Northcott (logHeight₁ (K:=K))]

theorem rank_bound_quartic_twist (σ : K →+* ℝ) (δ : K) (hδ0 : δ≠0)
    (Pmax Qmax : ℕ)
    (h2 : (2:K)*δ^2≠0) (h4 : (-4:K)*δ^2≠0)
    (hprimal : Finite (Kummer.image (2*δ) h2) ∧ Nat.card (Kummer.image (2*δ) h2) ≤ Pmax)
    (hdual : Finite (Kummer.image ((-4)*δ) h4) ∧ Nat.card (Kummer.image ((-4)*δ) h4) ≤ Qmax) :
    Module.Finite ℤ (E7.curve δ).Point ∧
      4*2^(finrank ℤ (E7.curve δ).Point) ≤ Pmax*Qmax := by
  let a : K := 2*δ
  let B : K := 2*δ^2
  let c : K := -2*a
  let d : K := a^2-4*B
  have hc' : c=(-4)*δ := by dsimp [c,a]; ring
  have hd' : d=(-4)*δ^2 := by dsimp [d,a,B]; ring
  have hB : B≠0 := mul_ne_zero (by norm_num) (pow_ne_zero _ hδ0)
  have hd : d≠0 := by rw [hd']; exact mul_ne_zero (by norm_num) (pow_ne_zero _ hδ0)
  letI : (Kummer.curve a B).IsElliptic := E7.elliptic hδ0
  letI : (Kummer.curve c d).IsElliptic := by
    constructor
    apply isUnit_iff_ne_zero.mpr
    have hdisc : (Kummer.curve c d).Δ=(8192:K)*δ^6 := by
      simp only [Kummer.curve,WeierstrassCurve.Δ,b₂,b₄,b₆,b₈,hc',hd']
      ring
    rw [hdisc]
    exact mul_ne_zero (by norm_num) (pow_ne_zero _ hδ0)
  have hp1 : (1:K)≠0 := one_ne_zero
  have hpc : c*(1:K)^2 = -2*a := by simp [c]
  have hpd : d*(1:K)^4 = a^2-4*B := by simp [d]
  have hq2 : (2:K)≠0 := by norm_num
  have hqa : a*(2:K)^2 = -2*c := by dsimp [c]; ring
  have hqB : B*(2:K)^4 = c^2-4*d := by dsimp [c,d]; ring
  obtain ⟨p,hp⟩ := Kummer.graph_addHom hp1 hpc hpd
    (fun h₁ h₂ h₃ => Kummer.maps_add hp1 hB hpc hpd h₁ h₂ h₃)
  obtain ⟨q,hq⟩ := Kummer.graph_addHom hq2 hqa hqB
    (fun h₁ h₂ h₃ => Kummer.maps_add hq2 hd hqa hqB h₁ h₂ h₃)
  have qi : Finite (Kummer.image c hd) ∧ Nat.card (Kummer.image c hd) ≤ Qmax := by
    simpa only [hc',hd'] using hdual
  have pi : Finite (Kummer.image a hB) ∧ Nat.card (Kummer.image a hB) ≤ Pmax := hprimal
  obtain ⟨hpfin,hpi⟩ := Kummer.graph_range_cover hp1 hpc hpd hB hd p hp qi.1
  obtain ⟨hqfin,hqi⟩ := Kummer.graph_range_cover hq2 hqa hqB hd hB q hq pi.1
  have htor := Kummer.card_maps_ker q hq
  have no_quad (x : K) : x^2+a*x+B≠0 := by
    intro h
    have h0 := congrArg σ h
    have hn : σ δ≠0 := fun hz => hδ0 (σ.injective (hz.trans (map_zero σ).symm))
    dsimp [a,B] at h0
    simp only [map_add,map_zero,map_mul,map_pow,map_ofNat] at h0
    nlinarith [sq_nonneg (σ x + σ δ),pow_pos (abs_pos.mpr hn) 2, sq_abs (σ δ)]
  have hdisj := Kummer.range_inf_ker_eq_bot no_quad p q hp hq
  have hcomp : q.comp p=nsmulAddMonoidHom 2 := by
    ext x
    change q (p x) = 2 • x
    rw [two_nsmul]
    exact Kummer.Maps.comp_double (hp x) (hq (p x))

  have hi := MW.finite_index_comp p q hpfin hqfin
  rw [hcomp] at hi
  have hrank := MW.e7_index_eq σ hδ0 hi
  have hrel : p.range.relIndex (p.range ⊔ q.ker) = 2 := by
    rw [AddSubgroup.relIndex_sup_left,←AddSubgroup.inf_relIndex_right,hdisj,
      AddSubgroup.relIndex_bot_left,htor]
  have hprod := AddSubgroup.relIndex_mul_index (show p.range ≤ p.range ⊔ q.ker from le_sup_left)
  rw [hrel] at hprod
  have hmul : 2*(q.comp p).range.index=p.range.index*q.range.index := by
    rw [AddMonoidHom.range_comp,AddSubgroup.index_map,←mul_assoc,hprod]
  rw [hcomp] at hmul
  have hmul' : 2*(nsmulAddMonoidHom (α:=(E7.curve δ).Point) 2).range.index =
      p.range.index*q.range.index := hmul
  letI : (E7.curve δ).IsElliptic := E7.elliptic hδ0
  refine ⟨MW.finite_of_finite_doubling (E7.curve δ) hi,?_⟩
  calc
    _ = 2*(nsmulAddMonoidHom (α:=(E7.curve δ).Point) 2).range.index := by
      rw [hrank]
      ring
    _ = p.range.index*q.range.index := hmul'
    _ ≤ Pmax*Qmax := by
      rw [Nat.mul_comm Pmax]
      exact Nat.mul_le_mul (hpi.trans qi.2) (hqi.trans pi.2)

end FctCube8.C5

end
end Bundled_C5GeneralRank

/- FctTowerRank -/
section Bundled_FctTowerRank

namespace FctCube8.Tower
open WeierstrassCurve WeierstrassCurve.Affine Height Module

variable {K : Type} [Field K] [CharZero K] {b t w δ : K}

theorem AwayUnit.nonzero (h : AwayUnit δ) : δ≠0 := by
  let A : ValuationSubring K := ⊤
  have htop (u : K) (hu : u≠0) : A.valuation u=1 := by
    apply le_antisymm ((A.valuation_le_one_iff u).mpr (by trivial))
    have hh : A.valuation u⁻¹ ≤ 1 := (A.valuation_le_one_iff _).mpr (by trivial)
    calc
      _ = A.valuation u*A.valuation u⁻¹ := by rw [←map_mul,mul_inv_cancel₀ hu,map_one]
      _ ≤ _ := mul_le_of_le_one_right zero_le hh
  have hn := h A (htop _ (by norm_num)) (htop _ (by norm_num))
  intro e
  rw [e,map_zero] at hn
  exact zero_ne_one hn

variable [DecidableEq K] [AdmissibleAbsValues K] [Northcott (logHeight₁ (K:=K))]

theorem rank_of_cuts (σ : K →+* ℝ) (hb : b^3=2) (hδ : AwayUnit δ) (hs : Complete12 b t w)
    (h3 : ThreeMask b t w δ) (hr : SignMask b t w δ) (hp : PrimaryCut b t w δ)
    (hq : DualCut b t w δ) :
    Module.Finite ℤ (C5.E7.curve δ).Point ∧ finrank ℤ (C5.E7.curve δ).Point ≤ 4 ∧
    (nsmulAddMonoidHom (α:=(C5.E7.curve δ).Point) 2).range.FiniteIndex ∧
    (nsmulAddMonoidHom (α:=(C5.E7.curve δ).Point) 2).range.index ≤ 32 := by
  have hn := hδ.nonzero
  have h2 : (2:K)*δ^2≠0 := mul_ne_zero (by norm_num) (pow_ne_zero _ hn)
  have h4 : (-4:K)*δ^2≠0 := mul_ne_zero (by norm_num) (pow_ne_zero _ hn)
  obtain ⟨hfg,hcard⟩ := C5.rank_bound_quartic_twist σ δ hn 16 4 h2 h4
    (primary_range hb hδ hs h3 hr hp h2) (dual_range hδ hs h3 hq h4)
  have hbound : finrank ℤ (C5.E7.curve δ).Point ≤ 4 := by
    by_contra! h
    have hu := Nat.pow_le_pow_right (by decide : 0 < 2) h
    omega
  have : (C5.E7.curve δ).IsElliptic := C5.E7.elliptic hn
  have := finite_torsion (W:=C5.E7.curve δ)
  have hi := MW.index_nsmul (C5.E7.curve δ).Point (by decide : 2≠0)
  rw [MW.two_kernel_card σ hn] at hi
  refine ⟨hfg,hbound,⟨?_⟩,?_⟩
  · rw [hi]
    exact mul_ne_zero (pow_ne_zero _ (by decide)) (by decide)
  · rw [hi]
    omega

end FctCube8.Tower

end Bundled_FctTowerRank

/- FctTowerEmbed -/
section Bundled_FctTowerEmbed

noncomputable section
namespace FctCube8.Tower.Quad

variable {K L M : Type} [Field K] [Field L] [Field M] [CharZero L]
    {f : K →+* L} (q : Quad f)

theorem rep_unique (hr : q.r≠0) {a b c d : K}
    (he : f a+f b*q.r=f c+f d*q.r) : a=c ∧ b=d := by
  have he' := congrArg q.σ he
  rw [map_add,map_add,map_mul,map_mul,q.σf,q.σf,q.σf,q.σf,q.σr] at he'
  constructor
  · apply f.injective
    linear_combination (he+he')/2
  · apply f.injective
    apply mul_right_cancel₀ hr
    linear_combination (he-he')/2

theorem extend_embedding (σ : K →+* M) (z : M) (hz : z^2=σ q.d) (hn : z≠0) :
    ∃ g : L →+* M, (∀ a, g (f a)=σ a) ∧ g q.r=z := by
  have hr : q.r≠0 := by
    intro he
    have hd : q.d=0 := f.injective (by rw [← q.r_sq,he,map_zero,zero_pow (by decide)])
    exact (pow_ne_zero 2 hn) (by rw [hz,hd,map_zero])
  let G : L → M := fun u => σ (q.rep u).choose+σ (q.rep u).choose_spec.choose*z
  have hG (a b : K) : G (f a+f b*q.r)=σ a+σ b*z := by
    let h := q.rep (f a+f b*q.r)
    obtain ⟨ha,hb⟩ := q.rep_unique hr h.choose_spec.choose_spec.symm
    unfold G
    rw [hb,ha]
  have hbase (a : K) : G (f a)=σ a := by
    simpa only [map_zero,zero_mul,add_zero] using hG a 0
  have hone : G 1=1 := by simpa only [map_one] using hbase 1
  have hzero : G 0=0 := by simpa only [map_zero] using hbase 0
  have hadd (u v : L) : G (u+v)=G u+G v := by
    obtain ⟨a,b,rfl⟩ := q.rep u
    obtain ⟨c,d,rfl⟩ := q.rep v
    have h : (f a+f b*q.r)+(f c+f d*q.r)=f (a+c)+f (b+d)*q.r := by
      rw [map_add,map_add]
      ring
    rw [h,hG,hG,hG,map_add,map_add]
    ring
  have hmul (u v : L) : G (u*v)=G u*G v := by
    obtain ⟨a,b,rfl⟩ := q.rep u
    obtain ⟨c,d,rfl⟩ := q.rep v
    have h : (f a+f b*q.r)*(f c+f d*q.r)=f (a*c+b*d*q.d)+f (a*d+b*c)*q.r := by
      simp only [map_add,map_mul,←q.r_sq]
      ring
    rw [h,hG,hG,hG]
    simp only [map_add,map_mul,←hz]
    ring
  refine ⟨{toFun:=G, map_zero':=hzero, map_one':=hone, map_add':=hadd, map_mul':=hmul},hbase,?_⟩
  change G q.r=z
  simpa only [map_one,map_zero,one_mul,zero_add] using hG 0 1

end FctCube8.Tower.Quad

end
end Bundled_FctTowerEmbed

/- FctTowerBounds -/
section Bundled_FctTowerBounds

namespace FctCube8.Tower

def Box (x l h : ℝ) : Prop := l ≤ x ∧ x ≤ h

theorem Box.mul {x l u y m v : ℝ} (hx : Box x l u) (hy : Box y m v)
    (hl : 0≤l) (hm : 0≤m) : Box (x*y) (l*m) (u*v) :=
  ⟨mul_le_mul hx.1 hy.1 hm (hl.trans hx.1),
    mul_le_mul hx.2 hy.2 (hm.trans hy.1) (hl.trans (hx.1.trans hx.2))⟩

variable {b t w : ℝ}

theorem box_b (hb : b^3=2) : Box b (1259/1000) (1260/1000) := by
  have h0 : 0 ≤ b := by
    by_contra! h
    linarith only [mul_nonpos_of_nonpos_of_nonneg h.le (sq_nonneg b),hb]
  exact ⟨le_of_pow_le_pow_left₀ (by decide : 3≠0) h0 (by rw [hb]; norm_num),
    le_of_pow_le_pow_left₀ (by decide : 3≠0) (by norm_num) (by rw [hb]; norm_num)⟩

theorem box_bb (hb : b^3=2) : Box (b^2) (1585/1000) (1588/1000) := by
  have h := (box_b hb).mul (box_b hb) (by norm_num) (by norm_num)
  exact ⟨by linarith only [h.1],by linarith only [h.2]⟩

theorem box_t (hb : b^3=2) (ht : t^2=b-1) (h0 : 0<t) :
    Box t (508/1000) (510/1000) := by
  have h := box_b hb
  exact ⟨le_of_pow_le_pow_left₀ (by decide : 2≠0) h0.le (by linarith only [ht,h.1]),
    le_of_pow_le_pow_left₀ (by decide : 2≠0) (by norm_num) (by linarith only [ht,h.2])⟩

theorem pos_D₀ (hb : b^3=2) (ht : t^2=b-1) (h0 : 0<t) : 0<b-b^2+2*t := by
  linarith only [(box_b hb).1,(box_bb hb).2,(box_t hb ht h0).1]

theorem box_w (hb : b^3=2) (ht : t^2=b-1) (h0 : 0<t) (hw : w^2=b-b^2+2*t)
    (hw0 : 0<w) : Box w (82/100) (84/100) := by
  have h := box_b hb
  have k := box_bb hb
  have s := box_t hb ht h0
  exact ⟨le_of_pow_le_pow_left₀ (by decide : 2≠0) hw0.le (by linarith only [hw,h.1,k.2,s.1]),
    le_of_pow_le_pow_left₀ (by decide : 2≠0) (by norm_num) (by linarith only [hw,h.2,k.1,s.2])⟩

end FctCube8.Tower

end Bundled_FctTowerBounds

/- FctTowerSigns -/
section Bundled_FctTowerSigns

namespace FctCube8.Tower

structure MidSigns (b t : ℝ) : Prop where
  b_pos : 0<b
  p_pos : 0<P b t
  q_pos : 0<Q b t
  m_pos : 0<m b t
  B_neg : B b t<0
  h_pos : 0<h b t
  m_conj_neg : m b (-t)<0
  B_conj_neg : B b (-t)<0
  h_conj_pos : 0<h b (-t)
  D_pos : 0<D0 b t
  D_conj_neg : D0 b (-t)<0
  scale7_pos : 0<scale7 b t
  scale9_pos : 0<scale9 b t
  scale7_conj_pos : 0<scale7 b (-t)
  scale9_conj_pos : 0<scale9 b (-t)

structure TopSigns (b t w : ℝ) : Prop extends MidSigns b t where
  wp_pos : 0<WP b t w
  wp_conj_pos : 0<WP b t (-w)
  wh_neg : Wh b t w<0
  wh_conj_neg : Wh b t (-w)<0
  wm_neg : Wm b t w<0
  wm_conj_pos : 0<Wm b t (-w)
  wb_pos : 0<WB b t w
  wb_conj_pos : 0<WB b t (-w)

variable {b t w : ℝ}

set_option maxHeartbeats 1200000 in
theorem mid_signs (hb : b^3=2) (ht : t^2=b-1) (h0 : 0<t) : MidSigns b t := by
  have a := box_b hb
  have u := box_bb hb
  have v := box_t hb ht h0
  have p := a.mul v (by norm_num) (by norm_num)
  have q := u.mul v (by norm_num) (by norm_num)
  constructor
  · linarith only [a.1]
  all_goals
    simp only [P,Q,m,B,h,D0,scale7,scale9]
    linarith only [a.1,a.2,u.1,u.2,v.1,v.2,p.1,p.2,q.1,q.2]

set_option maxHeartbeats 1800000 in
theorem top_signs (hb : b^3=2) (ht : t^2=b-1) (h0 : 0<t)
    (hw : w^2=D0 b t) (hw0 : 0<w) : TopSigns b t w := by
  have a := box_b hb
  have u := box_bb hb
  have v := box_t hb ht h0
  have s := box_w hb ht h0 hw hw0
  have p := a.mul v (by norm_num) (by norm_num)
  have q := u.mul v (by norm_num) (by norm_num)
  have j := a.mul s (by norm_num) (by norm_num)
  have k := v.mul s (by norm_num) (by norm_num)
  have r := p.mul s (by norm_num) (by norm_num)
  have z := q.mul s (by norm_num) (by norm_num)
  constructor
  · exact mid_signs hb ht h0
  all_goals
    simp only [WP,Wh,Wm,WB]
    linarith only [a.1,a.2,u.1,u.2,v.1,v.2,s.1,s.2,p.1,p.2,q.1,q.2,
      j.1,j.2,k.1,k.2,r.1,r.2,z.1,z.2]

end FctCube8.Tower

end Bundled_FctTowerSigns

/- FctRealTower -/
section Bundled_FctRealTower

noncomputable section
namespace FctCube8.Tower

variable {K L M : Type} [Field K] [Field L] [Field M]
  {f : K →+* L} {g : L →+* M}

structure RealTower (b : K) (q : Quad f) (r : Quad g) (σ : K →+* ℝ) where
  τp : L →+* ℝ
  τm : L →+* ℝ
  ωp : M →+* ℝ
  ωm : M →+* ℝ
  τp_f : ∀ a, τp (f a)=σ a
  τm_f : ∀ a, τm (f a)=σ a
  ωp_g : ∀ a, ωp (g a)=τp a
  ωm_g : ∀ a, ωm (g a)=τp a
  t_pos : 0<τp q.r
  w_pos : 0<ωp r.r
  t_neg : τm q.r= -τp q.r
  w_neg : ωm r.r= -ωp r.r
  signs : TopSigns (σ b) (τp q.r) (ωp r.r)

theorem real_tower [CharZero L] [CharZero M]
    (b : K) (q : Quad f) (r : Quad g) (σ : K →+* ℝ)
    (hb : b^3=2) (hq : q.d=b-1) (hr : r.d=D0 (f b) q.r) :
    Nonempty (RealTower b q r σ) := by
  have hb' : (σ b)^3=2 := by rw [←map_pow,hb,map_ofNat]
  have hpos : 0<σ b-1 := by linarith only [(box_b hb').1]
  let t := Real.sqrt (σ b-1)
  have ht : t^2=σ b-1 := Real.sq_sqrt hpos.le
  have ht0 : 0<t := Real.sqrt_pos.mpr hpos
  have htd : t^2=σ q.d := by rw [hq,map_sub,map_one,ht]
  obtain ⟨τp,hfp,hp⟩ := q.extend_embedding σ t htd ht0.ne'
  obtain ⟨τm,hfm,hm⟩ := q.extend_embedding σ (-t) (by rw [neg_sq,htd]) (neg_ne_zero.mpr ht0.ne')
  have hd : τp r.d=D0 (σ b) t := by
    rw [hr]
    simp only [D0,map_add,map_sub,map_mul,map_pow,map_ofNat,hfp,hp]
  have hwpos : 0<D0 (σ b) t := pos_D₀ hb' ht ht0
  let w := Real.sqrt (D0 (σ b) t)
  have hw : w^2=D0 (σ b) t := Real.sq_sqrt hwpos.le
  have hw0 : 0<w := Real.sqrt_pos.mpr hwpos
  obtain ⟨ωp,hgp,hwp⟩ := r.extend_embedding τp w (hw.trans hd.symm) hw0.ne'
  obtain ⟨ωm,hgm,hwm⟩ := r.extend_embedding τp (-w) (by rw [neg_sq,hw,hd]) (neg_ne_zero.mpr hw0.ne')
  exact ⟨⟨τp,τm,ωp,ωm,hfp,hfm,hgp,hgm,by rw [hp]; exact ht0,by rw [hwp]; exact hw0,
    by rw [hm,hp],by rw [hwm,hwp],by rw [hp,hwp]; exact top_signs hb' ht ht0 hw hw0⟩⟩

end FctCube8.Tower

end
end Bundled_FctRealTower

/- FctTowerBitSign -/
section Bundled_FctTowerBitSign

namespace FctCube8.Tower

def BitSign (x : ℝ) (s : Bool) : Prop := if s then x<0 else 0<x

namespace BitSign
variable {x y : ℝ} {s t : Bool}

theorem mul (hx : BitSign x s) (hy : BitSign y t) : BitSign (x*y) (s ^^ t) := by
  cases s <;> cases t
  · exact mul_pos hx hy
  · exact mul_neg_of_pos_of_neg hx hy
  · exact mul_neg_of_neg_of_pos hx hy
  · exact mul_pos_of_neg_of_neg hx hy

theorem neg (hx : x<0) (e : Bool) : BitSign (x^e.toNat) e := by
  cases e <;> simp [BitSign,hx]

theorem pos (hx : 0<x) (e : Bool) : BitSign (x^e.toNat) false := by
  cases e <;> simp [BitSign,hx]

theorem nonneg (hx : BitSign x s) {z : ℝ} (hz : z≠0) (h : 0 ≤ x*z^2) : s=false := by
  cases s with
  | false => rfl
  | true => exact (not_lt_of_ge h (mul_neg_of_neg_of_pos hx (sq_pos_of_ne_zero hz))).elim

theorem positive (hx : BitSign x s) {z : ℝ} (h : 0 < x*z^2) : s=false := by
  cases s with
  | false => rfl
  | true => exact (not_le_of_gt h (mul_nonpos_of_nonpos_of_nonneg (le_of_lt hx) (sq_nonneg z))).elim

end BitSign

variable {b t w : ℝ}

theorem MidSigns.mask6 (H : MidSigns b t) (e i p q u v k : Bool) :
    BitSign (class6 b (-t) e i p q u v k) (e ^^ u ^^ v) := by
  have hP : 0<P b (-t) := by simpa only [P,sub_neg_eq_add] using (show 0<b^2+t from H.q_pos)
  have hQ : 0<Q b (-t) := by simpa only [Q,←sub_eq_add_neg] using (show 0<b^2-t from H.p_pos)
  have he := BitSign.neg (by norm_num : (-1:ℝ)<0) e
  have hi := he.mul (BitSign.pos H.b_pos i)
  have hp := hi.mul (BitSign.pos hP p)
  have hq := hp.mul (BitSign.pos hQ q)
  have hu := hq.mul (BitSign.neg H.m_conj_neg u)
  have hv := hu.mul (BitSign.neg H.B_conj_neg v)
  simpa only [Bool.xor_false,class6] using hv.mul (BitSign.pos H.h_conj_pos k)

theorem TopSigns.mask12 (H : TopSigns b t w) (e i p q u v a c d f : Bool) :
    BitSign (class12 b t w e i p q u v a c d f) (e ^^ v ^^ c ^^ d) ∧
    BitSign (class12 b t (-w) e i p q u v a c d f) (e ^^ v ^^ c) := by
  have he := BitSign.neg (by norm_num : (-1:ℝ)<0) e
  have hi := he.mul (BitSign.pos H.b_pos i)
  have hp := hi.mul (BitSign.pos H.p_pos p)
  have hq := hp.mul (BitSign.pos H.q_pos q)
  have hu := hq.mul (BitSign.pos H.m_pos u)
  have hv := hu.mul (BitSign.neg H.B_neg v)
  constructor
  · have ha := hv.mul (BitSign.pos H.wp_pos a)
    have hc := ha.mul (BitSign.neg H.wh_neg c)
    have hd := hc.mul (BitSign.neg H.wm_neg d)
    simpa only [Bool.xor_false,class12] using hd.mul (BitSign.pos H.wb_pos f)
  · have ha := hv.mul (BitSign.pos H.wp_conj_pos a)
    have hc := ha.mul (BitSign.neg H.wh_conj_neg c)
    have hd := hc.mul (BitSign.pos H.wm_conj_pos d)
    simpa only [Bool.xor_false,class12] using hd.mul (BitSign.pos H.wb_conj_pos f)

end FctCube8.Tower

end Bundled_FctTowerBitSign

/- FctTowerMask -/
section Bundled_FctTowerMask

namespace FctCube8.Tower
variable {K L M : Type} [Field K] [Field L] [Field M]

theorem map_class6 (φ : K →+* ℝ) (b t : K) (e i p q u v k : Bool) :
    φ (class6 b t e i p q u v k)=class6 (φ b) (φ t) e i p q u v k := by
  simp only [class6,P,Q,m,B,h,map_neg,map_one,map_ofNat,map_add,map_sub,map_mul,map_pow]

theorem map_class12 (φ : K →+* ℝ) (b t w : K) (e i p q u v a c d j : Bool) :
    φ (class12 b t w e i p q u v a c d j)=
      class12 (φ b) (φ t) (φ w) e i p q u v a c d j := by
  simp only [class12,P,Q,m,B,WP,Wh,Wm,WB,map_neg,map_one,map_ofNat,map_add,map_sub,map_mul,map_pow]

theorem pos_primal (φ : K →+* ℝ) {γ x y : K} (hx : x≠0)
    (hy : y^2=x*(x^2+2*γ*x+2*γ^2)) : 0<φ x := by
  have he := congrArg φ hy
  simp only [map_pow,map_mul,map_add,map_ofNat] at he
  have h0 := (map_ne_zero_iff φ φ.injective).mpr hx
  have hp : 0<(φ x)^2+2*φ γ*φ x+2*(φ γ)^2 := by
    nlinarith only [sq_pos_of_ne_zero h0,sq_nonneg (φ x+2*φ γ)]
  apply lt_of_le_of_ne _ h0.symm
  by_contra! hn
  exact (not_lt_of_ge (sq_nonneg (φ y))) (he.trans_lt (mul_neg_of_neg_of_pos hn hp))

namespace RealTower

variable {f : K →+* L} {g : L →+* M} {b : K} {q₆ : Quad f} {q₁₂ : Quad g}
    {σ : K →+* ℝ} (T : RealTower b q₆ q₁₂ σ)

include T in
theorem norm_mask6 {x y z : L} {e i p q u v k : Bool} (hz : z≠0)
    (he : class6 (f b) q₆.r e i p q u v k*z^2=x^2-D0 (f b) q₆.r*y^2) :
    (e ^^ u ^^ v)=false := by
  have hid := congrArg T.τm he
  have hD : T.τm (D0 (f b) q₆.r)=D0 (σ b) (-(T.τp q₆.r)) := by
    simp only [D0,map_add,map_mul,map_sub,map_pow,map_ofNat,T.τm_f,T.t_neg]
  rw [map_mul,map_class6,T.τm_f,T.t_neg,map_pow,map_sub,map_pow,map_mul,hD,map_pow] at hid
  apply (T.signs.toMidSigns.mask6 e i p q u v k).nonneg
    ((map_ne_zero_iff T.τm T.τm.injective).mpr hz)
  rw [hid]
  exact sub_nonneg.mpr (le_trans
    (mul_nonpos_of_nonpos_of_nonneg T.signs.D_conj_neg.le (sq_nonneg _)) (sq_nonneg _))

include T in
theorem primal_mask12 {γ x y z : M} {e i p q u v a c d j : Bool} (hx : x≠0)
    (hy : y^2=x*(x^2+2*γ*x+2*γ^2))
    (he : x=class12 (g (f b)) (g q₆.r) q₁₂.r e i p q u v a c d j*z^2) :
    d=false ∧ (e ^^ v ^^ c)=false := by
  have hp := pos_primal T.ωp hx hy
  have hm := pos_primal T.ωm hx hy
  rw [he,map_mul,map_class12,T.ωp_g,T.ωp_g,T.τp_f,map_pow] at hp
  rw [he,map_mul,map_class12,T.ωm_g,T.ωm_g,T.τp_f,T.w_neg,map_pow] at hm
  obtain ⟨ha,hb⟩ := T.signs.mask12 e i p q u v a c d j
  have hv := hb.positive hm
  have hd := ha.positive hp
  rw [hv,Bool.false_xor] at hd
  exact ⟨hd,hv⟩

end RealTower
end FctCube8.Tower

end Bundled_FctTowerMask

/- FctTowerRankThin -/
section Bundled_FctTowerRankThin

namespace FctCube8.Tower
open WeierstrassCurve WeierstrassCurve.Affine Height Module

variable {K L M : Type} [Field K] [Field L] [Field M]
    {f : K →+* L} {g : L →+* M} {b : K} {q₆ : Quad f} {q₁₂ : Quad g} {σ : K →+* ℝ}

theorem RealTower.sign_mask (T : RealTower b q₆ q₁₂ σ) (δ : M) :
    SignMask (g (f b)) (g q₆.r) q₁₂.r δ := by
  intro e i p q u v a c d j x y z hx hy he
  exact T.primal_mask12 hx hy he

theorem tower_rels (b : K) (q₆ : Quad f) (q₁₂ : Quad g) (hb : b^3=2)
    (hq : q₆.d=b-1) (hr : q₁₂.d=D0 (f b) q₆.r) :
    (g (f b))^3=2 ∧ (g q₆.r)^2=g (f b)-1 ∧ q₁₂.r^2=D0 (g (f b)) (g q₆.r) := by
  refine ⟨?_,?_,?_⟩
  · rw [←map_pow,←map_pow,hb,map_ofNat,map_ofNat]
  · rw [←map_pow,q₆.r_sq,hq,map_sub,map_sub,map_one,map_one]
  · rw [q₁₂.r_sq,hr]
    simp only [D0,map_sub,map_pow,map_add,map_mul,map_ofNat]

theorem away_twist {B T W δ : M} (h : B^3=2 ∧ T^2=B-1 ∧ W^2=D0 B T)
    (hδ : δ=gamma7 B T W ∨ δ=gamma9 B T W) : AwayUnit δ := by
  rcases hδ with rfl|rfl
  · exact away_gamma7 h.1 h.2.1 h.2.2
  · exact away_gamma9 h.1 h.2.1 h.2.2

variable [NumberField M] [DecidableEq M]

abbrev RankIndex (δ : M) : Prop :=
    Module.Finite ℤ (C5.E7.curve δ).Point ∧ finrank ℤ (C5.E7.curve δ).Point ≤ 4 ∧
    (nsmulAddMonoidHom (α:=(C5.E7.curve δ).Point) 2).range.FiniteIndex ∧
    (nsmulAddMonoidHom (α:=(C5.E7.curve δ).Point) 2).range.index ≤ 32

theorem RealTower.rank_twist (T : RealTower b q₆ q₁₂ σ) (hb : b^3=2)
    (hq : q₆.d=b-1) (hr : q₁₂.d=D0 (f b) q₆.r) (hs : Complete12 (g (f b)) (g q₆.r) q₁₂.r)
    {δ : M} (hδ : δ=gamma7 (g (f b)) (g q₆.r) q₁₂.r ∨ δ=gamma9 (g (f b)) (g q₆.r) q₁₂.r)
    (h3 : ThreeMask (g (f b)) (g q₆.r) q₁₂.r δ)
    (hp : PrimaryCut (g (f b)) (g q₆.r) q₁₂.r δ)
    (hd : DualCut (g (f b)) (g q₆.r) q₁₂.r δ) : RankIndex δ := by
  have h := tower_rels b q₆ q₁₂ hb hq hr
  exact rank_of_cuts T.ωp h.1 (away_twist h hδ) hs h3 (T.sign_mask δ) hp hd

end FctCube8.Tower

end Bundled_FctTowerRankThin

/- FctRankMasks -/
section Bundled_FctRankMasks

namespace FctCube8.Tower
variable {K : Type} [Field K] [NumberField K] [DecidableEq K]

theorem rank_from_masks (b t w : K) (σ : K →+* ℝ) (h : b^3=2 ∧ t^2=b-1 ∧ w^2=D0 b t)
    (hs : Complete12 b t w)
    (h3 : ∀ δ : K, (δ=gamma7 b t w ∨ δ=gamma9 b t w) → ThreeMask b t w δ)
    (hr : ∀ δ : K, SignMask b t w δ) :
    ∀ δ : K, (δ=gamma7 b t w ∨ δ=gamma9 b t w) → PrimaryCut b t w δ →
      DualCut b t w δ → RankIndex δ := by
  intro δ hδ hp hq
  exact rank_of_cuts σ h.1 (away_twist h hδ) hs (h3 δ hδ) (hr δ) hp hq

end FctCube8.Tower

end Bundled_FctRankMasks

/- FctTowerSix -/
section Bundled_FctTowerSix

namespace FctCube8.Tower
variable {K L : Type} [Field K] [Field L]

theorem norm_mul4 (σ : K →+* K) (a b c d : K) (e i j k : Bool) :
    (a^e.toNat*b^i.toNat*c^j.toNat*d^k.toNat)*σ (a^e.toNat*b^i.toNat*c^j.toNat*d^k.toNat) =
      (a*σ a)^e.toNat*(b*σ b)^i.toNat*(c*σ c)^j.toNat*(d*σ d)^k.toNat := by
  simp only [map_mul,map_pow,mul_pow]
  ac_rfl

def lift6 (b t : K) (e i j k : Bool) : K :=
  (m b t)^e.toNat*(B b t)^i.toNat*(P b t)^j.toNat*(h b t)^k.toNat

theorem norm_lift6 (σ : K →+* K) {b t : K} (hb : b^3=2) (ht : t^2=b-1)
    (hσb : σ b=b) (hσt : σ t= -t) (e i j k : Bool) :
    lift6 b t e i j k*σ (lift6 b t e i j k)=
      (-1:K)^e.toNat*b^i.toNat*(1+b)^j.toNat*(b-1)^k.toNat := by
  have hm : σ (m b t)=m b (-t) := by simp [m,hσt,hσb,map_ofNat]
  have hB : σ (B b t)=B b (-t) := by simp [B,hσt,hσb]
  have hP : σ (P b t)=P b (-t) := by simp [P,hσt,hσb]
  have hh : σ (h b t)=h b (-t) := by simp [h,hσt,hσb,map_ofNat]
  rw [lift6,norm_mul4,hm,hB,hP,hh,norm_m hb ht,norm_B hb ht,norm_P hb ht,norm_h hb ht]

set_option maxHeartbeats 800000 in
theorem compress6 {b t : K} (hb : b^3=2) (ht : t^2=b-1)
    (e i j k E I J U : Bool) (z w : K) :
    ∃ v : K, lift6 b t e i j k *
      ((-1:K)^E.toNat*b^I.toNat*(1+b)^J.toNat*(b-1)^U.toNat*z^2)*w^2 =
        class6 b t E I (j ^^ J) J e i k*v^2 := by
  refine ⟨(P b t)^(j && J).toNat*t^U.toNat*z*w,?_⟩
  have ht' : (t^2)^U.toNat=(t^U.toNat)^2 := by rw [←pow_mul,←pow_mul,Nat.mul_comm]
  rw [←norm_PQ hb ht,←ht,ht',mul_pow (P b t)]
  unfold lift6 class6
  simp only [mul_pow]
  calc
    _ = ((P b t)^j.toNat*(P b t)^J.toNat)*
      ((-1:K)^E.toNat*b^I.toNat*(Q b t)^J.toNat*(m b t)^e.toNat*
        (B b t)^i.toNat*(h b t)^k.toNat*(t^U.toNat)^2*z^2*w^2) := by ring
    _ = _ := by rw [bit_pair]; ring

variable {f : K →+* L} (q : Quad f)

theorem sextic_recursion [CharZero L] (b : K) (hb : b^3=2) (hq : q.d=b-1)
    (h3 : Complete3 b) (hsup : ∀ e i j k, Supported (lift6 (f b) q.r e i j k)) :
    Complete6 (f b) q.r := by
  have hb' : (f b)^3=2 := by rw [←map_pow,hb,map_ofNat]
  have ht : q.r^2=f b-1 := by rw [q.r_sq,hq,map_sub,map_one]
  intro x hs
  by_cases hx : x=0
  · exact ⟨false,false,false,false,false,false,false,0,by rw [hx,zero_pow (by decide),mul_zero]⟩
  obtain ⟨n,hn⟩ := q.norm x
  obtain ⟨e,i,j,k,z,hz⟩ := h3 n (q.norm_supported hs hn)
  have hN : x*q.σ x=lift6 (f b) q.r e i j k*q.σ (lift6 (f b) q.r e i j k)*(f z)^2 := by
    rw [norm_lift6 q.σ hb' ht (q.σf b) q.σr,hn,hz]
    simp only [map_mul,map_pow,map_neg,map_add,map_sub,map_one]
  obtain ⟨a,ha,w,hw⟩ := q.strip hx hs (hsup e i j k) hN
  obtain ⟨E,I,J,U,v,hv⟩ := h3 a ha
  rw [hv] at hw
  simp only [map_mul,map_pow,map_neg,map_add,map_sub,map_one] at hw
  obtain ⟨r,hr⟩ := compress6 hb' ht e i j k E I J U (f v) w
  exact ⟨E,I,j ^^ J,J,e,i,k,r,hw.trans hr⟩

end FctCube8.Tower

end Bundled_FctTowerSix

/- FctTowerLift -/
section Bundled_FctTowerLift

namespace FctCube8.Tower
variable {K L : Type} [Field K] [Field L]

theorem complete6 [CharZero L] {f : K →+* L} (b : K) (q : Quad f)
    (hb : b^3=2) (hq : q.d=b-1) (h3 : Complete3 b) : Complete6 (f b) q.r := by
  have hb' : (f b)^3=2 := by rw [←map_pow,hb,map_ofNat]
  have ht : q.r^2=f b-1 := by rw [q.r_sq,hq,map_sub,map_one]
  apply sextic_recursion q b hb hq h3
  intro e i j k
  exact ((((away_m hb' ht).pow e.toNat).mul ((away_B hb' ht).pow i.toNat) |>.mul
    ((away_P hb' ht).pow j.toNat)).mul ((away_h hb' ht).pow k.toNat)).supported

def lift12 (b t w : K) (p k i v : Bool) : K :=
  (WP b t w)^p.toNat*(Wh b t w)^k.toNat*(Wm b t w)^i.toNat*(WB b t w)^v.toNat

def liftScale (K : Type) [Field K] (p k i v : Bool) : K :=
  4^p.toNat*4^k.toNat*4^i.toNat*4^v.toNat

theorem lift12_supported {b t w : K} (hb : b^3=2) (ht : t^2=b-1)
    (hw : w^2=D0 b t) (p k i v : Bool) : Supported (lift12 b t w p k i v) :=
  ((((away_WP hb ht hw).pow p.toNat).mul ((away_Wh hb ht hw).pow k.toNat) |>.mul
    ((away_Wm hb ht hw).pow i.toNat)).mul ((away_WB hb ht hw).pow v.toNat)).supported

set_option maxHeartbeats 1200000 in
theorem norm_lift12 (σ : K →+* K) {b t w : K} (hb : b^3=2) (ht : t^2=b-1)
    (hw : w^2=D0 b t) (hσb : σ b=b) (hσt : σ t=t) (hσw : σ w= -w)
    (p k i v : Bool) :
    lift12 b t w p k i v*σ (lift12 b t w p k i v)=
      class6 b t (i ^^ v) i p false i v k*(liftScale K p k i v)^2 := by
  have hp : σ (WP b t w)=WP b t (-w) := by simp [WP,hσt,hσb,hσw,map_ofNat]
  have hh : σ (Wh b t w)=Wh b t (-w) := by simp [Wh,hσt,hσb,hσw,map_ofNat]
  have hm : σ (Wm b t w)=Wm b t (-w) := by simp [Wm,hσt,hσb,hσw,map_ofNat]
  have hB : σ (WB b t w)=WB b t (-w) := by simp [WB,hσt,hσb,hσw,map_ofNat]
  have h4 (j : Bool) : ((4:K)^j.toNat)^2=(16:K)^j.toNat := by
    rw [←pow_mul,Nat.mul_comm,pow_mul]
    norm_num
  rw [lift12,norm_mul4,hp,hh,hm,hB,norm_WP hb ht hw,norm_Wh hb ht hw,
    norm_Wm hb ht hw,norm_WB hb ht hw,class6,←minus_bit_pair,←neg_one_mul b,
    ←neg_one_mul (B b t),liftScale]
  simp only [Bool.toNat_false,pow_zero,mul_one,mul_pow,h4]
  ring

theorem class6_map (f : K →+* L) (b t : K) (e i p q u v k : Bool) :
    f (class6 b t e i p q u v k)=class6 (f b) (f t) e i p q u v k := by
  simp only [class6,P,Q,m,B,h,map_neg,map_one,map_ofNat,map_add,map_sub,map_mul,map_pow]

theorem liftScale_map (f : K →+* L) (p k i v : Bool) :
    f (liftScale K p k i v)=liftScale L p k i v := by
  simp only [liftScale,map_mul,map_pow,map_ofNat]

theorem liftScale_ne_zero [CharZero K] (p k i v : Bool) : liftScale K p k i v ≠ 0 := by
  unfold liftScale
  have h : (4:K) ≠ 0 := by norm_num
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero _ h) (pow_ne_zero _ h))
    (pow_ne_zero _ h)) (pow_ne_zero _ h)

theorem Quad.strip_scaled [CharZero L] {f : K →+* L} (q : Quad f)
    {x c : L} {n z d : K} (hx : x≠0) (hs : Supported x) (hc : Supported c)
    (he : x*q.σ x=f (n*z^2)) (hn : c*q.σ c=f (n*d^2)) (hd : d≠0) :
    ∃ a : K, Supported a ∧ ∃ w : L, x=c*f a*w^2 := by
  apply q.strip (z:=z/d) hx hs hc
  rw [he,hn,←map_pow,←map_mul,div_pow,mul_assoc,mul_div_cancel₀ _ (pow_ne_zero 2 hd)]

end FctCube8.Tower

end Bundled_FctTowerLift

/- FctTowerCompress -/
section Bundled_FctTowerCompress

namespace FctCube8.Tower
variable {K : Type} [Field K]

theorem remove_h {b t w : K} (hb : b^3=2) (ht : t^2=b-1)
    (hw : w^2=D0 b t) (hw0 : w≠0) :
    h b t=b*P b t*m b t*(h b t/w)^2 := by
  rw [div_pow,←mul_div_assoc,eq_div_iff (pow_ne_zero 2 hw0),hw,D0_eq hb ht]
  ring

set_option maxHeartbeats 1200000 in
theorem compress_class6 {b t w : K} (hb : b^3=2) (ht : t^2=b-1)
    (hw : w^2=D0 b t) (hw0 : w≠0) (e i p q u v k : Bool) :
    ∃ z : K, class6 b t e i p q u v k =
      (-1:K)^e.toNat * b^(i ^^ k).toNat * (P b t)^(p ^^ k).toNat *
      (Q b t)^q.toNat * (m b t)^(u ^^ k).toNat * (B b t)^v.toNat*z^2 := by
  let s : K := h b t/w
  refine ⟨b^(i && k).toNat*(P b t)^(p && k).toNat*(m b t)^(u && k).toNat*s^k.toNat,?_⟩
  have hh : (h b t)^k.toNat = b^k.toNat*(P b t)^k.toNat*(m b t)^k.toNat*(s^k.toNat)^2 := by
    rw [remove_h hb ht hw hw0,mul_pow,mul_pow,mul_pow]
    change _ * (s^2)^k.toNat = _
    rw [←pow_mul s 2,Nat.mul_comm 2,pow_mul]
  calc
    _ = (b^i.toNat*b^k.toNat)*((P b t)^p.toNat*(P b t)^k.toNat)*
        ((m b t)^u.toNat*(m b t)^k.toNat) *
        ((-1:K)^e.toNat*(Q b t)^q.toNat*(B b t)^v.toNat*(s^k.toNat)^2) := by
      rw [class6,hh]
      ring
    _ = _ := by rw [bit_pair,bit_pair,bit_pair]; ring

end FctCube8.Tower

end Bundled_FctTowerCompress

/- FctTowerTwelve -/
section Bundled_FctTowerTwelve

namespace FctCube8.Tower
variable {K L M : Type} [Field K] [Field L] [Field M] [CharZero L] [CharZero M]
  {f : K →+* L} {g : L →+* M}

set_option maxHeartbeats 1600000 in
theorem tower12 (b : K) (q₆ : Quad f) (q₁₂ : Quad g) (σ : K →+* ℝ)
    (hb : b^3=2) (hq : q₆.d=b-1) (hr : q₁₂.d=D0 (f b) q₆.r)
    (h3 : Complete3 b) (hfilter : NormFilter6 (f b) q₆.r) :
    Complete12 (g (f b)) (g q₆.r) q₁₂.r := by
  obtain ⟨T⟩ := real_tower b q₆ q₁₂ σ hb hq hr
  have h6 := complete6 b q₆ hb hq h3
  have hb6 : (f b)^3=2 := by rw [←map_pow,hb,map_ofNat]
  have ht6 : q₆.r^2=f b-1 := by rw [q₆.r_sq,hq,map_sub,map_one]
  have hb' : (g (f b))^3=2 := by rw [←map_pow,hb6,map_ofNat]
  have ht' : (g q₆.r)^2=g (f b)-1 := by rw [←map_pow,ht6,map_sub,map_one]
  have hw' : q₁₂.r^2=D0 (g (f b)) (g q₆.r) := by
    rw [q₁₂.r_sq,hr]
    simp only [D0,map_add,map_sub,map_pow,map_ofNat,map_mul]
  have hw0 : q₁₂.r≠0 := by
    intro h
    have hh := T.w_pos
    rw [h,map_zero] at hh
    exact lt_irrefl _ hh
  intro x hs
  by_cases hx : x=0
  · exact ⟨false,false,false,false,false,false,false,false,false,false,0,
      by rw [hx,zero_pow (by decide),mul_zero]⟩
  obtain ⟨n,hn⟩ := q₁₂.norm x
  obtain ⟨e,i,p,q,u,v,k,z,hz⟩ := h6 n (q₁₂.norm_supported hs hn)
  have hz0 : z≠0 := by
    intro hz0
    rw [hz,hz0,zero_pow (by decide),mul_zero,map_zero] at hn
    exact mul_ne_zero hx ((map_ne_zero_iff q₁₂.σ q₁₂.σ.injective).mpr hx) hn
  obtain ⟨X,Y,hXY⟩ := q₁₂.norm_form hn
  rw [hr] at hXY
  have H := hz.symm.trans hXY
  obtain ⟨hq0,he,hu⟩ := reduce6_masks e i q u v (hfilter hz0 H) (T.norm_mask6 hz0 H)
  subst q e u
  let C := lift12 (g (f b)) (g q₆.r) q₁₂.r p k i v
  have hC : C*q₁₂.σ C =
      g (class6 (f b) q₆.r (i ^^ v) i p false i v k*(liftScale L p k i v)^2) := by
    rw [map_mul g,class6_map,map_pow g,liftScale_map]
    exact norm_lift12 q₁₂.σ hb' ht' hw' (q₁₂.σf _) (q₁₂.σf _) q₁₂.σr p k i v
  rw [hz] at hn
  obtain ⟨a,ha,W,hW⟩ := q₁₂.strip_scaled hx hs
    (lift12_supported hb' ht' hw' p k i v) hn hC (liftScale_ne_zero p k i v)
  obtain ⟨E,I,P,Q,U,V,H,z',ha'⟩ := h6 a ha
  obtain ⟨r,hr'⟩ := compress_class6 hb' ht' hw' hw0 E I P Q U V H
  rw [ha',map_mul g,class6_map,map_pow g,hr'] at hW
  refine ⟨E,I ^^ H,P ^^ H,Q,U ^^ H,V,p,k,i,v,r*g z'*W,?_⟩
  rw [hW]
  unfold lift12 class12
  ring

end FctCube8.Tower

end Bundled_FctTowerTwelve

/- K12Real -/
section Bundled_K12Real

namespace FctCube8.K12

theorem eta_away : Tower.AwayUnit (b-1) := Tower.away_eta b_cube

theorem fb_cube : (f b)^3=2 := by rw [←map_pow,b_cube,map_ofNat]

theorem t_rel : t^2=f b-1 := by rw [t_sq,map_sub,map_one]

theorem D0_away : Tower.AwayUnit D0 := Tower.away_D0 fb_cube t_rel

noncomputable def q6 := quad6 eta_away
noncomputable def q12 := quad12 D0_away

noncomputable def realTower : Tower.RealTower b q6 q12 real3 :=
  Classical.choice (Tower.real_tower b q6 q12 real3 b_cube rfl rfl)

noncomputable def real12 : K12F →+* ℝ := realTower.ωp
noncomputable def real12neg : K12F →+* ℝ := realTower.ωm

theorem real12_b : real12 (g (f b))=real3 b :=
  (realTower.ωp_g (f b)).trans (realTower.τp_f b)

theorem real12_t : 0<real12 (g t) := by
  rw [real12,realTower.ωp_g]
  exact realTower.t_pos

theorem real12_w0 : 0<real12 w0 := realTower.w_pos

theorem real12neg_w0 : real12neg w0= -real12 w0 := realTower.w_neg

end FctCube8.K12

end Bundled_K12Real

/- K3CubicOrder -/
section Bundled_K3CubicOrder

noncomputable section
open Polynomial
namespace FctCube8.K12
open FctCube8.Cubic

def cubicEmb : Cubic →+* K3 where
  toFun u := (u.a:K3) + (u.b:K3)*b + (u.c:K3)*b^2
  map_zero' := by simp
  map_one' := by simp
  map_add' u v := by simp; ring
  map_mul' u v := by
    simp only [mul_a,mul_b,mul_c,Int.cast_add,Int.cast_mul,Int.cast_ofNat]
    linear_combination
      -((u.b:K3)*(v.c:K3)+(u.c:K3)*(v.b:K3)+(u.c:K3)*(v.c:K3)*b)*b_cube

@[simp] theorem cubicEmb_scalar (n : ℤ) : cubicEmb (scalar n)=(n:K3) := by
  simp [cubicEmb,scalar]

theorem cubicEmb_injective : Function.Injective cubicEmb := by
  intro x y h
  suffices hh : x-y=0 by exact sub_eq_zero.mp hh
  have hz : cubicEmb (x-y)=0 := by rw [map_sub,h,sub_self]
  apply (norm_eq_zero_iff (x-y)).mp
  apply Int.cast_injective (α:=K3)
  rw [Int.cast_zero,←cubicEmb_scalar,←mul_adj,map_mul,hz,zero_mul]

instance cubic_isDomain : IsDomain Cubic :=
  Function.Injective.isDomain cubicEmb cubicEmb_injective

def alphaC : Cubic := ⟨0,1,0⟩
@[simp] theorem cubicEmb_alphaC : cubicEmb alphaC=b := by simp [cubicEmb,alphaC]
@[simp] theorem cubicEmb_eta : cubicEmb Cubic.eta=b-1 := by simp [cubicEmb,Cubic.eta]; ring

instance cubic_algebra : Algebra Cubic K3 := cubicEmb.toAlgebra
instance cubic_faithfulSMul : FaithfulSMul Cubic K3 :=
  (faithfulSMul_iff_algebraMap_injective _ _).mpr cubicEmb_injective

private theorem frac_add {u v : K3}
    (hu : ∃ p q : Cubic, q≠0 ∧ u=cubicEmb p/cubicEmb q)
    (hv : ∃ p q : Cubic, q≠0 ∧ v=cubicEmb p/cubicEmb q) :
    ∃ p q : Cubic, q≠0 ∧ u+v=cubicEmb p/cubicEmb q := by
  obtain ⟨a,b,hb,rfl⟩ := hu
  obtain ⟨c,d,hd,rfl⟩ := hv
  have hb' := (map_ne_zero_iff cubicEmb cubicEmb_injective).mpr hb
  have hd' := (map_ne_zero_iff cubicEmb cubicEmb_injective).mpr hd
  refine ⟨a*d+c*b,b*d,mul_ne_zero hb hd,?_⟩
  simp only [map_mul,map_add]
  field_simp

instance cubic_fractionRing : IsFractionRing Cubic K3 := by
  apply IsFractionRing.of_field
  have hc : ∀ z : K3, ∃ p q : Cubic, q≠0 ∧ z = cubicEmb p/cubicEmb q := by
    intro z
    obtain ⟨q,rfl⟩ := AdjoinRoot.mk_surjective z
    induction q using Polynomial.induction_on' with
    | add u v hu hv =>
      rw [map_add]
      exact frac_add hu hv
    | monomial n r =>
      refine ⟨scalar r.num * alphaC^n,scalar r.den,?_,?_⟩
      · intro hh
        have h := congrArg cubicEmb hh
        simp only [cubicEmb_scalar,map_zero,Int.cast_natCast,Nat.cast_eq_zero] at h
        exact r.den_ne_zero h
      · rw [← C_mul_X_pow_eq_monomial,map_mul,map_pow,AdjoinRoot.mk_X,AdjoinRoot.mk_C]
        simp only [map_mul,map_pow,cubicEmb_alphaC,cubicEmb_scalar]
        change (r:K3)*b^n=((r.num:K3)*b^n)/(r.den:K3)
        rw [Rat.cast_def]
        ring
  intro x
  obtain ⟨p,q,_,h⟩ := hc x
  exact ⟨p,q,h⟩

private theorem div_approx (x y : Cubic) (hy : y≠0) :
    ∃ q, (norm (x-y*q)).natAbs < (norm y).natAbs := by
  have hy' : norm y≠0 := fun h => hy ((norm_eq_zero_iff y).mp h)
  suffices h : ∃ q, |norm (x-y*q)| < |norm y| by
    obtain ⟨q,hq⟩ := h
    exact ⟨q,Int.ofNat_lt.mp (by simpa only [Int.natCast_natAbs] using hq)⟩
  rcases lt_or_gt_of_ne hy' with h|h
  · have hp : 0<norm (-y) := by rw [norm_neg]; omega
    obtain ⟨q,hq⟩ := cube_euclidean x (-y) hp
    refine ⟨-q,?_⟩
    rw [abs_of_neg h, mul_neg,←neg_mul,←norm_neg]
    exact hq
  · simpa only [abs_of_pos h] using cube_euclidean x y h

private noncomputable def cubicQuot (x y : Cubic) : Cubic :=
  if hy : y=0 then 0 else (div_approx x y hy).choose

noncomputable instance cubic_euclideanDomain : EuclideanDomain Cubic :=
  { (inferInstance : CommRing Cubic), (inferInstance : Nontrivial Cubic) with
    quotient := cubicQuot
    remainder := fun x y => x-y*cubicQuot x y
    quotient_zero := fun x => by simp [cubicQuot]
    quotient_mul_add_remainder_eq := fun _ _ => by ring
    r := _
    r_wellFounded := (measure (Int.natAbs ∘ norm)).wf
    remainder_lt := fun x y hy => by
      simp only [cubicQuot,dite_eq_right hy]
      exact (div_approx x y hy).choose_spec
    mul_left_not_lt := fun a b hb => by
      change ¬ (norm (a*b)).natAbs < (norm a).natAbs
      rw [norm_mul,Int.natAbs_mul]
      have hn : (norm b).natAbs ≠ 0 := fun h => hb ((norm_eq_zero_iff b).mp (Int.natAbs_eq_zero.mp h))
      exact not_lt_of_ge (le_mul_of_one_le_right (Nat.zero_le _) (by omega)) }

end FctCube8.K12

end
end Bundled_K3CubicOrder

/- K3CubicFactors -/
section Bundled_K3CubicFactors

noncomputable section
open FctCube8 IsDedekindDomain IsDedekindDomain.HeightOneSpectrum WithZero
open scoped nonZeroDivisors
namespace FctCube8.K12
open FctCube8.Cubic

abbrev piC : Cubic := 1+alphaC
@[simp] theorem cubicEmb_piC : cubicEmb piC=1+b := by rw [map_add,map_one,cubicEmb_alphaC]

theorem unit_norm {x : Cubic} : IsUnit x ↔ (norm x).natAbs=1 := by
  constructor
  · rintro ⟨u,rfl⟩
    have hu : (norm (u:Cubic))*(norm (↑u⁻¹:Cubic))=1 := by
      rw [←norm_mul,Units.mul_inv,norm_one]
    exact Int.isUnit_iff_natAbs_eq.mp (isUnit_iff_exists_inv.mpr ⟨_,hu⟩)
  · intro h
    obtain ⟨v,hv⟩ := isUnit_iff_exists_inv.mp (Int.isUnit_iff_natAbs_eq.mpr h)
    refine isUnit_iff_exists_inv.mpr ⟨adj x * scalar v,?_⟩
    rw [←mul_assoc,mul_adj]
    apply FctCube8.Cubic.ext <;> simp [scalar,hv]

private theorem prime_norm {x : Cubic} (h : Nat.Prime (norm x).natAbs) : Prime x := by
  apply irreducible_iff_prime.mp
  refine ⟨fun hu => h.ne_one (unit_norm.mp hu),?_⟩
  intro a d he
  have hh : (norm x).natAbs = (norm a).natAbs*(norm d).natAbs := by
    rw [he,norm_mul,Int.natAbs_mul]
  rcases (Nat.dvd_prime h).mp (show (norm a).natAbs ∣ (norm x).natAbs from ⟨_,hh⟩) with ha|ha
  · exact Or.inl (unit_norm.mpr ha)
  · have hd : (norm d).natAbs=1 := by
      apply Nat.mul_left_cancel h.pos
      calc
        (norm x).natAbs*(norm d).natAbs = (norm a).natAbs*(norm d).natAbs := by rw [ha]
        _ = (norm x).natAbs := hh.symm
        _ = (norm x).natAbs*1 := (mul_one _).symm
    exact Or.inr (unit_norm.mpr hd)

theorem prime_alphaC : Prime alphaC := prime_norm (by decide)
theorem prime_piC : Prime piC := prime_norm (by decide)

theorem alphaC_cube : alphaC^3=2 := cubicEmb_injective (by rw [map_pow,cubicEmb_alphaC,b_cube,map_ofNat])
theorem piC_cube_mul_eta : piC^3*Cubic.eta=3 := cubicEmb_injective (by
  simp only [map_mul,map_pow,cubicEmb_piC,cubicEmb_eta,map_ofNat]
  linear_combination (b+2)*b_cube)

theorem eta_unit : IsUnit Cubic.eta := by
  refine isUnit_iff_exists_inv.mpr ⟨Cubic.eps, ?_⟩
  exact Cubic.eta_eps

theorem prime_over_two {p : Cubic} (hp : Prime p) (h : p ∣ (2:Cubic)) :
    alphaC ∣ p := by
  rw [←alphaC_cube] at h
  have hh := hp.dvd_of_dvd_pow h
  obtain ⟨u,hu⟩ := hh
  rcases prime_alphaC.irreducible.isUnit_or_isUnit hu with hp'|hu'
  · exact (hp.not_isUnit hp').elim
  · obtain ⟨s,rfl⟩ := hu'
    exact ⟨↑s⁻¹,by rw [hu,mul_assoc,Units.mul_inv,mul_one]⟩

theorem prime_over_three {p : Cubic} (hp : Prime p) (h : p ∣ (3:Cubic)) :
    piC ∣ p := by
  rw [←piC_cube_mul_eta] at h
  rcases hp.dvd_mul.mp h with h|h
  · have hh := hp.dvd_of_dvd_pow h
    obtain ⟨u,hu⟩ := hh
    rcases prime_piC.irreducible.isUnit_or_isUnit hu with hp'|hu'
    · exact (hp.not_isUnit hp').elim
    · obtain ⟨s,rfl⟩ := hu'
      exact ⟨↑s⁻¹,by rw [hu,mul_assoc,Units.mul_inv,mul_one]⟩
  · exact (hp.not_isUnit (isUnit_of_dvd_unit h eta_unit)).elim

theorem away_alpha : Tower.AwayUnit b := by
  intro A h2 _
  have h := congrArg A.valuation b_cube
  rw [map_pow,h2] at h
  exact pow_eq_one_iff_of_nonneg zero_le (by omega : (3:ℕ)≠0) |>.mp h

theorem away_pi : Tower.AwayUnit (1+b) := by
  intro A h2 h3
  have hη : A.valuation (b-1)=1 := by
    apply le_antisymm
    · have hb : A.valuation b ≤ 1 := le_of_eq (away_alpha A h2 h3)
      simpa only [map_one] using (A.valuation.map_sub b (1:K3)).trans
        (max_le hb (le_of_eq (map_one _)))
    · have hp : A.valuation (b^2+b+1) ≤ 1 := by
        have hb : A.valuation b ≤ 1 := le_of_eq (away_alpha A h2 h3)
        have hb2 : A.valuation (b^2) ≤ 1 := by rw [map_pow]; exact pow_le_one₀ zero_le hb
        exact (A.valuation.map_add _ _).trans (max_le
          ((A.valuation.map_add _ _).trans (max_le hb2 hb)) (by simp))
      have hmul : (b-1)*(b^2+b+1)=1 := by linear_combination b_cube
      have hv := congrArg A.valuation hmul
      rw [map_mul,map_one] at hv
      calc
        1 = A.valuation (b-1)*A.valuation (b^2+b+1) := hv.symm
        _ ≤ A.valuation (b-1)*1 := mul_le_mul_of_nonneg_left hp zero_le
        _ = _ := mul_one _
  have h := congrArg (A.valuation ∘ cubicEmb) piC_cube_mul_eta
  change A.valuation (cubicEmb (piC^3*Cubic.eta))=A.valuation (cubicEmb (3:Cubic)) at h
  rw [map_mul,map_pow,cubicEmb_piC,cubicEmb_eta,map_ofNat,map_mul,map_pow,hη,h3,mul_one] at h
  exact pow_eq_one_iff_of_nonneg zero_le (by omega : (3:ℕ)≠0) |>.mp h

end FctCube8.K12

end
end Bundled_K3CubicFactors

/- K3EvenPrime -/
section Bundled_K3EvenPrime

noncomputable section
open FctCube8 IsDedekindDomain IsDedekindDomain.HeightOneSpectrum WithZero
open FctCube8.Cubic
namespace FctCube8.K12

theorem cubic_supported_square_dvd {p x : Cubic} (hp : Prime p)
    (h2 : ¬ p ∣ (2:Cubic)) (h3 : ¬ p ∣ (3:Cubic)) (hx : p ∣ x)
    (hs : Tower.Supported (cubicEmb x)) : p^2 ∣ x := by
  let P : HeightOneSpectrum Cubic :=
    ⟨Ideal.span {p}, (Ideal.span_singleton_prime hp.ne_zero).mpr hp,
      fun h => hp.ne_zero (Ideal.span_singleton_eq_bot.mp h)⟩
  let v := P.valuation K3
  let A := v.valuationSubring
  have heq := Valuation.isEquiv_valuation_valuationSubring v
  have tv2 : v (2:K3)=1 := by
    rw [← map_ofNat (algebraMap Cubic K3) 2]
    exact (valuation_eq_one_iff_notMem (K:=K3) P).mpr (by
      change (2:Cubic) ∉ Ideal.span {p}
      rwa [Ideal.mem_span_singleton])
  have tv3 : v (3:K3)=1 := by
    rw [← map_ofNat (algebraMap Cubic K3) 3]
    exact (valuation_eq_one_iff_notMem (K:=K3) P).mpr (by
      change (3:Cubic) ∉ Ideal.span {p}
      rwa [Ideal.mem_span_singleton])
  have h2' : A.valuation 2=1 := heq.eq_one_iff_eq_one.mp tv2
  have h3' : A.valuation 3=1 := heq.eq_one_iff_eq_one.mp tv3
  obtain ⟨y,hy⟩ := hs A h2' h3'
  rw [← map_pow] at hy
  have hv : v (cubicEmb x)=v y^2 := by
    rw [← map_pow]
    exact heq.eq_iff.mpr hy
  have hvx : v (cubicEmb x)<1 := (valuation_lt_one_iff_mem (K:=K3) P x).mpr (by
    change x ∈ Ideal.span {p}
    rwa [Ideal.mem_span_singleton])
  by_cases x0 : x=0
  · rw [x0]
    exact dvd_zero _
  have hv0 : v y ≠ 0 := by
    intro h
    rw [h,zero_pow (by decide)] at hv
    exact ((map_ne_zero v).mpr ((map_ne_zero_iff cubicEmb cubicEmb_injective).mpr x0)) hv
  have hlog := WithZero.exp_log hv0
  have hval : v (cubicEmb x)=WithZero.exp (2*(v y).log) := by
    rw [hv,two_mul,exp_add,hlog,pow_two]
  have hn : 2*(v y).log < 0 := by
    rw [hval,← exp_zero] at hvx
    exact exp_lt_exp.mp hvx
  have hle : v (cubicEmb x) ≤ WithZero.exp (-2:ℤ) := by
    rw [hval,exp_le_exp]
    omega
  have hh : P.asIdeal^2 ∣ Ideal.span {x} :=
    (P.intValuation_le_pow_iff_dvd x 2).mp (by
      rw [← P.valuation_of_algebraMap (K:=K3) x]
      exact hle)
  change (Ideal.span {p})^2 ∣ Ideal.span {x} at hh
  rw [Ideal.span_singleton_pow,Ideal.span_singleton_dvd_span_singleton_iff_dvd] at hh
  exact hh

end FctCube8.K12

end
end Bundled_K3EvenPrime

/- K3SquareClass -/
section Bundled_K3SquareClass

noncomputable section
open FctCube8 FctCube8.Cubic

namespace FctCube8.K12

def BaseSquare (x : K3) : Prop := ∃ e i j k : Bool, ∃ z : K3,
    x=(-1:K3)^e.toNat*b^i.toNat*(1+b)^j.toNat*(b-1)^k.toNat*z^2

private theorem form_zero : BaseSquare 0 :=
  ⟨false,false,false,false,0,by simp⟩

private theorem form_neg {x : K3} (h : BaseSquare x) : BaseSquare (-x) := by
  obtain ⟨e,i,j,k,z,he⟩ := h
  cases e
  · refine ⟨true,i,j,k,z,?_⟩
    rw [he]
    simp only [Bool.toNat_false,Bool.toNat_true,pow_zero,pow_one,one_mul]
    ring
  · refine ⟨false,i,j,k,z,?_⟩
    rw [he]
    simp only [Bool.toNat_false,Bool.toNat_true,pow_zero,pow_one,one_mul]
    ring

private theorem form_b {x : K3} (h : BaseSquare x) : BaseSquare (b*x) := by
  obtain ⟨e,i,j,k,z,he⟩ := h
  cases i
  · refine ⟨e,true,j,k,z,?_⟩
    rw [he]
    simp only [Bool.toNat_false,Bool.toNat_true,pow_zero,pow_one,mul_one]
    ring
  · refine ⟨e,false,j,k,b*z,?_⟩
    rw [he]
    simp only [Bool.toNat_false,Bool.toNat_true,pow_zero,pow_one,mul_one]
    ring

private theorem form_pi {x : K3} (h : BaseSquare x) : BaseSquare ((1+b)*x) := by
  obtain ⟨e,i,j,k,z,he⟩ := h
  cases j
  · refine ⟨e,i,true,k,z,?_⟩
    rw [he]
    simp only [Bool.toNat_false,Bool.toNat_true,pow_zero,pow_one,mul_one]
    ring
  · refine ⟨e,i,false,k,(1+b)*z,?_⟩
    rw [he]
    simp only [Bool.toNat_false,Bool.toNat_true,pow_zero,pow_one,mul_one]
    ring

private theorem form_mul_sq {x : K3} (h : BaseSquare x) (p : K3) : BaseSquare (p^2*x) := by
  obtain ⟨e,i,j,k,z,he⟩ := h
  refine ⟨e,i,j,k,p*z,?_⟩
  rw [he]
  ring

private theorem form_div_sq {x : K3} (h : BaseSquare x) (p : K3) : BaseSquare (x/p^2) := by
  obtain ⟨e,i,j,k,z,he⟩ := h
  refine ⟨e,i,j,k,z/p,?_⟩
  rw [he,div_pow,mul_div_assoc]

private theorem form_cube_unit {x : Cubic} (hx : IsUnit x) : BaseSquare (cubicEmb x) := by
  have hn := unit_norm.mp hx
  have he : norm x=1 ∨ norm x= -1 := by omega
  have hU (u : Cubic) (hu : norm u=1) : BaseSquare (cubicEmb u) := by
    obtain ⟨y,_,hy|hy⟩ := unit_square hu
    · refine ⟨false,false,false,false,cubicEmb y,?_⟩
      simp [hy]
    · refine ⟨false,false,false,true,cubicEmb y,?_⟩
      simp [hy]
  rcases he with h|h
  · exact hU x h
  · have hh := form_neg (hU (-x) (by rw [norm_neg,h,neg_neg]))
    simpa only [map_neg,neg_neg] using hh

private theorem norm_lt_of_factor {x p y : Cubic} (h : x=p*y) (hp : ¬IsUnit p)
    (hp0 : p≠0) (hy : y≠0) : (norm y).natAbs < (norm x).natAbs := by
  have hn : (norm p).natAbs ≠ 1 := fun h => hp (unit_norm.mpr h)
  have hnpos : 0 < (norm p).natAbs :=
    Int.natAbs_pos.mpr fun h => hp0 ((norm_eq_zero_iff p).mp h)
  have hym : 0 < (norm y).natAbs :=
    Int.natAbs_pos.mpr fun h => hy ((norm_eq_zero_iff y).mp h)
  rw [h,norm_mul,Int.natAbs_mul]
  simpa only [one_mul] using Nat.mul_lt_mul_of_pos_right (show 1<(norm p).natAbs by omega) hym

theorem form_cubic_supported {x : Cubic} (hx : Tower.Supported (cubicEmb x)) :
    BaseSquare (cubicEmb x) := by
  have main (n : ℕ) : ∀ x : Cubic, (norm x).natAbs=n →
      Tower.Supported (cubicEmb x) → BaseSquare (cubicEmb x) := by
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro x hn hx
      by_cases x0 : x=0
      · subst x; simpa only [map_zero] using form_zero
      by_cases xu : IsUnit x
      · exact form_cube_unit xu
      obtain ⟨p,hp,hpx⟩ := WfDvdMonoid.exists_irreducible_factor xu x0
      have hprime := irreducible_iff_prime.mp hp
      have step (q y : Cubic) (he : x=q*y) (hq : ¬IsUnit q)
          (hq0 : q≠0) (hs : Tower.Supported (cubicEmb q)) :
          BaseSquare (cubicEmb y) := by
        have hy : y≠0 := fun h => x0 (by rw [he,h,mul_zero])
        have hlt := norm_lt_of_factor he hq hq0 hy
        rw [hn] at hlt
        apply ih _ hlt y rfl
        have hs' := hx.div hs
        rw [he,map_mul,mul_div_cancel_left₀ _
          ((map_ne_zero_iff cubicEmb cubicEmb_injective).mpr hq0)] at hs'
        exact hs'
      by_cases h2 : p ∣ (2:Cubic)
      · obtain ⟨y,hy⟩ := (prime_over_two hprime h2).trans hpx
        have hf := step alphaC y hy prime_alphaC.not_isUnit prime_alphaC.ne_zero (by
          rw [cubicEmb_alphaC]; exact away_alpha.supported)
        rw [hy,map_mul,cubicEmb_alphaC]
        exact form_b hf
      by_cases h3 : p ∣ (3:Cubic)
      · obtain ⟨y,hy⟩ := (prime_over_three hprime h3).trans hpx
        have hf := step piC y hy prime_piC.not_isUnit prime_piC.ne_zero (by
          rw [cubicEmb_piC]; exact away_pi.supported)
        rw [hy,map_mul,cubicEmb_piC]
        exact form_pi hf
      obtain ⟨y,hy⟩ := cubic_supported_square_dvd hprime h2 h3 hpx hx
      have hf := step (p^2) y hy
        (fun hu => hp.not_isUnit (isUnit_of_dvd_unit (dvd_pow_self p (by decide)) hu))
        (pow_ne_zero _ hprime.ne_zero) (by rw [map_pow]; exact Tower.supported_sq _)
      rw [hy,map_mul,map_pow]
      exact form_mul_sq hf _
  exact main (norm x).natAbs x rfl hx

theorem complete_supported_K3 (x : K3) (hx : Tower.Supported x) : BaseSquare x := by
  obtain ⟨⟨p,q⟩,hq⟩ := IsLocalization.surj (nonZeroDivisors Cubic) x
  have q0 := (mem_nonZeroDivisors_iff_ne_zero.mp q.property)
  have hm : x*cubicEmb q=cubicEmb p := hq
  have hq0 := (map_ne_zero_iff cubicEmb cubicEmb_injective).mpr q0
  have hv : Tower.Supported (cubicEmb (p*q)) := by
    have hh := hx.mul (Tower.supported_sq (cubicEmb q))
    rw [map_mul,← hm,mul_assoc,← sq]
    exact hh
  have hz := form_div_sq (form_cubic_supported hv) (cubicEmb q)
  rw [map_mul,←hm] at hz
  have hh : (x*cubicEmb q)*cubicEmb q/(cubicEmb q)^2=x := by field_simp
  rwa [hh] at hz

end FctCube8.K12

end
end Bundled_K3SquareClass

/- FctThreeOrder -/
section Bundled_FctThreeOrder

namespace FctCube8.Tower.Three
open QuadraticAlgebra
noncomputable section

def alpha : Cubic := ⟨0,1,0⟩
theorem alpha_cube : alpha^3=2 := by decide +kernel
theorem alpha_sq : alpha^2=(⟨0,0,1⟩:Cubic) := by decide +kernel

def r3 : Cubic →+* ZMod 3 where
  toFun x := (Cubic.eval (-1) x : ZMod 3)
  map_zero' := by simp [Cubic.eval]
  map_one' := by simp [Cubic.eval]
  map_add' x y := by rw [Cubic.eval_add,Int.cast_add]
  map_mul' x y := by
    have he := Cubic.eval_mul_dvd (r:= -1) (d:= 3) (by decide) x y
    have h := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mpr he
    rw [Int.cast_sub,Int.cast_mul,sub_eq_zero] at h
    exact h.symm

@[simp] theorem r3_alpha : r3 alpha = -1 := by decide +kernel

theorem r3_dvd {x : Cubic} (hx : r3 x=0) : 1+alpha ∣ x := by
  obtain ⟨a,b,c⟩ := x
  have h := (ZMod.intCast_zmod_eq_zero_iff_dvd (Cubic.eval (-1) ⟨a,b,c⟩) 3).mp hx
  obtain ⟨t,ht⟩ := h
  norm_num [Cubic.eval] at ht
  exact ⟨⟨b-c+t,c-t,t⟩,by apply FctCube8.Cubic.ext <;> simp [alpha]; omega⟩

def qmap {R S : Type} [CommRing R] [CommRing S] {d : R}
    (φ : R →+* S) (x : S) (hx : x^2=φ d) :
    QuadraticAlgebra R d 0 →+* S where
  toFun y := φ y.re+φ y.im*x
  map_zero' := by simp
  map_one' := by simp
  map_add' y z := by simp; ring
  map_mul' y z := by
    simp only [re_mul,im_mul,map_add,map_mul,zero_mul,add_zero]
    linear_combination -(φ y.im*φ z.im)*hx

@[simp] theorem qmap_base {R S : Type} [CommRing R] [CommRing S] {d : R}
    (φ : R →+* S) (x : S) (hx : x^2=φ d) (y : R) :
    qmap φ x hx (algebraMap R _ y) = φ y := by
  change φ y + φ 0*x=_
  rw [map_zero,zero_mul,add_zero]

abbrev O6 := QuadraticAlgebra Cubic (alpha-1) 0
def j : Cubic →+* O6 := algebraMap Cubic O6
def b6 : O6 := j alpha
def t6 : O6 := ⟨0,1⟩
def p6 := P b6 t6
def q6 := Q b6 t6
def d6 := D0 b6 t6
def e6 := b6*m b6 t6*h b6 t6

theorem t6_sq : t6^2=j (alpha-1) := by rw [sq]; ext <;> simp [j,t6]
theorem b6_cube : b6^3=2 := by rw [b6,←map_pow,alpha_cube,map_ofNat]
theorem pq : p6*q6=j (1+alpha) := by
  unfold p6 q6 P Q
  calc
    _ = b6*b6^3-t6^2 := by ring
    _ = _ := by rw [b6_cube,t6_sq,map_add,map_sub,map_one]; unfold b6; ring

theorem d6_eq : d6=p6*e6 := by decide +kernel

def rp : O6 →+* ZMod 3 := qmap r3 1 (by decide +kernel)
def rq : O6 →+* ZMod 3 := qmap r3 (-1) (by decide +kernel)
@[simp] theorem rp_b : rp b6 = -1 := by decide +kernel
@[simp] theorem rq_b : rq b6 = -1 := by decide +kernel
@[simp] theorem rp_t : rp t6 = 1 := by decide +kernel
@[simp] theorem rq_t : rq t6 = -1 := by decide +kernel
@[simp] theorem rp_p : rp p6 = 0 := by decide +kernel
@[simp] theorem rq_q : rq q6 = 0 := by decide +kernel
@[simp] theorem rp_q : rp q6 = -1 := by decide +kernel
@[simp] theorem rq_p : rq p6 = -1 := by decide +kernel
@[simp] theorem rp_e : rp e6 = -1 := by decide +kernel
@[simp] theorem rq_d : rq d6 = -1 := by decide +kernel

theorem re_im6 (x : O6) : x=j x.re+j x.im*t6 := by ext <;> simp [j,t6]

theorem rp_dvd {x : O6} (hx : rp x=0) : p6 ∣ x := by
  have h3 : r3 (x.re+alpha^2*x.im)=0 := by
    change r3 x.re + r3 x.im*1=0 at hx
    simpa [map_add,map_mul,map_pow] using hx
  obtain ⟨a,ha⟩ := r3_dvd h3
  have hh := congrArg j ha
  rw [map_add,map_mul,map_pow,map_mul,←pq] at hh
  refine ⟨q6*j a-j x.im,?_⟩
  calc
    _ = j x.re + j x.im*t6 := re_im6 x
    _ = p6*q6*j a-p6*j x.im := by rw [←hh]; unfold p6 P b6; ring
    _ = _ := by ring

theorem rq_dvd {x : O6} (hx : rq x=0) : q6 ∣ x := by
  have h3 : r3 (x.re-alpha^2*x.im)=0 := by
    change r3 x.re + r3 x.im*(-1)=0 at hx
    simpa [map_sub,map_mul,map_pow,sub_eq_add_neg] using hx
  obtain ⟨a,ha⟩ := r3_dvd h3
  have hh := congrArg j ha
  rw [map_sub,map_mul,map_pow,map_mul,←pq] at hh
  refine ⟨p6*j a+j x.im,?_⟩
  calc
    _ = j x.re + j x.im*t6 := re_im6 x
    _ = p6*q6*j a+q6*j x.im := by rw [←hh]; unfold q6 Q b6; ring
    _ = _ := by ring

def size6 (x : O6) : ℕ := x.norm.norm.natAbs
theorem size6_mul (x y : O6) : size6 (x*y) = size6 x * size6 y := by
  unfold size6
  rw [map_mul,Cubic.norm_mul,Int.natAbs_mul]
theorem size6_p : size6 p6 = 3 := by decide +kernel
theorem size6_q : size6 q6 = 3 := by decide +kernel

end
end FctCube8.Tower.Three

end Bundled_FctThreeOrder

/- K12Basis -/
section Bundled_K12Basis

open Module
namespace FctCube8.K12

theorem rep3 (x : K3) : ∃ r s u : ℚ, x=(r:K3)+s*b+u*b^2 := by
  let B := AdjoinRoot.powerBasis irr_PQ.ne_zero
  have hB : B.dim=3 := B.finrank.symm.trans deg3
  let e : Fin B.dim ≃ Fin 3 := finCongr hB
  let A := B.basis.reindex e
  have hv (j : Fin 3) : A j=b^j.val := by
    rw [show A=B.basis.reindex e from rfl,Basis.reindex_apply,B.basis_eq_pow]
    rfl
  have he := A.sum_repr x
  rw [Fin.sum_univ_three,hv,hv,hv] at he
  refine ⟨A.repr x 0,A.repr x 1,A.repr x 2,?_⟩
  simpa [Algebra.smul_def] using he.symm

end FctCube8.K12

end Bundled_K12Basis

/- FctThreeFrac -/
section Bundled_FctThreeFrac

namespace FctCube8.Tower.Three
open QuadraticAlgebra K12
noncomputable section

section Abstract
variable {R K : Type} [CommRing R] [CommRing K]

def Fractions (F : R →+* K) : Prop :=
  ∀ x : K, ∃ a b : R, b ≠ 0 ∧ F a = x*F b

def qembed {d : R} {D : K} (F : R →+* K) (h : F d=D) :
    QuadraticAlgebra R d 0 →+* QuadraticAlgebra K D 0 where
  toFun z := ⟨F z.re,F z.im⟩
  map_zero' := by ext <;> simp
  map_one' := by ext <;> simp
  map_add' x y := by ext <;> simp
  map_mul' x y := by ext <;> simp [h]

theorem qembed_inj {d : R} {D : K} {F : R →+* K} (h : F d=D)
    (hi : Function.Injective F) : Function.Injective (qembed F h) := by
  intro x y hxy
  exact QuadraticAlgebra.ext (hi (congrArg QuadraticAlgebra.re hxy))
    (hi (congrArg QuadraticAlgebra.im hxy))

theorem qembed_frac [NoZeroDivisors R] {d : R} {D : K} {F : R →+* K}
    (h : F d=D) (hf : Fractions F) : Fractions (qembed F h) := by
  intro x
  obtain ⟨a,b,hb,ha⟩ := hf x.re
  obtain ⟨c,e,he,hc⟩ := hf x.im
  refine ⟨⟨a*e,c*b⟩,⟨b*e,0⟩,fun hz => mul_ne_zero hb he (congrArg QuadraticAlgebra.re hz),?_⟩
  ext
  · change F (a*e)=x.re*F (b*e)+D*x.im*F 0
    rw [map_mul,map_mul,ha,map_zero]; ring
  · change F (c*b)=x.re*F 0+x.im*F (b*e)+0*x.im*F 0
    rw [map_mul,map_mul,hc,map_zero]; ring

end Abstract

def emb3 : Cubic →+* K3 where
  toFun x := (x.a:K3)+x.b*b+x.c*b^2
  map_zero' := by simp
  map_one' := by simp
  map_add' x y := by simp; ring
  map_mul' x y := by
    simp only [Cubic.mul_a,Cubic.mul_b,Cubic.mul_c,Int.cast_add,Int.cast_mul,Int.cast_ofNat]
    linear_combination -((x.b:K3)*y.c + x.c*y.b + x.c*y.c*b)*b_cube

@[simp] theorem emb3_alpha : emb3 alpha=b := by simp [emb3,alpha]
@[simp] theorem emb3_scalar (a : ℤ) : emb3 (Cubic.scalar a)=(a:K3) := by
  simp [emb3,Cubic.scalar]

theorem emb3_inj : Function.Injective emb3 := by
  intro x y he
  have hs := congrArg emb3 (Cubic.mul_adj (x-y))
  rw [map_mul,map_sub,he,sub_self,zero_mul,emb3_scalar] at hs
  have hn : (x-y).norm=0 := by exact_mod_cast hs.symm
  exact sub_eq_zero.mp ((Cubic.norm_eq_zero_iff _).mp hn)

theorem emb3_frac : Fractions emb3 := by
  intro x
  obtain ⟨r,s,u,rfl⟩ := rep3 x
  let d : ℤ := r.den*s.den*u.den
  have hd : d ≠ 0 := by
    unfold d
    exact mul_ne_zero (mul_ne_zero (Int.ofNat_ne_zero.mpr r.den_ne_zero)
      (Int.ofNat_ne_zero.mpr s.den_ne_zero)) (Int.ofNat_ne_zero.mpr u.den_ne_zero)
  refine ⟨⟨r.num*s.den*u.den,s.num*r.den*u.den,u.num*r.den*s.den⟩, Cubic.scalar d,
    fun he => hd (congrArg Cubic.a he),?_⟩
  rw [emb3_scalar]
  simp only [emb3,RingHom.coe_mk,MonoidHom.coe_mk,OneHom.coe_mk,d,Int.cast_mul,
    Int.cast_natCast,Rat.cast_def]
  have hr : (r.den:K3) ≠ 0 := by exact_mod_cast r.den_ne_zero
  have hs : (s.den:K3) ≠ 0 := by exact_mod_cast s.den_ne_zero
  have hu : (u.den:K3) ≠ 0 := by exact_mod_cast u.den_ne_zero
  field_simp

theorem emb3_eta : emb3 (alpha-1)=b-1 := by simp

def emb6 : O6 →+* K6 := qembed emb3 emb3_eta
theorem emb6_inj : Function.Injective emb6 := qembed_inj emb3_eta emb3_inj

local instance : IsDomain Cubic := Function.Injective.isDomain emb3 emb3_inj
instance domain6 : IsDomain O6 := Function.Injective.isDomain emb6 emb6_inj

theorem emb6_frac : Fractions emb6 := qembed_frac emb3_eta emb3_frac

@[simp] theorem emb6_b : emb6 b6=f b := by
  ext
  · exact emb3_alpha
  · exact map_zero emb3
@[simp] theorem emb6_t : emb6 t6=t := by
  ext
  · exact map_zero emb3
  · exact map_one emb3
@[simp] theorem emb6_d : emb6 d6=K12.D0 := by
  simp [map_ofNat,d6,Tower.D0,K12.D0]

theorem size6_pos {x : O6} (hx : x ≠ 0) : 0 < size6 x := by
  apply Int.natAbs_pos.mpr
  intro h
  have hn := (Cubic.norm_eq_zero_iff _).mp h
  have he := QuadraticAlgebra.algebraMap_norm_eq_mul_star x
  rw [hn,map_zero] at he
  rcases mul_eq_zero.mp he.symm with h|h
  · contradiction
  · exact hx (by simpa using congrArg star h)

abbrev O12 := QuadraticAlgebra O6 d6 0
def k : O6 →+* O12 := algebraMap O6 O12
def w12 : O12 := ⟨0,1⟩
def b12 := k b6
def t12 := k t6
def emb12 : O12 →+* K12F := qembed emb6 emb6_d
theorem emb12_inj : Function.Injective emb12 := qembed_inj emb6_d emb6_inj
theorem emb12_frac : Fractions emb12 := qembed_frac emb6_d emb6_frac
instance domain12 : IsDomain O12 := Function.Injective.isDomain emb12 emb12_inj

@[simp] theorem emb12_base (a : O6) : emb12 (k a)=g (emb6 a) := by
  apply QuadraticAlgebra.ext
  · rfl
  · exact map_zero emb6
@[simp] theorem emb12_w : emb12 w12=w0 := by
  apply QuadraticAlgebra.ext
  · exact map_zero emb6
  · exact map_one emb6
@[simp] theorem emb12_b : emb12 b12=g (f b) := by rw [b12,emb12_base,emb6_b]
@[simp] theorem emb12_t : emb12 t12=g t := by rw [t12,emb12_base,emb6_t]

end
end FctCube8.Tower.Three

end Bundled_FctThreeFrac

/- FctThreeNorm -/
section Bundled_FctThreeNorm

namespace FctCube8.Tower.Three
open K12
noncomputable section

private theorem primitive6 (π : O6) (hπ : size6 π=3)
    {C : O6} {x y z : K6} (hz : z≠0)
    (he : emb6 C * z^2 = x^2-K12.D0*y^2) :
    ∃ X Y Z : O6, C*Z^2=X^2-d6*Y^2 ∧ ¬ (π ∣ X ∧ π ∣ Y ∧ π ∣ Z) := by
  have hπ0 : π≠0 := by
    intro h0
    rw [h0] at hπ
    exact (by decide +kernel : size6 0 ≠ 3) hπ
  have aux (n : ℕ) : ∀ X Y Z : O6, Z≠0 → size6 Z ≤ n → C*Z^2=X^2-d6*Y^2 →
      ∃ X Y Z : O6, C*Z^2=X^2-d6*Y^2 ∧ ¬ (π ∣ X ∧ π ∣ Y ∧ π ∣ Z) := by
    induction n with
    | zero =>
      intro X Y Z hZ hsz _
      exact ((size6_pos hZ).not_ge hsz).elim
    | succ n ih =>
      intro X Y Z hZ hsz he'
      by_cases hall : π ∣ X ∧ π ∣ Y ∧ π ∣ Z
      · obtain ⟨⟨a,rfl⟩,⟨c,rfl⟩,⟨b,rfl⟩⟩ := hall
        have hb := right_ne_zero_of_mul hZ
        have hb' := size6_pos hb
        rw [size6_mul,hπ] at hsz
        apply ih a c b hb (by omega)
        apply mul_left_cancel₀ (pow_ne_zero 2 hπ0)
        linear_combination he'
      · exact ⟨X,Y,Z,he',hall⟩
  obtain ⟨a,b,hb,ha⟩ := emb6_frac (x/z)
  obtain ⟨c,d,hd,hc⟩ := emb6_frac (y/z)
  apply aux (size6 (b*d)) (a*d) (c*b) (b*d) (mul_ne_zero hb hd) le_rfl
  apply emb6_inj
  rw [map_mul,map_sub,map_mul,emb6_d,map_pow,map_pow,map_pow,map_mul,map_mul,map_mul,ha,hc]
  field_simp
  linear_combination (emb6 b)^2*(emb6 d)^2*he

private theorem aniso : ∀ x y : ZMod 3, x^2-(-1)*y^2=0 → x=0 ∧ y=0 := by decide +kernel

private theorem no_Q {C : O6} (hC : rq C ≠ 0)
    {x y z : K6} (hz : z ≠ 0) (he : emb6 (q6*C)*z^2=x^2-K12.D0*y^2) : False := by
  obtain ⟨X,Y,Z,H,hprim⟩ := primitive6 q6 size6_q hz he
  have hq : q6 ≠ 0 := by decide +kernel
  have h := congrArg rq H
  rw [map_mul,map_mul,rq_q,zero_mul,zero_mul,map_sub,map_pow,map_mul,rq_d,map_pow] at h
  obtain ⟨hX,hY⟩ := aniso _ _ h.symm
  obtain ⟨a,rfl⟩ := rq_dvd hX
  obtain ⟨b,rfl⟩ := rq_dvd hY
  have hZ : C*Z^2=q6*(a^2-d6*b^2) := by
    apply mul_left_cancel₀ hq
    linear_combination H
  have h' := congrArg rq hZ
  rw [map_mul,map_pow,map_mul,rq_q,zero_mul] at h'
  have hz0 : rq Z=0 := sq_eq_zero_iff.mp ((mul_eq_zero.mp h').resolve_left hC)
  exact hprim ⟨dvd_mul_right _ _,dvd_mul_right _ _,rq_dvd hz0⟩

private theorem no_P0 {C : O6} (hC : rp C = -1)
    {x y z : K6} (hz : z ≠ 0) (he : emb6 C*z^2=x^2-K12.D0*y^2) : False := by
  obtain ⟨X,Y,Z,H,hprim⟩ := primitive6 p6 size6_p hz he
  have hp : p6 ≠ 0 := by decide +kernel
  rw [d6_eq] at H
  have h := congrArg rp H
  rw [map_mul,hC,map_pow,map_sub,map_pow,map_mul,map_mul,rp_p,zero_mul,zero_mul,sub_zero] at h
  obtain ⟨hX,hZ⟩ := aniso (rp X) (rp Z) (sub_eq_zero.mpr h.symm)
  obtain ⟨a,rfl⟩ := rp_dvd hX
  obtain ⟨b,rfl⟩ := rp_dvd hZ
  have hY : e6*Y^2=p6*(a^2-C*b^2) := by
    apply mul_left_cancel₀ hp
    linear_combination H
  have h' := congrArg rp hY
  rw [map_mul,rp_e,map_pow,map_mul,rp_p,zero_mul] at h'
  have hy0 : rp Y=0 := sq_eq_zero_iff.mp ((mul_eq_zero.mp h').resolve_left (by decide))
  exact hprim ⟨dvd_mul_right _ _,rp_dvd hy0,dvd_mul_right _ _⟩

private theorem no_P1 {C : O6} (hC : rp C = -1)
    {x y z : K6} (hz : z ≠ 0) (he : emb6 (p6*C)*z^2=x^2-K12.D0*y^2) : False := by
  obtain ⟨X,Y,Z,H,hprim⟩ := primitive6 p6 size6_p hz he
  have hp : p6 ≠ 0 := by decide +kernel
  rw [d6_eq] at H
  have h := congrArg rp H
  rw [map_mul,map_mul,rp_p,zero_mul,zero_mul,map_sub,map_pow,map_mul,map_mul,rp_p,zero_mul,
    zero_mul,sub_zero] at h
  obtain ⟨a,rfl⟩ := rp_dvd (sq_eq_zero_iff.mp h.symm)
  have he' : C*Z^2=p6*a^2-e6*Y^2 := by
    apply mul_left_cancel₀ hp
    linear_combination H
  have h' := congrArg rp he'
  rw [map_mul,hC,map_pow,map_sub,map_mul,rp_p,zero_mul,map_mul,rp_e,map_pow] at h'
  have he'' : (rp Y)^2-(-1)*(rp Z)^2=0 := by linear_combination -h'
  obtain ⟨hy0,hz0⟩ := aniso _ _ he''
  exact hprim ⟨dvd_mul_right _ _,rp_dvd hy0,rp_dvd hz0⟩

private theorem rq_class6 (e i p u v k : Bool) :
    rq (class6 b6 t6 e i p false u v k) ≠ 0 := by
  simp only [class6,P,Q,m,B,h,map_mul,map_pow,map_add,map_sub,map_neg,map_one,
    map_ofNat,rq_b,rq_t]
  revert e i p u v k
  decide +kernel

private theorem rp_class6 (e i u v k : Bool) (hpar : (e ^^ i ^^ v) ≠ false) :
    rp (class6 b6 t6 e i false false u v k) = -1 := by
  simp only [class6,P,Q,m,B,h,map_mul,map_pow,map_add,map_sub,map_neg,map_one,
    map_ofNat,rp_b,rp_t]
  revert e i u v k
  decide +kernel

theorem norm_filter {e i p q u v k : Bool} {x y z : K6} (hz : z ≠ 0)
    (he : class6 (f b) t e i p q u v k*z^2=x^2-K12.D0*y^2) :
    q=false ∧ (e ^^ i ^^ v)=false := by
  have he' : emb6 (class6 b6 t6 e i p q u v k)*z^2=x^2-K12.D0*y^2 := by
    simpa only [class6,P,Q,m,B,h,map_mul,map_pow,map_add,map_sub,map_neg,map_one,
      map_ofNat,emb6_b,emb6_t] using he
  have hq : q=false := by
    cases q
    · rfl
    rw [show class6 b6 t6 e i p true u v k=q6*class6 b6 t6 e i p false u v k by
      simp only [class6,q6,Bool.toNat_true,Bool.toNat_false,pow_one,pow_zero]; ring] at he'
    exact (no_Q (rq_class6 e i p u v k) hz he').elim
  subst q
  refine ⟨rfl,?_⟩
  by_contra hpar
  have hp := rp_class6 e i u v k hpar
  cases p
  · exact no_P0 hp hz he'
  rw [show class6 b6 t6 e i true false u v k=p6*class6 b6 t6 e i false false u v k by
    simp only [class6,p6,Bool.toNat_true,Bool.toNat_false,pow_one,pow_zero]; ring] at he'
  exact no_P1 hp hz he'

end
end FctCube8.Tower.Three

end Bundled_FctThreeNorm

/- FctTowerCanonical -/
section Bundled_FctTowerCanonical

namespace FctCube8.K12

theorem complete6 (h3 : Tower.Complete3 b) : Tower.Complete6 (f b) t :=
  Tower.complete6 b q6 b_cube rfl h3

theorem complete12 (h3 : Tower.Complete3 b) (hfilter : Tower.NormFilter6 (f b) t) :
    Tower.Complete12 (g (f b)) (g t) w0 :=
  Tower.tower12 b q6 q12 real3 b_cube rfl rfl h3 hfilter

theorem complete_supported_K6 : Tower.Complete6 (f b) t :=
  complete6 complete_supported_K3

theorem complete_supported_K12 : Tower.Complete12 (g (f b)) (g t) w0 :=
  complete12 complete_supported_K3 (fun hz he => Tower.Three.norm_filter hz he)

end FctCube8.K12

end Bundled_FctTowerCanonical

/- FctSignRoot -/
section Bundled_FctSignRoot

namespace FctCube8.K12

set_option maxHeartbeats 900000 in
theorem root_sign_direct : ∀ δ : K12F, Tower.SignMask (K:=K12F) (g (f b)) (g t) w0 δ :=
  @Tower.RealTower.sign_mask K3 K6 K12F inferInstance inferInstance inferInstance
    f g b q6 q12 real3 realTower

end FctCube8.K12

end Bundled_FctSignRoot

/- FctRankGivenThree -/
section Bundled_FctRankGivenThree

namespace FctCube8.K12

theorem ranks_given_three [DecidableEq K12F]
    (h3 : ∀ δ : K12F, (δ=Tower.gamma7 (g (f b)) (g t) w0 ∨
      δ=Tower.gamma9 (g (f b)) (g t) w0) → Tower.ThreeMask (g (f b)) (g t) w0 δ) :
    ∀ δ : K12F, (δ=Tower.gamma7 (g (f b)) (g t) w0 ∨ δ=Tower.gamma9 (g (f b)) (g t) w0) →
      Tower.PrimaryCut (g (f b)) (g t) w0 δ → Tower.DualCut (g (f b)) (g t) w0 δ →
      Tower.RankIndex δ :=
  @Tower.rank_from_masks K12F inferInstance number12 inferInstance
    (g (f b)) (g t) w0 real12 (Tower.tower_rels b q6 q12 b_cube rfl rfl)
    complete_supported_K12 h3 root_sign_direct

end FctCube8.K12

end Bundled_FctRankGivenThree
