import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.FreeModule.StrongRankCondition
import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Conjectures.Goldbach.FctCube8.P08
import Conjectures.Goldbach.FctCube8.P01
import Mathlib.RingTheory.Valuation.LocalSubring
import Mathlib.Tactic.FieldSimp

/- C31Rank -/
section Bundled_C31Rank

namespace FctCube8.C31

local instance : Fact (Nat.Prime 31) := ⟨by decide⟩

abbrev F := ZMod 31
abbrev V := Fin 5 → F

structure DigitTower (G : Type*) [AddCommGroup G] where
  S : ℕ → AddSubgroup (G × V)
  zero : ∀ {k : ℕ} {v : V}, ((0 : G),v) ∈ S k → v=0
  step : ∀ {k : ℕ} {g : G} {v : V}, (g,v) ∈ S k → ((31 : ℤ) • g,v) ∈ S (k+1)

namespace DigitTower

variable {G : Type*} [AddCommGroup G] (T : DigitTower G)

theorem raise_digit {x : G} {u : V} (hx : (x,u) ∈ T.S 0) (k : ℕ) :
    ∃ y : G, (y,u) ∈ T.S k := by
  induction k with
  | zero => exact ⟨x,hx⟩
  | succ k ih =>
    obtain ⟨y,hy⟩ := ih
    exact ⟨_, T.step hy⟩

private theorem zsmul_vec (a : ℤ) (u : V) : a • u = (a : F) • u := by
  ext i
  exact zsmul_eq_mul (u i) a

private theorem cast_rel {k : ℕ} {x1 x2 x3 x4 x5 : G} {u1 u2 u3 u4 u5 : V} {a b c d e : ℤ}
    (h1 : (x1,u1) ∈ T.S k) (h2 : (x2,u2) ∈ T.S k) (h3 : (x3,u3) ∈ T.S k)
    (h4 : (x4,u4) ∈ T.S k) (h5 : (x5,u5) ∈ T.S k)
    (he : a • x1+b • x2+c • x3+d • x4+e • x5=0) :
    (a:F) • u1+(b:F) • u2+(c:F) • u3+(d:F) • u4+(e:F) • u5=0 := by
  have h := (T.S k).add_mem ((T.S k).add_mem ((T.S k).add_mem ((T.S k).add_mem
    ((T.S k).zsmul_mem h1 a) ((T.S k).zsmul_mem h2 b)) ((T.S k).zsmul_mem h3 c))
    ((T.S k).zsmul_mem h4 d)) ((T.S k).zsmul_mem h5 e)
  change (a • x1+b • x2+c • x3+d • x4+e • x5,a • u1+b • u2+c • u3+d • u4+e • u5) ∈ T.S k at h
  rw [he] at h
  simpa only [zsmul_vec] using T.zero h

private theorem descend {u1 u2 u3 u4 u5 : V}
    (hind : ∀ a b c d e : F, a • u1+b • u2+c • u3+d • u4+e • u5=0 →
      a=0 ∧ b=0 ∧ c=0 ∧ d=0 ∧ e=0) (N : ℕ) :
    ∀ {k : ℕ} {x1 x2 x3 x4 x5 : G} {a b c d e : ℤ},
      (x1,u1) ∈ T.S k → (x2,u2) ∈ T.S k → (x3,u3) ∈ T.S k →
      (x4,u4) ∈ T.S k → (x5,u5) ∈ T.S k → a • x1+b • x2+c • x3+d • x4+e • x5=0 →
      a.natAbs+b.natAbs+c.natAbs+d.natAbs+e.natAbs ≤ N →
      a=0 ∧ b=0 ∧ c=0 ∧ d=0 ∧ e=0 := by
  induction N with
  | zero =>
    intro k x1 x2 x3 x4 x5 a b c d e _ _ _ _ _ _ hn
    omega
  | succ N ih =>
    intro k x1 x2 x3 x4 x5 a b c d e h1 h2 h3 h4 h5 he hn
    obtain ⟨ha,hb,hc,hd,he0⟩ := hind _ _ _ _ _ (T.cast_rel h1 h2 h3 h4 h5 he)
    obtain ⟨a',ea⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 31).mp ha
    obtain ⟨b',eb⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 31).mp hb
    obtain ⟨c',ec⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 31).mp hc
    obtain ⟨d',ed⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 31).mp hd
    obtain ⟨e',ee⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 31).mp he0
    have he' : a' • (31:ℤ) • x1+b' • (31:ℤ) • x2+c' • (31:ℤ) • x3+
        d' • (31:ℤ) • x4+e' • (31:ℤ) • x5=0 := by
      simp only [smul_smul,mul_comm a',mul_comm b',mul_comm c',mul_comm d',mul_comm e']
      simpa only [ea,eb,ec,ed,ee,Nat.cast_ofNat] using he
    have hn' : a'.natAbs+b'.natAbs+c'.natAbs+d'.natAbs+e'.natAbs ≤ N := by
      simp only [ea,eb,ec,ed,ee,Int.natAbs_mul] at hn
      norm_num at hn
      omega
    obtain ⟨ha',hb',hc',hd',he'⟩ :=
      ih (T.step h1) (T.step h2) (T.step h3) (T.step h4) (T.step h5) he' hn'
    simp [ea,eb,ec,ed,ee,ha',hb',hc',hd',he']

theorem independent {x1 x2 x3 x4 x5 : G} {u1 u2 u3 u4 u5 : V} {k : ℕ}
    (h1 : (x1,u1) ∈ T.S k) (h2 : (x2,u2) ∈ T.S k) (h3 : (x3,u3) ∈ T.S k)
    (h4 : (x4,u4) ∈ T.S k) (h5 : (x5,u5) ∈ T.S k)
    (hind : ∀ a b c d e : F, a • u1+b • u2+c • u3+d • u4+e • u5=0 →
      a=0 ∧ b=0 ∧ c=0 ∧ d=0 ∧ e=0) :
    LinearIndependent ℤ ![x1,x2,x3,x4,x5] := by
  apply Fintype.linearIndependent_iff.mpr
  intro g hg i
  rw [Fin.sum_univ_five] at hg
  change g 0 • x1+g 1 • x2+g 2 • x3+g 3 • x4+g 4 • x5=0 at hg
  obtain ⟨ha,hb,hc,hd,he⟩ := T.descend hind _ h1 h2 h3 h4 h5 hg le_rfl
  fin_cases i
  · exact ha
  · exact hb
  · exact hc
  · exact hd
  · exact he

variable [Module.Finite ℤ G]

theorem rank_le_four (hr : Module.finrank ℤ G ≤ 4)
    {x1 x2 x3 x4 x5 : G} {u1 u2 u3 u4 u5 : V} {k : ℕ}
    (h1 : (x1,u1) ∈ T.S k) (h2 : (x2,u2) ∈ T.S k) (h3 : (x3,u3) ∈ T.S k)
    (h4 : (x4,u4) ∈ T.S k) (h5 : (x5,u5) ∈ T.S k)
    (hind : ∀ a b c d e : F, a • u1+b • u2+c • u3+d • u4+e • u5=0 →
      a=0 ∧ b=0 ∧ c=0 ∧ d=0 ∧ e=0) : False := by
  have hge := (T.independent h1 h2 h3 h4 h5 hind).fintype_card_le_finrank
  rw [Fintype.card_fin] at hge
  omega

end DigitTower

structure Slot (G : Type*) [AddCommGroup G] where
  S : ℕ → AddSubgroup (G × F)
  zero : ∀ {k v}, ((0:G),v) ∈ S k → v=0
  step : ∀ {k g v}, (g,v) ∈ S k → ((31:ℤ) • g,v) ∈ S (k+1)

namespace Slot
variable {G : Type*} [AddCommGroup G]

def tower (L : Fin 5 → Slot G) : DigitTower G where
  S k :=
    { carrier := {p | ∀ i, (p.1,p.2 i) ∈ (L i).S k}
      zero_mem' := fun i => ((L i).S k).zero_mem, add_mem' := fun h h' i => ((L i).S k).add_mem (h i) (h' i)
      neg_mem' := fun h i => ((L i).S k).neg_mem (h i) }
  zero h := funext fun i => (L i).zero (h i)
  step h i := (L i).step (h i)

theorem mem_tower (L : Fin 5 → Slot G) {g : G} {v : V} {k : ℕ} :
    (g,v) ∈ (tower L).S k ↔ ∀ i, (g,v i) ∈ (L i).S k := Iff.rfl

end Slot
end FctCube8.C31

end Bundled_C31Rank

/- C31Matrix -/
section Bundled_C31Matrix

namespace FctCube8.C31
namespace Test
local instance : Fact (Nat.Prime 31) := ⟨by decide⟩

structure Row where
  a : F
  b : F
  c : F
  d : F
  e : F
  deriving DecidableEq

def Row.atV (r : Row) (a b c d e : F) := r.a*a+r.b*b+r.c*c+r.d*d+r.e*e
def combine (r s t u v w : Row) : Row :=
  ⟨w.atV r.a s.a t.a u.a v.a, w.atV r.b s.b t.b u.b v.b, w.atV r.c s.c t.c u.c v.c,
    w.atV r.d s.d t.d u.d v.d, w.atV r.e s.e t.e u.e v.e⟩

def cert (r s t u v p q l m n : Row) : Bool :=
  decide (combine r s t u v p = ⟨1,0,0,0,0⟩) &&
  decide (combine r s t u v q = ⟨0,1,0,0,0⟩) &&
  decide (combine r s t u v l = ⟨0,0,1,0,0⟩) &&
  decide (combine r s t u v m = ⟨0,0,0,1,0⟩) &&
  decide (combine r s t u v n = ⟨0,0,0,0,1⟩)

def Full (r s t u v : Row) : Prop :=
  ∀ a b c d e : F, r.atV a b c d e=0 → s.atV a b c d e=0 → t.atV a b c d e=0 →
    u.atV a b c d e=0 → v.atV a b c d e=0 → a=0 ∧ b=0 ∧ c=0 ∧ d=0 ∧ e=0

theorem full {r s t u v : Row} (p q l m n : Row) (h : cert r s t u v p q l m n = true) :
    Full r s t u v := by
  simp only [cert,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨h1,h2⟩,h3⟩,h4⟩,h5⟩ := h
  intro a b c d e hr hs ht hu hv
  have hc (w : Row) : (combine r s t u v w).atV a b c d e=0 := by
    simp only [combine,Row.atV] at hr hs ht hu hv ⊢
    linear_combination w.a*hr+w.b*hs+w.c*ht+w.d*hu+w.e*hv
  exact ⟨by simpa [h1,Row.atV] using hc p,by simpa [h2,Row.atV] using hc q,
    by simpa [h3,Row.atV] using hc l,by simpa [h4,Row.atV] using hc m,
    by simpa [h5,Row.atV] using hc n⟩

structure Pair where
  re : Row
  im : Row

structure Profile where
  r : Row
  p : Pair
  q : Pair
  s : Pair
  t : Pair

def Solid (r : Row) (p q : Pair) : Prop := Full r p.re p.im q.re q.im

structure Pass (A : Profile) : Prop where
  rpq : Solid A.r A.p A.q
  rps : Solid A.r A.p A.s
  rpt : Solid A.r A.p A.t
  rqs : Solid A.r A.q A.s
  rqt : Solid A.r A.q A.t
  rst : Solid A.r A.s A.t
  pqs : Solid A.p.re A.q A.s
  pqt : Solid A.p.re A.q A.t
  pst : Solid A.p.re A.s A.t
  qst : Solid A.q.re A.s A.t

end Test
end FctCube8.C31

end Bundled_C31Matrix

/- C31Site -/
section Bundled_C31Site

namespace FctCube8.C31.Test

abbrev Z := Q3 (ZMod 961)
abbrev E := Q3 F

structure Site where
  b : Z
  t : Z
  w : Z
  γ : Z
  P : Z × Z
  Q : Z × Z
  S : Z × Z
  T : Z × Z
  R : Z × Z
  A : Z
  C : Z
  D : Z
  H : Z
  p : Z
  q : Z
  s : Z
  u : Z
  inf : Z
  fin : Z

structure Steps where
  p : List Z
  q : List Z
  s : List Z
  u : List Z

namespace Site
open Cal

noncomputable def geometric (J : Site) (κ : Z) : Bool :=
  decide (J.b^3=2 ∧ J.t^2=J.b-1 ∧ J.w^2=J.b-J.b^2+2*J.t) &&
  unit Q3.red J.γ && unit Q3.red J.D && good J.γ J.R && unit Q3.red J.R.2 &&
  unit Q3.red (J.D*J.R.1+J.H) &&
  decide (J.A*J.R.1 - 12*J.R.2 + J.C = κ*(J.D*J.R.1+J.H)) &&
  decide (Q3.red (J.D*J.γ*J.inf)=12) &&
  decide (Q3.red (((J.A-κ*J.D)*2*J.γ*J.R.2-12*df J.R.1)*J.fin) =
    Q3.red (J.D*J.R.1+J.H))

noncomputable def checked (J : Site) (κ : Z) (L : Steps) : Bool :=
  J.geometric κ &&
  calibrate Q3.red J.γ J.P L.p J.p && calibrate Q3.red J.γ J.Q L.q J.q &&
  calibrate Q3.red J.γ J.S L.s J.s && calibrate Q3.red J.γ J.T L.u J.u

def M (J : Site) (finite : Bool) := if finite then J.fin else J.inf

def row (J : Site) (π : E →+ F) (finite : Bool) : Row :=
  ⟨π (Q3.red J.p),π (Q3.red J.q),π (Q3.red J.s),π (Q3.red J.u),π (Q3.red (J.M finite))⟩

def pair (J : Site) (finite : Bool) : Pair :=
  ⟨J.row Q3.reAddHom finite,J.row Q3.imAddHom finite⟩

def profile (J K L M N : Site) (finite : Bool) : Profile :=
  ⟨J.row Q3.reAddHom finite,K.pair finite,L.pair finite,M.pair finite,N.pair finite⟩

end Site
end FctCube8.C31.Test

end Bundled_C31Site

/- C31Pencil -/
section Bundled_C31Pencil

namespace FctCube8.C31

structure Pencil (R : Type*) where
  A : R
  C : R
  D : R
  E : R
  h : R

namespace Pencil

variable {R S : Type*} [CommRing R] [CommRing S]

def map (p : Pencil R) (f : R →+* S) : Pencil S :=
  ⟨f p.A,f p.C,f p.D,f p.E,f p.h⟩

def Valid (p : Pencil R) (γ : R) : Prop :=
  p.D*p.h+p.E=0 ∧ γ*(p.A*p.h+p.C)^2=144*(p.h^3+2*p.h^2+2*p.h)

def B (p : Pencil R) (s t : R) := t*p.A-s*p.D
def J (p : Pencil R) (s t : R) := t*p.C-s*p.E
def lin (p : Pencil R) (γ s t : R) := (288+144*p.h)*t^2-γ*(p.B s t)^2
def constant (p : Pencil R) (γ s t : R) :=
  288*t^2-2*γ*(p.B s t)*(p.J s t)+p.h*(p.lin γ s t)
def discr (p : Pencil R) (γ s t : R) := (p.lin γ s t)^2-576*t^2*(p.constant γ s t)
def Root (p : Pencil R) (γ s t x : R) :=
  144*t^2*x^2+p.lin γ s t*x+p.constant γ s t=0

def Fiber (p : Pencil R) (γ s t x y : R) : Prop :=
  p.Root γ s t x ∧ 12*t*y=p.B s t*x+p.J s t

variable {p : Pencil R} {γ s t x y : R}

theorem factor (hp : p.Valid γ) (s t x : R) :
    144*t^2*(x^3+2*x^2+2*x)-γ*(p.B s t*x+p.J s t)^2 =
      (x-p.h)*(144*t^2*x^2+p.lin γ s t*x+p.constant γ s t) := by
  have hp' : p.B s t*p.h+p.J s t=t*(p.A*p.h+p.C) := by
    unfold B J
    linear_combination -s*hp.1
  calc
    _ = (x-p.h)*(144*t^2*x^2+p.lin γ s t*x+p.constant γ s t) +
        (144*t^2*(p.h^3+2*p.h^2+2*p.h)-γ*(p.B s t*p.h+p.J s t)^2) := by
      unfold constant lin
      ring
    _ = _ := by rw [hp']; linear_combination -t^2*hp.2

theorem root_of_point [IsDomain R] (hp : p.Valid γ) (hx : x≠p.h)
    (he : γ*y^2=x^3+2*x^2+2*x) (hy : 12*t*y=p.B s t*x+p.J s t) :
    p.Root γ s t x := by
  apply (mul_eq_zero.mp (show (x-p.h)*(144*t^2*x^2+p.lin γ s t*x+p.constant γ s t)=0
    from ?_)).resolve_left (sub_ne_zero.mpr hx)
  rw [← factor hp,← hy,← he]
  ring

theorem equation [IsDomain R] [CharZero R] (hp : p.Valid γ) (ht : t ≠ 0)
    (he : p.Fiber γ s t x y) : γ*y^2=x^3+2*x^2+2*x := by
  obtain ⟨hr,hy⟩ := he
  unfold Root at hr
  have h := factor hp s t x
  rw [hr,mul_zero,← hy] at h
  apply mul_left_cancel₀ (mul_ne_zero (by norm_num : (144:R)≠0) (pow_ne_zero 2 ht))
  linear_combination -h

end Pencil
end FctCube8.C31

end Bundled_C31Pencil

/- C31Chart -/
section Bundled_C31Chart

namespace FctCube8.C31
open FctCube8.C5 (num den lead)

variable {O E : Type*} [CommRing O] [Field E]

structure Chart (G O E : Type*) [AddCommGroup G] [CommRing O] [Field E] where
  ρ : O →+* E
  char31 : (31:E)=0
  local_unit : ∀ {x}, ρ x ≠ 0 → IsUnit x
  D : O
  Dunit : ρ D≠0
  represents : G → O → O → Prop
  origin : represents 0 0 0
  trivial : ∀ {x u}, represents 0 x u → x=0
  neg : ∀ {g x u}, represents g x u → represents (-g) (-x) (-u)
  equation : ∀ {g x u}, represents g x u → D*u=x^3+2*x^2*u+2*x*u^2
  chord : ∀ {g h x u y v a b c}, represents g x u → represents h y v →
    IsUnit (den D y u v) → a*den D y u v=num x u y →
    b=u-a*x → IsUnit (lead a) → c*lead a=2*b*(1+2*a) →
    represents (g+h) (x+y+c) (a*(x+y+c)-b)

namespace Chart
variable {G : Type*} [AddCommGroup G] (L : Chart G O E)

theorem cubic {g : G} {t u : O} (h : L.represents g t u) (ht : L.ρ t=0) :
    t^3 ∣ u := by
  have hu : IsUnit (L.D-2*t^2-2*t*u) := by
    apply L.local_unit
    simpa [ht] using L.Dunit
  obtain ⟨a,ha⟩ := hu.exists_right_inv
  refine ⟨a, ?_⟩
  calc
    u = u*((L.D-2*t^2-2*t*u)*a) := by rw [ha,mul_one]
    _ = t^3*a := by linear_combination a * L.equation h

theorem add_cubic {g h : G} {p x y u v : O}
    (hp : L.ρ p=0) (hg : L.represents g (p*x) u) (hh : L.represents h (p*y) v) :
    ∃ c w : O, L.represents (g+h) (p*(x+y+p^2*c)) w := by
  have hu : p^3 ∣ u := dvd_trans (by rw [mul_pow]; exact dvd_mul_right _ _ : p^3 ∣ (p*x)^3)
    (L.cubic hg (by rw [map_mul,hp,zero_mul]))
  obtain ⟨U,rfl⟩ := hu
  let E := den L.D (p*y) (p^3*U) v
  have hE : IsUnit E := by
    apply L.local_unit
    simpa [E,den,hp] using L.Dunit
  obtain ⟨i,hi⟩ := hE.exists_right_inv
  let A₀ := (x^2+x*y+y^2+2*p^2*(x+y)*U+2*p^4*U^2)*i
  let a := p^2*A₀
  have ha : a*E=num (p*x) (p^3*U) (p*y) := by
    unfold a A₀ num
    rw [mul_assoc (p^2) _ E,mul_assoc _ i E,mul_comm i E,hi]
    ring
  let B₀ := U-A₀*x
  have hb : p^3*B₀=p^3*U-a*(p*x) := by unfold B₀ a; ring
  have hq : IsUnit (lead a) := by
    apply L.local_unit
    simp [lead,a,hp]
  obtain ⟨j,hj⟩ := hq.exists_right_inv
  let C₀ := 2*B₀*(1+2*a)*j
  have hc : (p^3*C₀)*lead a=2*(p^3*B₀)*(1+2*a) := by
    unfold C₀
    rw [mul_assoc (p^3) _ (lead a),mul_assoc _ j (lead a),mul_comm j (lead a),hj]
    ring
  have hadd := L.chord hg hh hE ha hb hq hc
  refine ⟨C₀,a*(p*x+p*y+p^3*C₀)-p^3*B₀,?_⟩
  rw [show p*(x+y+p^2*C₀)=p*x+p*y+p^3*C₀ by ring]
  exact hadd

theorem mul_cubic {g : G} {p x u : O} (hp : L.ρ p=0)
    (hg : L.represents g (p*x) u) (n : ℕ) :
    ∃ c w : O, L.represents (n • g) (p*((n:O)*x+p^2*c)) w := by
  induction n with
  | zero => exact ⟨0,0,by simpa using L.origin⟩
  | succ n ih =>
    obtain ⟨c,w,hw⟩ := ih
    obtain ⟨c',w',hw'⟩ := L.add_cubic hp hw hg
    exact ⟨c+c',w',by
      rw [succ_nsmul,Nat.cast_succ,show ((n:O)+1)*x+p^2*(c+c')=
        ((n:O)*x+p^2*c)+x+p^2*c' by ring]
      exact hw'⟩

variable [IsDomain O] [CharZero O]

def p (k : ℕ) : O := 31^(k+1)

omit [IsDomain O] [CharZero O] in
theorem red_p (k : ℕ) : L.ρ (p k) = 0 := by
  unfold p
  rw [map_pow,map_ofNat,L.char31,zero_pow (Nat.succ_ne_zero _)]

def digits (k : ℕ) : AddSubgroup (G × E) :=
  { carrier := {z | ∃ x u : O, L.represents z.1 (p k*x) u ∧ L.ρ x=z.2}
    zero_mem' := ⟨0,0,by simpa using L.origin,map_zero _⟩, add_mem' := by
      rintro ⟨g,r⟩ ⟨h,s⟩ ⟨x,u,hx,hr⟩ ⟨y,v,hy,hs⟩
      obtain ⟨c,w,hw⟩ := L.add_cubic (L.red_p k) hx hy
      refine ⟨_,_,hw,?_⟩
      simp only [map_add,map_mul,map_pow,hr,hs,L.red_p,zero_pow (by decide : 2≠0),
        zero_mul,add_zero]
      rfl
    neg_mem' := by
      rintro ⟨g,r⟩ ⟨x,u,hx,hr⟩
      exact ⟨-x,-u,by rw [mul_neg]; exact L.neg hx,by rw [map_neg,hr]; rfl⟩ }

theorem zero_digit {k : ℕ} {v : E} (h : ((0:G),v) ∈ L.digits k) : v=0 := by
  obtain ⟨x,u,hx,hr⟩ := h
  have hx0 := (mul_eq_zero.mp (L.trivial hx)).resolve_left
    (pow_ne_zero (k+1) (show (31:O)≠0 by norm_num))
  change L.ρ x=v at hr
  rw [← hr,hx0,map_zero]

theorem raise {k : ℕ} {g : G} {v : E} (h : (g,v) ∈ L.digits k) :
    ((31:ℤ) • g,v) ∈ L.digits (k+1) := by
  obtain ⟨x,u,hx,hr⟩ := h
  obtain ⟨c,w,hw⟩ := L.mul_cubic (L.red_p k) hx 31
  refine ⟨x+p k*31^k*c,w,?_,?_⟩
  · change L.represents ((31:ℤ) • g) _ _
    rw [show (31:ℤ)=(↑(31:ℕ):ℤ) by rfl,natCast_zsmul]
    change L.represents ((31:ℕ) • g) (p k*((↑(31:ℕ):O)*x+p k^2*c)) w at hw
    rw [show p (k+1)*(x+p k*31^k*c)=p k*((↑(31:ℕ):O)*x+p k^2*c) by
      unfold p; norm_num; ring]
    exact hw
  · rw [map_add,map_mul,map_mul,L.red_p,zero_mul,zero_mul,add_zero]
    exact hr

end Chart

end FctCube8.C31

end Bundled_C31Chart

/- C31Local -/
section Bundled_C31Local

namespace FctCube8.C31

open WeierstrassCurve WeierstrassCurve.Affine
open FctCube8.C5 (num den lead)
open FctCube8.C5.E7 (curve Rep embed rep_neg rep_eqn rep_add)
@[local simp] private theorem local_map_ofNat_C31Local {R S F : Type*}
    [NonAssocSemiring R] [NonAssocSemiring S] [FunLike F R S] [RingHomClass F R S]
    (f : F) (n : ℕ) [Nat.AtLeastTwo n] : (f ofNat(n) : S) = OfNat.ofNat n :=
  map_ofNat f n

variable {K L O Z E : Type*} [Field K] [Field L] [CommRing O] [CommRing Z] [Field E]

structure Residue (O L Z E : Type*) [CommRing O] [Field L] [CommRing Z] [Field E] where
  ι : O →+* L
  inj : Function.Injective ι
  ρ : O →+* E
  τ : O →+* Z
  red : Z →+* E
  unit : ∀ {x}, ρ x≠0 → IsUnit x
  ker : ∀ x, ρ x=0 ↔ (31:O) ∣ x
  compat : ∀ x, ρ x=red (τ x)
  cancel31 : ∀ x : Z, 31*x=0 → red x=0
  char31 : (31:E)=0

section LocalChart

variable [CharZero L] [DecidableEq L] [DecidableEq K] {D : K}
    (R : Residue O L Z E) (f : K →+* L) (d : O)
    (hfd : f D=R.ι d) (hd : R.ρ d≠0)

omit [CharZero L] [DecidableEq L] in
include hd in
theorem image_ne : R.ι d ≠ 0 := by
  intro hz
  apply hd
  rw [R.inj (hz.trans (map_zero _).symm),map_zero]

noncomputable def localChart : Chart (curve D).Point O E where
  ρ := R.ρ
  char31 := R.char31
  local_unit := R.unit
  D := d
  Dunit := hd
  represents g x u := Rep (embed f hfd (image_ne R d hd) g) (R.ι x) (R.ι u)
  origin := by rw [map_zero,map_zero]; exact ⟨rfl,rfl⟩
  trivial := by
    intro x u hg
    rw [map_zero] at hg
    exact R.inj ((show R.ι x=0 ∧ R.ι u=0 from hg).1.trans (map_zero _).symm)
  neg := by
    intro g x u hg
    rw [map_neg,map_neg,map_neg]
    exact rep_neg hg
  equation := by
    intro g x u hg
    apply R.inj
    simpa using rep_eqn (image_ne R d hd) hg
  chord := by
    intro g h x u y v a b c hg hh he ha hb hl hc
    rw [map_add,map_add,map_add,map_sub,map_mul,map_add,map_add]
    apply rep_add (image_ne R d hd) hg hh
    · simpa [den] using (he.map R.ι).ne_zero
    · simpa [den,num] using congrArg R.ι ha
    · simpa using congrArg R.ι hb
    · simpa [lead] using (hl.map R.ι).ne_zero
    · simpa [lead] using congrArg R.ι hc

end LocalChart
end FctCube8.C31

end Bundled_C31Local

/- C31Coordinates -/
section Bundled_C31Coordinates

namespace FctCube8.C31.Test

structure Coordinates (R : Type*) where
  γ : R
  κ : R
  pencil : Pencil R
  P : R × R
  Q : R × R
  S : R × R
  T : R × R
  R₀ : R × R

namespace Coordinates
variable {R S' : Type*} [CommRing R] [CommRing S']

def map (c : Coordinates R) (f : R →+* S') : Coordinates S' :=
  ⟨f c.γ,f c.κ,c.pencil.map f,
    (f c.P.1,f c.P.2),(f c.Q.1,f c.Q.2),(f c.S.1,f c.S.2),
    (f c.T.1,f c.T.2),(f c.R₀.1,f c.R₀.2)⟩

def atSite (c : Coordinates Z) (J : Site) (κ : Z) : Prop :=
  c.γ=J.γ ∧ c.κ=κ ∧ c.pencil.A=J.A ∧ c.pencil.C=J.C ∧ c.pencil.D=J.D ∧
  c.pencil.E=J.H ∧ c.P=J.P ∧ c.Q=J.Q ∧ c.S=J.S ∧ c.T=J.T ∧ c.R₀=J.R

def On (c : Coordinates R) (X : R × R) : Prop :=
  c.γ*X.2^2=X.1^3+2*X.1^2+2*X.1

structure Sound (c : Coordinates R) (k : ℤ) : Prop where
  nonzero : c.γ ≠ 0
  center : c.κ*2=(k:R)
  valid : c.pencil.Valid c.γ
  onP : c.On c.P
  onQ : c.On c.Q
  onS : c.On c.S
  onT : c.On c.T
  onR : c.On c.R₀
  fiber : c.pencil.Fiber c.γ c.κ 1 c.R₀.1 c.R₀.2

variable {K O L : Type*} [Field K] [CommRing O] [Field L]

def Linked (R : Residue O L Z E) (c : Coordinates K) (J : Site) : Prop :=
  ∃ (l : Coordinates O) (f : K →+* L) (κ : Z) (hs : Steps),
    l.map R.ι=c.map f ∧ (l.map R.τ).atSite J κ ∧ J.checked κ hs=true

end Coordinates
end FctCube8.C31.Test

end Bundled_C31Coordinates

/- C31Signs -/
section Bundled_C31Signs

namespace FctCube8.C31.Test
local instance : Fact (Nat.Prime 31) := ⟨by decide⟩

variable {G : Type*} [AddCommGroup G]

def Hit (P Q S T W : G) (k : ℕ) (d : F) (r : Row) : Prop :=
  ∃ L : Slot G, (P,r.a) ∈ L.S 0 ∧ (Q,r.b) ∈ L.S 0 ∧
    (S,r.c) ∈ L.S 0 ∧ (T,r.d) ∈ L.S 0 ∧ (W,d*r.e) ∈ L.S k

def Hits (P Q S T W : G) (k : ℕ) (d : F) (p : Pair) : Prop :=
  Hit P Q S T W k d p.re ∧ Hit P Q S T W k d p.im

variable [Module.Finite ℤ G]
variable {P Q S T W Y : G} {k : ℕ} {d : F} {r : Row} {p q s t : Pair}

theorem solid_zero (hr : Module.finrank ℤ G ≤ 4) (f : Solid r p q)
    (h0 : Hit P Q S T W k d r) (hp : Hits P Q S T W k d p)
    (hq : Hits P Q S T W k d q) : d=0 := by
  let W₀ : Fin 5 → Row := ![r,p.re,p.im,q.re,q.im]
  have marks : ∀ i, Hit P Q S T W k d (W₀ i) := by
    intro i
    fin_cases i
    · exact h0
    · exact hp.1
    · exact hp.2
    · exact hq.1
    · exact hq.2
  let L : Fin 5 → Slot G := fun i => (marks i).choose
  let D := Slot.tower L
  have h1 : (P,fun i => (W₀ i).a) ∈ D.S 0 := fun i => (marks i).choose_spec.1
  have h2 : (Q,fun i => (W₀ i).b) ∈ D.S 0 := fun i => (marks i).choose_spec.2.1
  have h3 : (S,fun i => (W₀ i).c) ∈ D.S 0 := fun i => (marks i).choose_spec.2.2.1
  have h4 : (T,fun i => (W₀ i).d) ∈ D.S 0 := fun i => (marks i).choose_spec.2.2.2.1
  have h5 : (W,fun i => d*(W₀ i).e) ∈ D.S k := fun i => (marks i).choose_spec.2.2.2.2
  obtain ⟨_,g1⟩ := D.raise_digit h1 k
  obtain ⟨_,g2⟩ := D.raise_digit h2 k
  obtain ⟨_,g3⟩ := D.raise_digit h3 k
  obtain ⟨_,g4⟩ := D.raise_digit h4 k
  by_contra hd
  apply D.rank_le_four hr g1 g2 g3 g4 h5
  intro a b c u e h
  have he (i : Fin 5) : (W₀ i).atV a b c u (e*d)=0 := by
    have h' := congrFun h i
    change a*(W₀ i).a+b*(W₀ i).b+c*(W₀ i).c+u*(W₀ i).d+e*(d*(W₀ i).e)=0 at h'
    unfold Row.atV
    linear_combination h'
  obtain ⟨ha,hb,hc,hu,hed⟩ := f a b c u (e*d) (he 0) (he 1) (he 2) (he 3) (he 4)
  exact ⟨ha,hb,hc,hu,(mul_eq_zero.mp hed).resolve_right hd⟩

variable {A : Profile}

theorem aligned_zero (hr : Module.finrank ℤ G ≤ 4) (f : Pass A)
    (h0 : Hit P Q S T W k d A.r)
    (hp : Hits P Q S T W k d A.p ∨ Hits P Q S T Y k d A.p)
    (hq : Hits P Q S T W k d A.q ∨ Hits P Q S T Y k d A.q)
    (hs : Hits P Q S T W k d A.s ∨ Hits P Q S T Y k d A.s)
    (ht : Hits P Q S T W k d A.t ∨ Hits P Q S T Y k d A.t) : d=0 := by
  rcases hp with hp|hp
  · rcases hq with hq|hq
    · exact solid_zero hr f.rpq h0 hp hq
    rcases hs with hs|hs
    · exact solid_zero hr f.rps h0 hp hs
    rcases ht with ht|ht
    · exact solid_zero hr f.rpt h0 hp ht
    exact solid_zero hr f.qst hq.1 hs ht
  rcases hq with hq|hq
  · rcases hs with hs|hs
    · exact solid_zero hr f.rqs h0 hq hs
    rcases ht with ht|ht
    · exact solid_zero hr f.rqt h0 hq ht
    exact solid_zero hr f.pst hp.1 hs ht
  rcases hs with hs|hs
  · rcases ht with ht|ht
    · exact solid_zero hr f.rst h0 hs ht
    exact solid_zero hr f.pqt hp.1 hq ht
  exact solid_zero hr f.pqs hp.1 hq hs

theorem signs_zero (hr : Module.finrank ℤ G ≤ 4) (f : Pass A)
    (h0 : Hit P Q S T W k d A.r ∨ Hit P Q S T Y k d A.r)
    (hp : Hits P Q S T W k d A.p ∨ Hits P Q S T Y k d A.p)
    (hq : Hits P Q S T W k d A.q ∨ Hits P Q S T Y k d A.q)
    (hs : Hits P Q S T W k d A.s ∨ Hits P Q S T Y k d A.s)
    (ht : Hits P Q S T W k d A.t ∨ Hits P Q S T Y k d A.t) : d=0 := by
  rcases h0 with h|h
  · exact aligned_zero hr f h hp hq hs ht
  · exact aligned_zero hr f h hp.symm hq.symm hs.symm ht.symm

theorem rigid (hr : Module.finrank ℤ G ≤ 4) (f : Pass A) {z : ℤ} (h0 : (31:ℤ) ∣ z)
    (hd : ∀ (k : ℕ) (d : ℤ), z=31^(k+1)*d →
      (Hit P Q S T W k (d:F) A.r ∨ Hit P Q S T Y k (d:F) A.r) ∧
      (Hits P Q S T W k (d:F) A.p ∨ Hits P Q S T Y k (d:F) A.p) ∧
      (Hits P Q S T W k (d:F) A.q ∨ Hits P Q S T Y k (d:F) A.q) ∧
      (Hits P Q S T W k (d:F) A.s ∨ Hits P Q S T Y k (d:F) A.s) ∧
      (Hits P Q S T W k (d:F) A.t ∨ Hits P Q S T Y k (d:F) A.t)) : z=0 := by
  have hp : ∀ k : ℕ, (31:ℤ)^(k+1) ∣ z := by
    intro k
    induction k with
    | zero => simpa using h0
    | succ k ih =>
      obtain ⟨d,hd'⟩ := ih
      obtain ⟨hr',hp,hq,hs,ht⟩ := hd k d hd'
      have hh := signs_zero hr f hr' hp hq hs ht
      obtain ⟨u,hu⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 31).mp hh
      refine ⟨u,?_⟩
      rw [hd',hu,pow_succ (31:ℤ) (k+1),mul_assoc]; rfl
  by_contra hz
  have hh := Int.natAbs_dvd_natAbs.mpr (hp z.natAbs)
  rw [Int.natAbs_pow] at hh
  have hle := Nat.le_of_dvd (Int.natAbs_pos.mpr hz) hh
  have hlt : z.natAbs+1 < (31:ℕ)^(z.natAbs+1) := Nat.lt_pow_self (by decide)
  change (31:ℕ)^(z.natAbs+1) ≤ z.natAbs at hle
  omega

end FctCube8.C31.Test

end Bundled_C31Signs

/- C31Pair -/
section Bundled_C31Pair

namespace FctCube8.C31.Pencil
open WeierstrassCurve WeierstrassCurve.Affine
open FctCube8.C5.E7 (curve At elliptic monic)

variable {K : Type*} [Field K] [CharZero K] {p : Pencil K} {γ s t : K}

def Twin (p : Pencil K) (γ s t : K) (g h : (curve γ).Point) : Prop :=
  ∃ X Y X' Y' : K, At g X Y ∧ At h X' Y' ∧ p.Fiber γ s t X Y ∧ p.Fiber γ s t X' Y' ∧
    144*t^2*(X+X')= -p.lin γ s t ∧ 144*t^2*(X*X')=p.constant γ s t

private theorem roots {b c : K} (ht : t≠0) (hd : IsSquare (b^2-576*t^2*c)) :
    ∃ x y : K, 144*t^2*(x+y)= -b ∧ 144*t^2*(x*y)=c := by
  obtain ⟨v,hv⟩ := hd
  refine ⟨(-b+v)/(288*t^2),(-b-v)/(288*t^2),?_,?_⟩
  · field_simp
    ring
  · field_simp
    linear_combination 144*hv

private theorem point {X : K} (hγ : γ≠0) (ht : t≠0)
    (hp : p.Valid γ) (hX : p.Root γ s t X) :
    ∃ (g : (curve γ).Point) (Y : K), At g X Y ∧ p.Fiber γ s t X Y := by
  let Y := (p.B s t*X+p.J s t)/(12*t)
  have hy : p.Fiber γ s t X Y := by
    exact ⟨hX,by unfold Y; field_simp⟩
  let _ := elliptic hγ
  exact ⟨_,Y,⟨equation_iff_nonsingular.mp (monic (equation hp ht hy)),rfl⟩,hy⟩

theorem twins (hp : p.Valid γ) (hγ : γ≠0) (ht : t≠0)
    (hd : IsSquare (p.discr γ s t)) :
    ∃ g h : (curve γ).Point, p.Twin γ s t g h := by
  obtain ⟨x,y,hs,hp'⟩ := roots (b:=p.lin γ s t) (c:=p.constant γ s t) ht hd
  have hx : p.Root γ s t x := by
    unfold Root
    linear_combination x*hs-hp'
  have hy : p.Root γ s t y := by
    unfold Root
    linear_combination y*hs-hp'
  obtain ⟨g,Y,hg,hY⟩ := point hγ ht hp hx
  obtain ⟨h,Y',hh,hY'⟩ := point hγ ht hp hy
  exact ⟨g,h,x,Y,y,Y',hg,hh,hY,hY',hs,hp'⟩

end FctCube8.C31.Pencil

end Bundled_C31Pair

/- C31Vertical -/
section Bundled_C31Vertical

namespace FctCube8.C31

open WeierstrassCurve WeierstrassCurve.Affine
@[local simp] private theorem local_map_ofNat_C31Vertical {R S F : Type*}
    [NonAssocSemiring R] [NonAssocSemiring S] [FunLike F R S] [RingHomClass F R S]
    (f : F) (n : ℕ) [Nat.AtLeastTwo n] : (f ofNat(n) : S) = OfNat.ofNat n :=
  map_ofNat f n
open FctCube8.C5.E7 (curve At Chord Rep embed negY diff)

variable {K L O Z E : Type*} [Field K] [Field L] [CommRing O] [CommRing Z] [Field E] {D : K}

structure Branch (O L Z E : Type*) [CommRing O] [Field L] [CommRing Z] [Field E] (D : K) where
  R : Residue O L Z E
  f : K →+* L
  d : O
  hfd : f D=R.ι d
  hd : R.ρ d ≠ 0

namespace Branch

variable [DecidableEq K] [DecidableEq L] [CharZero L] (B : Branch O L Z E D)

noncomputable def loc : (curve D).Point →+ (curve (B.R.ι B.d)).Point :=
  embed B.f B.hfd (image_ne B.R B.d B.hd)

noncomputable def chart := localChart B.R B.f B.d B.hfd B.hd

def Marks (g : (curve D).Point) (x y : O) : Prop :=
  At (B.loc g) (B.R.ι x) (B.R.ι y)

def Sums (g : (curve D).Point) (x y X n d : O) : Prop :=
  Chord (B.loc g) (B.R.ι x) (B.R.ι y) (B.R.ι X) (B.R.ι n) (B.R.ι d)

variable {B} {g h : (curve D).Point} {x y X Y n d : O}

theorem Marks.neg (hg : B.Marks g x y) : B.Marks (-g) x (-y) := by
  rw [Marks,map_neg,map_neg]
  exact At.neg hg

theorem Marks.ordinary (hg : B.Marks g x y) (hh : B.Marks h X Y) (hd : x≠X ∨ y≠Y) :
    B.Sums (g+h) x y X (y-Y) (x-X) := by
  rw [Sums,map_add,map_sub,map_sub]
  apply At.ordinary hg hh (image_ne B.R B.d B.hd)
  exact hd.imp (fun hn he => hn (B.R.inj he)) (fun hn he => hn (B.R.inj he))

def divided (x X : O) := x^2+x*X+X^2+2*(x+X)+2

theorem Marks.symmetric (hg : B.Marks g x y) (hh : B.Marks h X Y)
    (hc : y+Y≠0 ∨ x=X) :
    B.Sums (g+h) x y X (divided x X) (B.d*(y+Y)) := by
  rw [Sums,map_add]
  have he : B.R.ι (divided x X)=diff (B.R.ι x) (B.R.ι X) := by simp [divided,diff]
  rw [he,map_mul,map_add]
  apply At.symmetric hg hh (image_ne B.R B.d B.hd)
  exact hc.imp (fun h e => h (B.R.inj (by rw [map_add,e,map_zero]))) (congrArg _)

theorem Sums.integral {r : O} (hc : B.Sums g x y X n d) (hd : d≠0)
    (hr : d*r=n) :
    let z := B.d*r^2-2-x-X
    B.Marks g z (r*(x-z)-y) := by
  have hd' : B.R.ι d ≠ 0 := fun h => hd (B.R.inj (h.trans (map_zero _).symm))
  have he : B.R.ι n / B.R.ι d = B.R.ι r :=
    (div_eq_iff hd').mpr (by rw [← map_mul,mul_comm r,hr])
  rw [Sums,Chord,ite_eq_right hd',he] at hc
  simpa [Marks] using hc

private theorem near_infinity {d D n x y X r t j : L} {g : (curve D).Point}
    (hc : Chord g x y X n d) (hd : d=t*r)
    (hj : (n*((D*n^2-d^2*(2+x+X))-d^2*x)+d^3*y)*j=1) :
    Rep (-g) (t*(r*(D*n^2-d^2*(2+x+X))*j)) (d^3*j) := by
  by_cases hd0 : d=0
  · rw [Chord,ite_eq_left hd0] at hc
    rw [hc, show -(0 : (curve D).Point) = 0 from neg_eq_zero.mpr rfl]
    change t*(r*(D*n^2-d^2*(2+x+X))*j)=0 ∧ d^3*j=0
    rw [← mul_assoc,← mul_assoc,← hd,hd0]
    constructor <;> ring
  rw [Chord,ite_eq_right hd0] at hc
  obtain ⟨hh,rfl⟩ := hc
  rw [Point.neg_some]
  let z := D*(n/d)^2-2-x-X
  change (D*z)*(d^3*j)=D*(t*(r*(D*n^2-d^2*(2+x+X))*j)) ∧
    (curve D).negY (D*z) (D^2*((n/d)*(x-z)-y))*(d^3*j)=D^2
  have hz : z*d^2=D*n^2-d^2*(2+x+X) := by unfold z; field_simp; ring
  refine ⟨?_,?_⟩
  · rw [← mul_assoc t,← mul_assoc t,← hd]
    linear_combination D*d*j*hz
  · rw [FctCube8.C5.E7.negY]
    calc
      _ = D^2*((n*(z*d^2-d^2*x)+d^3*y)*j) := by field_simp; ring
      _ = _ := by rw [hz,hj,mul_one]

theorem Sums.reversed (hc : B.Sums g x y X n d)
    (hn : B.R.ρ n≠0) {k : ℕ} {r : O} (hd : d=Chart.p k*r) :
    (-g,B.R.ρ r / B.R.ρ n) ∈ B.chart.digits k := by
  let z := B.d*n^2-d^2*(2+x+X)
  let w := n*(z-d^2*x)+d^3*y
  have hd0 : B.R.ρ d=0 := by
    rw [hd,map_mul]
    change B.chart.ρ (Chart.p k)*_=0
    rw [B.chart.red_p,zero_mul]
  have hw : B.R.ρ w=B.R.ρ n*B.R.ρ z := by simp [w,hd0]
  have hz : B.R.ρ z ≠ 0 := by
    simpa [z,hd0] using mul_ne_zero B.hd (pow_ne_zero 2 hn)
  have hu : IsUnit w := B.R.unit (hw ▸ mul_ne_zero hn hz)
  obtain ⟨j,hj⟩ := hu.exists_right_inv
  refine ⟨r*z*j,d^3*j,?_,?_⟩
  · change Rep (B.loc (-g)) (B.R.ι (Chart.p k*(r*z*j))) (B.R.ι (d^3*j))
    rw [map_neg]
    have hd' := congrArg B.R.ι hd
    rw [map_mul] at hd'
    have hj' := congrArg B.R.ι hj
    simp only [w,z,map_mul,map_pow,map_sub,map_add,map_ofNat,map_one] at hj'
    simpa only [z,map_mul,map_pow,map_sub,map_add,map_ofNat] using near_infinity hc hd' hj'
  · change B.R.ρ (r*z*j)=B.R.ρ r / B.R.ρ n
    rw [map_mul,map_mul,eq_div_iff hn]
    have hh := congrArg B.R.ρ hj
    rw [map_mul,hw,map_one] at hh
    linear_combination B.R.ρ r * hh

end Branch
end FctCube8.C31

end Bundled_C31Vertical

/- C31Chain -/
section Bundled_C31Chain

namespace FctCube8.C31
open WeierstrassCurve WeierstrassCurve.Affine Cal
open FctCube8.C5.E7 (curve)
@[local simp] private theorem local_map_ofNat_C31Chain {R S F : Type*}
    [NonAssocSemiring R] [NonAssocSemiring S] [FunLike F R S] [RingHomClass F R S]
    (f : F) (n : ℕ) [Nat.AtLeastTwo n] : (f ofNat(n) : S) = OfNat.ofNat n :=
  map_ofNat f n

variable {K L O Z E : Type*} [Field K] [Field L] [CommRing O] [CommRing Z] [Field E]
    [DecidableEq Z] [DecidableEq E]

namespace Residue

theorem unit_iff (R : Residue O L Z E) (x : O) :
    Cal.unit R.red (R.τ x)=true ↔ R.ρ x≠0 := by
  rw [Cal.unit,decide_eq_true_eq,R.compat]

theorem solve {R : Residue O L Z E} {n d : O} {l : Z}
    (hd : Cal.unit R.red (R.τ d)=true) (hl : R.τ d*l=R.τ n) :
    ∃ r : O, d*r=n ∧ R.τ r=l := by
  have hu := R.unit ((R.unit_iff d).mp hd)
  obtain ⟨u,hu'⟩ := hu.exists_right_inv
  have hr : d*(u*n)=n := by rw [← mul_assoc,hu',one_mul]
  exact ⟨u*n,hr,(hu.map R.τ).mul_left_cancel (by rw [← map_mul,hr,hl])⟩

end Residue

namespace Branch

variable [DecidableEq K] [DecidableEq L] [CharZero L]
    {D₀ : K} {B : Branch O L Z E D₀} {g h : (curve D₀).Point}
    {x y X Y n d : O} {l b : Z} {H S T : Z × Z}

def Track (B : Branch O L Z E D₀) (g : (curve D₀).Point) (H : Z × Z) : Prop :=
    ∃ x y, B.Marks g x y ∧ B.R.τ x=H.1 ∧ B.R.τ y=H.2

theorem Sums.track (hc : B.Sums g x y X n d) (hd : unit B.R.red (B.R.τ d)=true)
    (hl : B.R.τ d*l=B.R.τ n) :
    let z := B.R.τ B.d*l^2-2-B.R.τ x-B.R.τ X
    B.Track g (z,l*(B.R.τ x-z)-B.R.τ y) := by
  obtain ⟨r,hr,hr'⟩ := Residue.solve hd hl
  have hd' : d ≠ 0 := fun h => (B.R.unit_iff d).mp hd (by rw [h,map_zero])
  refine ⟨_,_, hc.integral hd' hr, ?_, ?_⟩ <;> simp [hr']

theorem Track.same (hg : B.Track g H) (hh : B.Track h H)
    (hb : B.R.τ B.d=b)
    (hd : unit B.R.red (2*b*H.2)=true) (hl : 2*b*H.2*l=df H.1) :
    let z := b*l^2-2-H.1-H.1
    B.Track (g+h) (z,l*(H.1-z)-H.2) := by
  obtain ⟨x,y,hx,h1,h2⟩ := hg
  obtain ⟨X,Y,hX,h3,h4⟩ := hh
  have he : B.R.τ (B.d*(y+Y))=2*b*H.2 := by
    rw [map_mul,map_add,hb,h2,h4]; ring
  have hn : B.R.τ (divided x X)=df H.1 := by
    simp [divided,df,h1,h3]
    ring
  have hu : unit B.R.red (B.R.τ (B.d*(y+Y)))=true := by rw [he]; exact hd
  have hy : y+Y≠0 := by
    intro hy
    apply (B.R.unit_iff _).mp hu
    rw [hy,mul_zero,map_zero]
  have ha := (hx.symmetric hX (Or.inl hy)).track (l:=l) hu (by rw [he,hn,hl])
  simpa only [hb,h1,h3,h2] using ha

theorem Track.diff (hg : B.Track g H) (hh : B.Track h S)
    (hb : B.R.τ B.d=b)
    (hd : unit B.R.red (S.1-H.1)=true) (hl : (S.1-H.1)*l=S.2-H.2) :
    let z := b*l^2-2-H.1-S.1
    B.Track (g+h) (z,l*(H.1-z)-H.2) := by
  obtain ⟨x,y,hx,h1,h2⟩ := hg
  obtain ⟨X,Y,hX,h3,h4⟩ := hh
  have hρ : B.R.ρ (X-x)≠0 := (B.R.unit_iff _).mp (by rw [map_sub,h3,h1]; exact hd)
  have hne : x≠X := fun h => hρ (by rw [h,sub_self,map_zero])
  have hu : unit B.R.red (B.R.τ (x-X))=true := by
    rw [B.R.unit_iff,← neg_sub X x,map_neg]
    exact neg_ne_zero.mpr hρ
  have ha := (hx.ordinary hX (Or.inl hne)).track (l:=l) hu (by
    rw [map_sub,map_sub,h1,h2,h3,h4]
    linear_combination -hl)
  simpa only [hb,h1,h3,h2] using ha

theorem Track.chain_sound (hg : B.Track g H) (hh : B.Track h S)
    (hb : B.R.τ B.d=b) {ls : List Z} (hc : chain B.R.red b H S ls=some T) :
    B.Track (ls.length • g+h) T := by
  induction ls generalizing h S with
  | nil =>
    simp only [chain,Option.some.injEq] at hc
    rw [← hc,List.length_nil,zero_smul,zero_add]; exact hh
  | cons l ls ih =>
    rw [List.length_cons,succ_nsmul,add_assoc]
    by_cases he : H=S
    · subst S
      simp only [chain,ite_true] at hc
      split at hc
      next htest =>
        simp only [Bool.and_eq_true,decide_eq_true_eq] at htest
        exact ih (hg.same hh hb htest.1.1 htest.1.2) hc
      next => contradiction
    · simp only [chain,ite_eq_right he] at hc
      split at hc
      next htest =>
        simp only [Bool.and_eq_true,decide_eq_true_eq] at htest
        exact ih (hg.diff hh hb htest.1.1 htest.1.2) hc
      next => contradiction

end Branch
end FctCube8.C31

end Bundled_C31Chain

/- C31Slot -/
section Bundled_C31Slot

namespace FctCube8.C31
local instance : Fact (Nat.Prime 31) := ⟨by decide⟩

variable {G O E : Type*} [AddCommGroup G] [CommRing O] [Field E]

namespace Slot

def sat (T : Slot G) : Slot G where
  S k :=
    { carrier := {p | ∃ m : ℕ, (m:F)≠0 ∧ m • p ∈ T.S k}
      zero_mem' := ⟨1, by simp, by simp⟩, add_mem' := by
        rintro x y ⟨a,ha,hx⟩ ⟨b,hb,hy⟩
        refine ⟨a*b,by rw [Nat.cast_mul]; exact mul_ne_zero ha hb,?_⟩
        rw [smul_add,mul_smul,mul_smul,smul_comm a b x]
        exact (T.S k).add_mem ((T.S k).nsmul_mem hx b) ((T.S k).nsmul_mem hy a)
      neg_mem' := by
        rintro x ⟨a,ha,hx⟩
        exact ⟨a,ha,by rw [smul_neg]; exact (T.S k).neg_mem hx⟩ }
  zero := by
    rintro k v ⟨m,hm,h⟩
    change (m • (0:G),m • v) ∈ T.S k at h
    rw [smul_zero,nsmul_eq_mul] at h
    exact (mul_eq_zero.mp (T.zero h)).resolve_left hm
  step := by
    rintro k g v ⟨m,hm,h⟩
    refine ⟨m,hm,?_⟩
    change (m • ((31:ℤ) • g),m • v) ∈ T.S (k+1)
    rw [smul_comm]
    exact T.step (show (m • g,m • v) ∈ T.S k from h)

theorem in_sat {T : Slot G} {k : ℕ} {p : G × F} (h : p ∈ T.S k) :
    p ∈ T.sat.S k := ⟨1,by simp,by simpa using h⟩

end Slot

namespace Chart
variable [IsDomain O] [CharZero O] (L : Chart G O E) (π : E →+ F)

noncomputable def rawSlot : Slot G where
  S k :=
    { carrier := {p | ∃ y : E, (p.1,y) ∈ L.digits k ∧ π (-y/L.ρ L.D)=p.2}
      zero_mem' := ⟨0,(L.digits k).zero_mem,by simp⟩, add_mem' := by
        rintro ⟨g,u⟩ ⟨h,v⟩ ⟨y,hy,hu⟩ ⟨z,hz,hv⟩
        exact ⟨y+z,(L.digits k).add_mem hy hz,by rw [neg_add,add_div,map_add,hu,hv]; rfl⟩
      neg_mem' := by
        rintro ⟨g,u⟩ ⟨y,hy,hu⟩
        exact ⟨-y,(L.digits k).neg_mem hy,by rw [neg_div,map_neg,hu];rfl⟩ }
  zero := by
    rintro k v ⟨y,hy,hv⟩
    change π (-y/L.ρ L.D)=v at hv
    rw [L.zero_digit hy,neg_zero,zero_div,map_zero] at hv
    exact hv.symm
  step := by
    rintro k g v ⟨y,hy,hv⟩
    exact ⟨y,L.raise hy,hv⟩

noncomputable def slot := (L.rawSlot π).sat

theorem slot_of_digit {k : ℕ} {g : G} {v : E}
    (h : (g,v) ∈ L.digits k) : (g,π (-v/L.ρ L.D)) ∈ (L.slot π).S k :=
  Slot.in_sat (T:=L.rawSlot π) ⟨v,h,rfl⟩

theorem slot_of_multiple {k : ℕ} {g : G} {v c : E} {m : ℕ}
    (h : (-(m • g),v) ∈ L.digits k) (hm : (m:E)≠0)
    (he : v=(m:E)*c*L.ρ L.D) : (g,π c) ∈ (L.slot π).S k := by
  have hm' : (m:F)≠0 := by
    intro hh
    obtain ⟨t,ht⟩ := (ZMod.natCast_eq_zero_iff _ _).mp hh
    rw [ht,Nat.cast_mul,Nat.cast_ofNat,L.char31,zero_mul] at hm
    contradiction
  have h' := (L.digits k).neg_mem h
  change (- -(m • g),-v) ∈ L.digits k at h'
  rw [neg_neg] at h'
  refine ⟨m,hm',-v,h',?_⟩
  change π (- -v/L.ρ L.D)=m • π c
  rw [neg_neg,he,mul_div_cancel_right₀ _ L.Dunit,← nsmul_eq_mul,map_nsmul]

end Chart
end FctCube8.C31

end Bundled_C31Slot

/- C31Last -/
section Bundled_C31Last

namespace FctCube8.C31
open WeierstrassCurve WeierstrassCurve.Affine Cal
open FctCube8.C5.E7 (curve)
@[local simp] private theorem local_map_ofNat_C31Last {R S F : Type*}
    [NonAssocSemiring R] [NonAssocSemiring S] [FunLike F R S] [RingHomClass F R S]
    (f : F) (n : ℕ) [Nat.AtLeastTwo n] : (f ofNat(n) : S) = OfNat.ofNat n :=
  map_ofNat f n

variable {K L O Z E : Type*} [Field K] [Field L] [CommRing O] [CommRing Z] [Field E]

theorem Residue.leading_ratio {R : Residue O L Z E} {n d D : O} {m : ℕ} {c : Z}
    (hn : R.ρ n ≠ 0) (hd : R.red (R.τ d)=0)
    (h : R.τ d=31*c*(m:Z)*R.τ D*R.τ n) :
    ∃ r : O, d=31*r ∧ R.ρ r / R.ρ n=(m:E)*R.red c*R.ρ D := by
  obtain ⟨r,hr⟩ := (R.ker d).mp ((R.compat d).trans hd)
  have he : 31*(R.τ r-c*(m:Z)*R.τ D*R.τ n)=0 := by
    rw [hr,map_mul,map_ofNat] at h
    linear_combination h
  have hh := R.cancel31 _ he
  rw [map_sub,map_mul,map_mul,map_mul,map_natCast,
    ← R.compat,← R.compat,← R.compat] at hh
  refine ⟨r,hr,(div_eq_iff hn).mpr ?_⟩
  rw [mul_comm (m:E)]
  exact sub_eq_zero.mp hh

namespace Branch
variable [DecidableEq K] [DecidableEq L] [CharZero L]
    {D₀ : K} {B : Branch O L Z E D₀} {g h : (curve D₀).Point}
    {x y X Y n d : O} {D c : Z} {H S : Z × Z} {m : ℕ}

theorem Sums.last (hc : B.Sums (m • g) x y X n d)
    (hn : B.R.ρ n ≠ 0) (hd : B.R.red (B.R.τ d)=0)
    (he : B.R.τ d=31*c*(m:Z)*B.R.τ B.d*B.R.τ n)
    [IsDomain O] [CharZero O] (hm : (m:E) ≠ 0) (π : E →+ F) :
    (g,π (B.R.red c)) ∈ (B.chart.slot π).S 0 := by
  obtain ⟨r,hr,hv⟩ := Residue.leading_ratio hn hd he
  have hz := hc.reversed (k:=0) (r:=r) hn (by simpa [Chart.p] using hr)
  exact B.chart.slot_of_multiple π hz hm hv

variable [DecidableEq Z] [DecidableEq E] [IsDomain O] [CharZero O]

theorem Track.calibrated (hg : B.Track g H) (hb : B.R.τ B.d=D)
    {ls : List Z} (hc : calibrate B.R.red D H ls c=true) (π : E →+ F) :
    (g,π (B.R.red c)) ∈ (B.chart.slot π).S 0 := by
  rw [calibrate,Bool.and_eq_true,Bool.and_eq_true] at hc
  obtain ⟨⟨_,hm⟩,ht⟩ := hc
  cases hs : chain B.R.red D H H ls with
  | none => rw [hs] at ht; contradiction
  | some S =>
    rw [hs] at ht
    simp only [Bool.and_eq_true,decide_eq_true_eq] at ht
    obtain ⟨⟨hn,hd⟩,he⟩ := ht
    obtain ⟨X,Y,hX,h3,h4⟩ := hg.chain_sound hg hb hs
    obtain ⟨x,y,hx,h1,h2⟩ := hg
    have hu : B.R.ρ (Y-y)≠0 := (B.R.unit_iff _).mp (by rw [map_sub,h2,h4]; exact hn)
    have hy : Y≠y := fun h => hu (by rw [h,sub_self,map_zero])
    have ha := hX.ordinary hx (Or.inr hy)
    rw [← succ_nsmul,← succ_nsmul] at ha
    have hm' : ((ls.length+2:ℕ):E)≠0 := by
      rw [unit,decide_eq_true_eq,map_natCast] at hm
      exact hm
    exact ha.last hu (by rw [map_sub,h3,h1]; exact hd)
      (by rw [map_sub,map_sub,h1,h2,h3,h4,hb]; exact he) hm' π

end Branch
end FctCube8.C31

end Bundled_C31Last

/- C31Variation -/
section Bundled_C31Variation

namespace FctCube8.C31
open WeierstrassCurve WeierstrassCurve.Affine
open FctCube8.C5.E7 (curve At)
@[local simp] private theorem local_map_ofNat_C31Variation {R S F : Type*}
    [NonAssocSemiring R] [NonAssocSemiring S] [FunLike F R S] [RingHomClass F R S]
    (f : F) (n : ℕ) [Nat.AtLeastTwo n] : (f ofNat(n) : S) = OfNat.ofNat n :=
  map_ofNat f n

variable {K L O Z E : Type*} [Field K] [Field L] [CommRing O] [CommRing Z] [Field E]
    {G : Type*} [AddCommGroup G]

theorem not_divisible (R : Residue O L Z E) {U : ℤ} (hu : ¬ (31:ℤ) ∣ U) : (U:E)≠0 := by
  have h31 : Prime (31:ℤ) := by decide
  obtain ⟨a,b,he⟩ := (h31.irreducible.isCoprime_or_dvd U).resolve_right hu
  intro hh
  have h := congrArg (fun z : ℤ => (z:E)) he
  simp [hh,R.char31] at h

theorem divide_scaled (R : Residue O L Z E) {x W N : O}
    {U V d : ℤ} {k : ℕ} (hu : ¬ (31:ℤ) ∣ U) (hv : V=31^(k+1)*d)
    (hw : R.ρ W≠0) (he : (U:O)*W*x=(V:O)*N) :
    ∃ r : O, x=Chart.p k*r ∧ (U:E)*R.ρ W*R.ρ r=(d:E)*R.ρ N := by
  have ht : IsUnit ((U:O)*W) := R.unit (by
    rw [map_mul,map_intCast]
    exact mul_ne_zero (not_divisible R hu) hw)
  obtain ⟨j,hj⟩ := ht.exists_right_inv
  have hv' : (V:O)=Chart.p k*(d:O) := by simp [hv,Chart.p]
  refine ⟨j*(d:O)*N,?_,?_⟩
  · apply ht.mul_left_cancel
    rw [he,hv']
    linear_combination -Chart.p k*(d:O)*N*hj
  · have hh := congrArg R.ρ hj
    simp only [map_mul,map_intCast,map_one] at hh ⊢
    linear_combination (d:E)*R.ρ N*hh

variable [IsDomain O] [CharZero O]

theorem Chart.slot_scaled (L : Chart G O E) (π : E →+ F) {k : ℕ} {g : G}
    {v M : E} {U d : ℤ} (h : (g,v) ∈ L.digits k)
    (he : -((U:E)*v)=(d:E)*M*L.ρ L.D) :
    (U • g,(d:F)*π M) ∈ (L.slot π).S k := by
  have hz := (L.digits k).zsmul_mem h U
  change (U • g,U • v) ∈ L.digits k at hz
  have hh := L.slot_of_digit π hz
  rwa [zsmul_eq_mul,he,mul_div_cancel_right₀ _ L.Dunit,← zsmul_eq_mul,map_zsmul,zsmul_eq_mul] at hh

namespace Branch
variable [DecidableEq K] [DecidableEq L] [CharZero L]
    {D₀ : K} {B : Branch O L Z E D₀} {g H : (curve D₀).Point}
    {x y x₀ y₀ t u a c A C D H₀ : O} {M : E} {U V d : ℤ} {k : ℕ}

omit [IsDomain O] [CharZero O] in
theorem Marks.equation (hg : B.Marks g x y) : B.d*y^2=x^3+2*x^2+2*x := by
  apply B.R.inj
  simpa using At.eq hg (image_ne B.R B.d B.hd)

omit [IsDomain O] [CharZero O] in
theorem finite_identity
    (hg : B.Marks g x y) (hH : B.Marks H x₀ y₀)
    (hbase : a*x₀-12*y₀+c=0) (hline : (U:O)*(a*x-12*y+c)=(V:O)*(D*x+H₀)) :
    (U:O)*(a*B.d*(y+y₀)-12*divided x x₀)*(x-x₀)=(V:O)*(B.d*(y+y₀)*(D*x+H₀)) := by
  unfold divided
  linear_combination B.d*(y+y₀)*hline-(U:O)*B.d*(y+y₀)*hbase+
    12*(U:O)*(hg.equation-hH.equation)

theorem finite_variation
    (hg : B.Marks g x y) (hH : B.Marks H x₀ y₀)
    (hx : B.R.ρ x=B.R.ρ x₀) (hy : B.R.ρ y=B.R.ρ y₀)
    (hy₀ : B.R.ρ (2*y₀)≠0)
    (hbase : a*x₀-12*y₀+c=0) (hline : (U:O)*(a*x-12*y+c)=(V:O)*(D*x+H₀))
    (hu : ¬ (31:ℤ) ∣ U) (hv : V=31^(k+1)*d)
    (hδ : B.R.ρ (a*2*B.d*y₀-12*(3*x₀^2+4*x₀+2))≠0)
    (hM : B.R.ρ (a*2*B.d*y₀-12*(3*x₀^2+4*x₀+2))*M=B.R.ρ (D*x₀+H₀))
    (π : E →+ F) :
    (U • (g-H),(d:F)*π M) ∈ (B.chart.slot π).S k := by
  have hδ' : B.R.ρ (a*B.d*(y+y₀)-12*divided x x₀)=
      B.R.ρ (a*2*B.d*y₀-12*(3*x₀^2+4*x₀+2)) := by
    simp only [divided,map_sub,map_mul,map_add,map_pow,map_ofNat,hx,hy]
    ring
  have hw : B.R.ρ (a*B.d*(y+y₀)-12*divided x x₀)≠0 := hδ' ▸ hδ
  obtain ⟨r,hr,he⟩ := divide_scaled B.R hu hv hw (finite_identity hg hH hbase hline)
  have hn : B.R.ρ (y- -y₀)≠0 := by
    have ht : B.R.ρ (y- -y₀)=B.R.ρ (2*y₀) := by simp [hy,two_mul]
    exact ht ▸ hy₀
  have hne : y≠ -y₀ := fun h => hn (by rw [h,sub_self,map_zero])
  have hs := (hg.ordinary hH.neg (Or.inr hne)).reversed hn hr
  have hz := (B.chart.digits k).neg_mem hs
  change (- -(g+ -H),-(B.R.ρ r/B.R.ρ (y- -y₀))) ∈ B.chart.digits k at hz
  rw [neg_neg,← sub_eq_add_neg] at hz
  apply B.chart.slot_scaled π hz
  change -((U:E)* -(B.R.ρ r/B.R.ρ (y- -y₀)))=(d:E)*M*B.R.ρ B.d
  rw [mul_neg,neg_neg,← mul_div_assoc,div_eq_iff hn]
  apply mul_left_cancel₀ hδ
  have hnum : B.R.ρ (D*x+H₀)=B.R.ρ (D*x₀+H₀) := by simp [hx]
  rw [hδ',map_mul,map_mul,hnum,← hM] at he
  rw [sub_neg_eq_add]
  linear_combination he

end Branch
end FctCube8.C31

end Bundled_C31Variation

/- C31Lift -/
section Bundled_C31Lift

namespace FctCube8.C31
open WeierstrassCurve WeierstrassCurve.Affine
open FctCube8.C5.E7 (curve At embed_some transfer_ns)
@[local simp] private theorem local_map_ofNat_C31Lift {R S F : Type*}
    [NonAssocSemiring R] [NonAssocSemiring S] [FunLike F R S] [RingHomClass F R S]
    (f : F) (n : ℕ) [Nat.AtLeastTwo n] : (f ofNat(n) : S) = OfNat.ofNat n :=
  map_ofNat f n

variable {K L O Z E : Type*} [Field K] [Field L] [CommRing O] [CommRing Z] [Field E]

namespace Residue

def LiftSquare (R : Residue O L Z E) : Prop :=
  ∀ {Y : L} {x : O}, Y^2=R.ι x → ∃ y, R.ι y=Y

theorem solve_integral {R : Residue O L Z E} {a b : O} {x : L}
    (hu : IsUnit a) (he : R.ι a*x=R.ι b) : ∃ y : O, R.ι y=x := by
  obtain ⟨u,h⟩ := hu.exists_right_inv
  refine ⟨u*b,?_⟩
  apply (hu.map R.ι).mul_left_cancel
  rw [← map_mul,← mul_assoc,h,one_mul,he]

theorem quadratic {R : Residue O L Z E} (hl : R.LiftSquare)
    {b c : O} {x : L} (he : 144*x^2+R.ι b*x+R.ι c=0) :
    ∃ y : O, R.ι y=x := by
  have hs : (288*x+R.ι b)^2=R.ι (b^2-576*c) := by
    rw [map_sub,map_pow,map_mul,map_ofNat]
    linear_combination 576*he
  obtain ⟨v,hv⟩ := hl hs
  have hu : IsUnit (288:O) := R.unit (by
    rw [map_ofNat]; simpa using not_divisible R (U:=288) (by norm_num))
  apply solve_integral (R:=R) (b:=v-b) hu
  rw [map_ofNat,map_sub,hv,add_sub_cancel_right]

end Residue

namespace Branch

variable {γ : K} {B : Branch O L Z E γ} {q : Pencil O} {p : Pencil K}

def Match (B : Branch O L Z E γ) (q : Pencil O) (p : Pencil K) : Prop :=
  q.map B.R.ι=p.map B.f

theorem Match.values (h : B.Match q p) :
    B.R.ι q.A=B.f p.A ∧ B.R.ι q.C=B.f p.C ∧ B.R.ι q.D=B.f p.D ∧
    B.R.ι q.E=B.f p.E ∧ B.R.ι q.h=B.f p.h := by
  exact ⟨congrArg Pencil.A h,congrArg Pencil.C h,congrArg Pencil.D h,
    congrArg Pencil.E h,congrArg Pencil.h h⟩

theorem Match.coeffs (h : B.Match q p) (s t : ℤ) :
    B.R.ι (q.B s t)=B.f (p.B s t) ∧ B.R.ι (q.J s t)=B.f (p.J s t) ∧
    B.R.ι (q.lin B.d s t)=B.f (p.lin γ s t) ∧
    B.R.ι (q.constant B.d s t)=B.f (p.constant γ s t) := by
  obtain ⟨ha,hc,hd,he,hh⟩ := h.values
  simp [Pencil.lin,Pencil.constant,Pencil.B,Pencil.J,ha,hc,hd,he,hh,B.hfd]

theorem Match.lift (h : B.Match q p) (hl : B.R.LiftSquare) {s t : ℤ} {X Y : K}
    (hf : p.Fiber γ s t X Y) :
    ∃ r w : O, B.R.ι r=(t:L)^2*B.f X ∧ B.R.ι w=(t:L)^3*B.f Y ∧
      12*w=q.B s t*r+(t:O)^2*q.J s t := by
  obtain ⟨hB,hJ,hb,hc⟩ := h.coeffs s t
  obtain ⟨hx,hy⟩ := hf
  unfold Pencil.Root at hx
  have he := congrArg B.f hx
  simp only [map_mul,map_add,map_pow,map_ofNat,map_intCast,map_zero] at he
  have e : 144*((t:L)^2*B.f X)^2+B.R.ι (q.lin B.d s t)*((t:L)^2*B.f X)+
      B.R.ι ((t:O)^2*q.constant B.d s t)=0 := by
    rw [map_mul,map_pow,map_intCast,hb,hc]
    linear_combination (t:L)^2*he
  obtain ⟨r,hr⟩ := Residue.quadratic hl e
  have hu : IsUnit (12:O) := B.R.unit (by
    rw [map_ofNat]; simpa using not_divisible B.R (U:=12) (by norm_num))
  have e' : B.R.ι 12*((t:L)^3*B.f Y)=B.R.ι (q.B s t*r+(t:O)^2*q.J s t) := by
    have hl' := congrArg B.f hy
    simp only [map_mul,map_add,map_pow,map_ofNat,map_intCast] at hl' ⊢
    rw [hB,hJ,hr]
    linear_combination (t:L)^2*hl'
  obtain ⟨w,hw⟩ := Residue.solve_integral hu e'
  exact ⟨r,w,hr,hw,B.R.inj (by rw [map_mul,hw,e'])⟩

variable [DecidableEq K] [DecidableEq L] [CharZero L] {g : (curve γ).Point}

theorem marks_of_global {x y : K} {u v : O} (hg : At g x y)
    (hx : B.R.ι u=B.f x) (hy : B.R.ι v=B.f y) : B.Marks g u v := by
  obtain ⟨h,rfl⟩ := hg
  rw [Marks,loc,embed_some,hx,hy]
  have h' : (curve (B.R.ι B.d)).Nonsingular
      (B.R.ι B.d * B.f x) ((B.R.ι B.d)^2 * B.f y) := by
    simpa only [map_mul,map_pow,B.hfd] using
      transfer_ns B.f B.hfd (image_ne B.R B.d B.hd) h
  exact ⟨h',by rw [Point.some.injEq]; simp [B.hfd]⟩

theorem Marks.values {x y : O} {X Y : K} (hh : B.Marks g x y) (hg : At g X Y) :
    B.R.ι x=B.f X ∧ B.R.ι y=B.f Y := by
  obtain ⟨hG,rfl⟩ := hg
  rw [Marks,loc,embed_some] at hh
  obtain ⟨h',he⟩ := hh
  rw [Point.some.injEq] at he
  simp only [map_mul,map_pow,B.hfd] at he
  have hd := image_ne B.R B.d B.hd
  exact ⟨mul_left_cancel₀ hd he.1.symm,mul_left_cancel₀ (pow_ne_zero 2 hd) he.2.symm⟩

end Branch
end FctCube8.C31

end Bundled_C31Lift

/- C31Infinity -/
section Bundled_C31Infinity

namespace FctCube8.C31.Branch

open WeierstrassCurve WeierstrassCurve.Affine
open FctCube8.C5.E7 (curve At Rep embed_some)
@[local simp] private theorem local_map_ofNat_C31Infinity {R S F : Type*}
    [NonAssocSemiring R] [NonAssocSemiring S] [FunLike F R S] [RingHomClass F R S]
    (f : F) (n : ℕ) [Nat.AtLeastTwo n] : (f ofNat(n) : S) = OfNat.ofNat n :=
  map_ofNat f n

variable {K L O Z E : Type*} [Field K] [Field L] [CommRing O] [CommRing Z] [Field E]
    [DecidableEq K] [DecidableEq L] [CharZero L] {γ : K} {B : Branch O L Z E γ}
    {q : Pencil O} {p : Pencil K} {g h : (curve γ).Point} {X Y : K}
    {r w : O} {s t d : ℤ} {k : ℕ} {M : E}

theorem rep_of_at (hg : At g X Y) {x u : O}
    (hx : B.f X*B.R.ι u=B.R.ι x) (hy : B.f Y*B.R.ι u=1) :
    B.chart.represents g x u := by
  change Rep (B.loc g) (B.R.ι x) (B.R.ι u)
  obtain ⟨h,rfl⟩ := hg
  rw [loc,embed_some]
  change B.f (γ*X)*B.R.ι u=B.R.ι B.d*B.R.ι x ∧
    B.f (γ^2*Y)*B.R.ι u=B.R.ι B.d^2
  rw [map_mul,map_mul,map_pow,B.hfd,mul_assoc,mul_assoc,hx,hy,mul_one]
  exact ⟨rfl,rfl⟩

theorem red_depth (R : Residue O L Z E) (hd : t=31^(k+1)*d) : (t:E)=0 := by
  rw [hd,Int.cast_mul,Int.cast_pow,Int.cast_ofNat,R.char31,
    zero_pow (Nat.succ_ne_zero _),zero_mul]

variable [IsDomain O] [CharZero O]

theorem infinity_variation
    (hg : At g X Y) (hs : ¬ (31:ℤ) ∣ s) (hd : t=31^(k+1)*d)
    (hr : B.R.ι r=(t:L)^2*B.f X) (hw : B.R.ι w=(t:L)^3*B.f Y)
    (hl : 12*w=q.B s t*r+(t:O)^2*q.J s t)
    (hu : B.R.ρ r≠0) (hD : B.R.ρ q.D≠0)
    (hM : B.R.ρ q.D*B.R.ρ B.d*M=12) (π : E →+ F) :
    (s • g,(d:F)*π M) ∈ (B.chart.slot π).S k := by
  have ht := red_depth B.R hd
  have he : 12*B.R.ρ w= -(s:E)*B.R.ρ q.D*B.R.ρ r := by
    simpa [Pencil.B,ht] using congrArg B.R.ρ hl
  have hw' : B.R.ρ w≠0 := by
    intro hz
    have hh := mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr (not_divisible B.R hs)) hD) hu
    exact hh (by rw [← he,hz,mul_zero])
  obtain ⟨j,hj⟩ := (B.R.unit hw').exists_right_inv
  have hrep : B.chart.represents g ((t:O)*r*j) ((t:O)^3*j) := by
    apply rep_of_at hg
    · rw [map_mul,map_mul,map_mul,map_pow,map_intCast,hr]
      ring
    · have h := congrArg B.R.ι hj
      rw [map_mul,hw,map_one] at h
      rw [map_mul,map_pow,map_intCast]
      linear_combination h
  have htd : (t:O)=Chart.p k*(d:O) := by simp [hd,Chart.p]
  rw [htd, mul_assoc (Chart.p k),mul_assoc (Chart.p k)] at hrep
  have hdig : (g,B.R.ρ ((d:O)*r*j)) ∈ B.chart.digits k :=
    ⟨(d:O)*r*j,_,hrep,rfl⟩
  apply B.chart.slot_scaled π hdig
  change -((s:E)*B.R.ρ ((d:O)*r*j))=(d:E)*M*B.R.ρ B.d
  have hj' := congrArg B.R.ρ hj
  rw [map_mul,map_one] at hj'
  rw [map_mul,map_mul,map_intCast]
  apply mul_left_cancel₀ hD
  linear_combination -(d:E)*B.R.ρ j*he+12*(d:E)*hj'-(d:E)*hM

def HasDigit (B : Branch O L Z E γ) (g : (curve γ).Point) (k : ℕ) (d : ℤ) (M : E) :=
  ∀ π : E →+ F, (g,(d:F)*π M) ∈ (B.chart.slot π).S k

theorem infinity_choice (htw : p.Twin γ (s:K) (t:K) g h)
    (hB : B.Match q p) (hl : B.R.LiftSquare) (hs : ¬ (31:ℤ) ∣ s)
    (hd : t=31^(k+1)*d) (hD : B.R.ρ q.D≠0) (hM : B.R.ρ q.D*B.R.ρ B.d*M=12) :
    B.HasDigit (s • g) k d M ∨ B.HasDigit (s • h) k d M := by
  obtain ⟨X,Y,X',Y',hg,hh,hf,hf',hSum,_⟩ := htw
  obtain ⟨r,w,hr,hw,he⟩ := hB.lift hl hf
  obtain ⟨r',w',hr',hw',he'⟩ := hB.lift hl hf'
  have hrSum : 144*(r+r')= -q.lin B.d s t := by
    apply B.R.inj
    rw [map_mul,map_ofNat,map_add,hr,hr',map_neg,(hB.coeffs s t).2.2.1]
    have h := congrArg B.f hSum
    simp only [map_add,map_mul,map_pow,map_ofNat,map_intCast,map_neg] at h
    linear_combination h
  have ht := red_depth B.R hd
  have hres : 144*(B.R.ρ r+B.R.ρ r')=B.R.ρ B.d*((s:E)*B.R.ρ q.D)^2 := by
    simpa [Pencil.lin,Pencil.B,ht] using congrArg B.R.ρ hrSum
  by_cases hu : B.R.ρ r≠0
  · exact Or.inl (infinity_variation hg hs hd hr hw he hu hD hM)
  have hu' : B.R.ρ r'≠0 := by
    intro hz
    apply mul_ne_zero B.hd (pow_ne_zero 2 (mul_ne_zero (not_divisible B.R hs) hD))
    rw [← hres,not_ne_iff.mp hu,hz,add_zero,mul_zero]
  exact Or.inr (infinity_variation hh hs hd hr' hw' he' hu' hD hM)

end FctCube8.C31.Branch

end Bundled_C31Infinity

/- C31Frame -/
section Bundled_C31Frame

namespace FctCube8.C31.Test
open WeierstrassCurve WeierstrassCurve.Affine
open FctCube8.C5.E7 (curve At elliptic monic)
@[local simp] private theorem local_map_ofNat_C31Frame {R S F : Type*}
    [NonAssocSemiring R] [NonAssocSemiring S] [FunLike F R S] [RingHomClass F R S]
    (f : F) (n : ℕ) [Nat.AtLeastTwo n] : (f ofNat(n) : S) = OfNat.ofNat n :=
  map_ofNat f n

variable {K L O : Type*} [Field K] [Field L] [CommRing O]
    {c : Coordinates K} {k₀ : ℤ}

structure Frame (c : Coordinates K) where
  P : (curve c.γ).Point
  Q : (curve c.γ).Point
  S : (curve c.γ).Point
  T : (curve c.γ).Point
  H : (curve c.γ).Point
  hP : At P c.P.1 c.P.2
  hQ : At Q c.Q.1 c.Q.2
  hS : At S c.S.1 c.S.2
  hT : At T c.T.1 c.T.2
  hH : At H c.R₀.1 c.R₀.2

theorem frame [CharZero K] (hc : c.Sound k₀) : Nonempty (Frame c) := by
  have create (x : K × K) (he : c.On x) : ∃ g : (curve c.γ).Point, At g x.1 x.2 := by
    let _ := elliptic hc.nonzero
    exact ⟨_,equation_iff_nonsingular.mp (monic he),rfl⟩
  obtain ⟨P,hP⟩ := create _ hc.onP
  obtain ⟨Q,hQ⟩ := create _ hc.onQ
  obtain ⟨S,hS⟩ := create _ hc.onS
  obtain ⟨T,hT⟩ := create _ hc.onT
  obtain ⟨H,hH⟩ := create _ hc.onR
  exact ⟨⟨P,Q,S,T,H,hP,hQ,hS,hT,hH⟩⟩

variable [DecidableEq K] [DecidableEq L] [CharZero L]
    {B : Branch O L Z E c.γ} {J : Site} {W : Frame c}

theorem track_pair {u : O × O} {x : K × K} {v : Z × Z} {g : (curve c.γ).Point}
    (hg : At g x.1 x.2) (hf : (B.R.ι u.1,B.R.ι u.2)=(B.f x.1,B.f x.2))
    (hv : (B.R.τ u.1,B.R.τ u.2)=v) : B.Track g v :=
  ⟨u.1,u.2,Branch.marks_of_global hg (congrArg Prod.fst hf) (congrArg Prod.snd hf),
    congrArg Prod.fst hv,congrArg Prod.snd hv⟩

variable [IsDomain O] [CharZero O]

def Calibrated (W : Frame c) (B : Branch O L Z E c.γ) (J : Site) : Prop :=
  ∀ π : E →+ F, (W.P,π (Q3.red J.p)) ∈ (B.chart.slot π).S 0 ∧
    (W.Q,π (Q3.red J.q)) ∈ (B.chart.slot π).S 0 ∧
    (W.S,π (Q3.red J.s)) ∈ (B.chart.slot π).S 0 ∧
    (W.T,π (Q3.red J.u)) ∈ (B.chart.slot π).S 0

theorem Calibrated.hits (hw : Calibrated W B J)
    {g : (curve c.γ).Point} {k : ℕ} {d : ℤ} {finite : Bool}
    (hv : B.HasDigit g k d (Q3.red (J.M finite))) :
    Hits W.P W.Q W.S W.T g k (d:F) (J.pair finite) := by
  have e (π : E →+ F) : Hit W.P W.Q W.S W.T g k (d:F) (J.row π finite) :=
    ⟨B.chart.slot π,(hw π).1,(hw π).2.1,(hw π).2.2.1,(hw π).2.2.2,hv π⟩
  exact ⟨e Q3.reAddHom,e Q3.imAddHom⟩

theorem calibrations {l : Coordinates O} (W : Frame c) {κ : Z} {hs : Steps}
    (hb : B.R.red=Q3.red) (he : l.map B.R.ι=c.map B.f)
    (hd : B.d=l.γ) (hst : (l.map B.R.τ).atSite J κ) (hcheck : J.checked κ hs=true) :
    Calibrated W B J := by
  obtain ⟨hγ,_,_,_,_,_,hP,hQ,hS,hT,_⟩ := hst
  have ht : B.R.τ B.d=J.γ := hd ▸ hγ
  have tp := track_pair (B:=B) (u:=l.P) (x:=c.P) W.hP (congrArg Coordinates.P he) hP
  have tq := track_pair (B:=B) (u:=l.Q) (x:=c.Q) W.hQ (congrArg Coordinates.Q he) hQ
  have ts := track_pair (B:=B) (u:=l.S) (x:=c.S) W.hS (congrArg Coordinates.S he) hS
  have tt := track_pair (B:=B) (u:=l.T) (x:=c.T) W.hT (congrArg Coordinates.T he) hT
  simp only [Site.checked,Bool.and_eq_true] at hcheck
  obtain ⟨⟨⟨⟨_,cp⟩,cq⟩,cs⟩,ct⟩ := hcheck
  rw [← hb] at cp cq cs ct
  intro π
  rw [← hb]
  exact ⟨tp.calibrated ht cp π,tq.calibrated ht cq π,ts.calibrated ht cs π,
    tt.calibrated ht ct π⟩

end FctCube8.C31.Test

end Bundled_C31Frame

/- C31FiniteLift -/
section Bundled_C31FiniteLift

namespace FctCube8.C31

open WeierstrassCurve WeierstrassCurve.Affine
open FctCube8.C5.E7 (curve At)
@[local simp] private theorem local_map_ofNat_C31FiniteLift {R S F : Type*}
    [NonAssocSemiring R] [NonAssocSemiring S] [FunLike F R S] [RingHomClass F R S]
    (f : F) (n : ℕ) [Nat.AtLeastTwo n] : (f ofNat(n) : S) = OfNat.ofNat n :=
  map_ofNat f n

variable {K L O Z E : Type*} [Field K] [Field L] [CommRing O] [CommRing Z] [Field E]

theorem Pencil.mapFiber {R R' : Type*} [CommRing R] [CommRing R']
    {p : Pencil R} {γ s t x y : R} (f : R →+* R') (h : p.Fiber γ s t x y) :
    (p.map f).Fiber (f γ) (f s) (f t) (f x) (f y) := by
  obtain ⟨hx,hy⟩ := h
  unfold Root at hx
  constructor
  · simpa only [map,Root,lin,constant,B,J,map_add,map_sub,map_mul,map_pow,
      map_zero,map_ofNat] using congrArg f hx
  · simpa only [map,B,J,map_add,map_sub,map_mul,map_pow,map_ofNat] using congrArg f hy

theorem Pencil.fiberHomogeneous {p : Pencil O} {γ κ x y : O} (t : O)
    (h : p.Fiber γ κ 1 x y) : p.Fiber γ (κ*t) t x y := by
  obtain ⟨hx,hy⟩ := h
  unfold Root constant lin B J at hx
  constructor
  · unfold Root constant lin B J
    linear_combination t^2*hx
  · unfold B J at hy ⊢
    linear_combination t*hy

theorem Pencil.fiberAt {p : Pencil O} {γ κ x y : O} {k₀ s t : ℤ}
    (h : p.Fiber γ κ 1 x y) (hk : κ*2=(k₀:O))
    (hz : (2:O)*(s:O)-(k₀:O)*(t:O)=0) (h₂ : IsUnit (2:O)) :
    p.Fiber γ s t x y := by
  have he : (s:O)=κ*t := by
    apply h₂.mul_left_cancel
    linear_combination hz-(t:O)*hk
  rw [he]; exact fiberHomogeneous _ h

theorem Pencil.choose_root {p : Pencil E} {γ s t x x' x₀ : E}
    (hc : 144*t^2≠0) (h0 : p.Root γ s t x₀)
    (hs : 144*t^2*(x+x')= -p.lin γ s t) (hp : 144*t^2*(x*x')=p.constant γ s t) :
    x=x₀ ∨ x'=x₀ := by
  unfold Root at h0
  have he : 144*t^2*((x-x₀)*(x'-x₀))=0 := by
    linear_combination h0-x₀*hs+hp
  exact (mul_eq_zero.mp ((mul_eq_zero.mp he).resolve_left hc)).imp
    sub_eq_zero.mp sub_eq_zero.mp

namespace Branch
variable {γ : K} {B : Branch O L Z E γ} {q : Pencil O} {p : Pencil K}
    {s t : ℤ} {X Y : K} {x y : O}

theorem Match.transport (hB : B.Match q p) {s t : O} {S T : K}
    (hs : B.R.ι s=B.f S) (ht : B.R.ι t=B.f T)
    (hx : B.R.ι x=B.f X) (hy : B.R.ι y=B.f Y) (h : p.Fiber γ S T X Y) :
    q.Fiber B.d s t x y := by
  have hf := Pencil.mapFiber B.f h
  rw [B.hfd,← hs,← ht,← hx,← hy,← (show q.map B.R.ι=p.map B.f from hB)] at hf
  obtain ⟨h1,h2⟩ := hf
  constructor
  · unfold Pencil.Root
    apply B.R.inj
    simpa only [Pencil.map,Pencil.Root,Pencil.lin,Pencil.constant,Pencil.B,Pencil.J,
      map_add,map_sub,map_mul,map_pow,map_zero,map_ofNat] using h1
  · apply B.R.inj
    simpa only [Pencil.map,Pencil.B,Pencil.J,map_add,map_sub,map_mul,map_pow,map_ofNat] using h2

variable [DecidableEq K] [DecidableEq L] [CharZero L] {g : (curve γ).Point}

theorem Match.finite_lift (hB : B.Match q p) (hl : B.R.LiftSquare)
    (ht : ¬ (31:ℤ) ∣ t) (hg : At g X Y) (hf : p.Fiber γ s t X Y) :
    ∃ x y : O, B.Marks g x y ∧ q.Fiber B.d s t x y := by
  obtain ⟨r,w,hr,hw,_⟩ := hB.lift hl hf
  have hu : IsUnit (t:O) := B.R.unit (by rw [map_intCast]; exact not_divisible B.R ht)
  obtain ⟨x,hx⟩ := Residue.solve_integral (R:=B.R) (x:=B.f X) (b:=r) (hu.pow 2)
    (by rw [map_pow,map_intCast,hr])
  obtain ⟨y,hy⟩ := Residue.solve_integral (R:=B.R) (x:=B.f Y) (b:=w) (hu.pow 3)
    (by rw [map_pow,map_intCast,hw])
  exact ⟨x,y,marks_of_global hg hx hy,hB.transport (by simp) (by simp) hx hy hf⟩

theorem Match.reduction (hB : B.Match q p) (ht : ¬ (31:ℤ) ∣ t)
    {x' y' : O} {X' Y' : K} {g' : (curve γ).Point} {x₀ y₀ : O}
    (hg : At g X Y) (hm : B.Marks g x y) (hg' : At g' X' Y') (hm' : B.Marks g' x' y')
    (h0 : (q.map B.R.ρ).Fiber (B.R.ρ B.d) (s:E) (t:E) (B.R.ρ x₀) (B.R.ρ y₀))
    (hs : 144*(t:K)^2*(X+X')= -p.lin γ s t)
    (hp : 144*(t:K)^2*(X*X')=p.constant γ s t) :
    B.R.ρ x=B.R.ρ x₀ ∨ B.R.ρ x'=B.R.ρ x₀ := by
  obtain ⟨_,_,hb,hc⟩ := hB.coeffs s t
  have hs' : 144*(t:O)^2*(x+x')= -q.lin B.d s t := by
    apply B.R.inj
    rw [map_mul,map_mul,map_ofNat,map_pow,map_intCast,map_add,(hm.values hg).1,
      (hm'.values hg').1,map_neg,hb]
    simpa only [map_mul,map_add,map_ofNat,map_pow,map_intCast,map_neg] using congrArg B.f hs
  have hp' : 144*(t:O)^2*(x*x')=q.constant B.d s t := by
    apply B.R.inj
    rw [map_mul,map_mul,map_ofNat,map_pow,map_intCast,map_mul,(hm.values hg).1,
      (hm'.values hg').1,hc]
    simpa only [map_mul,map_ofNat,map_pow,map_intCast] using congrArg B.f hp
  have hu : (144:E)≠0 := by simpa using not_divisible B.R (U:=144) (by norm_num)
  apply Pencil.choose_root (mul_ne_zero hu (pow_ne_zero 2 (not_divisible B.R ht))) h0.1
  · simpa [Pencil.map,Pencil.lin,Pencil.B] using congrArg B.R.ρ hs'
  · simpa [Pencil.map,Pencil.constant,Pencil.lin,Pencil.B,Pencil.J] using congrArg B.R.ρ hp'

end Branch
end FctCube8.C31

end Bundled_C31FiniteLift

/- C31FiniteChoice -/
section Bundled_C31FiniteChoice

namespace FctCube8.C31.Branch
open WeierstrassCurve WeierstrassCurve.Affine
open FctCube8.C5.E7 (curve At)
@[local simp] private theorem local_map_ofNat_C31FiniteChoice {R S F : Type*}
    [NonAssocSemiring R] [NonAssocSemiring S] [FunLike F R S] [RingHomClass F R S]
    (f : F) (n : ℕ) [Nat.AtLeastTwo n] : (f ofNat(n) : S) = OfNat.ofNat n :=
  map_ofNat f n

variable {K L O Z E : Type*} [Field K] [Field L] [CommRing O] [CommRing Z] [Field E]
    [DecidableEq K] [DecidableEq L] [CharZero L] {γ : K} {B : Branch O L Z E γ}
    {q : Pencil O} {p : Pencil K} {g h H : (curve γ).Point}
    {x y x₀ y₀ κ : O} {s t d k₀ : ℤ} {k : ℕ} {M : E}

theorem reference_reduction (hf : q.Fiber B.d κ 1 x₀ y₀) (hk : κ*2=(k₀:O))
    (hd : 2*s-k₀*t=31^(k+1)*d) :
    (q.map B.R.ρ).Fiber (B.R.ρ B.d) (s:E) (t:E) (B.R.ρ x₀) (B.R.ρ y₀) := by
  have hf' := Pencil.mapFiber B.R.ρ hf
  rw [map_one] at hf'
  have hk' := congrArg B.R.ρ hk
  rw [map_mul,map_ofNat,map_intCast] at hk'
  have hz := red_depth B.R hd
  rw [Int.cast_sub,Int.cast_mul,Int.cast_ofNat,Int.cast_mul] at hz
  have hu : (2:E)≠0 := by simpa using not_divisible B.R (U:=2) (by norm_num)
  exact Pencil.fiberAt hf' hk' hz (isUnit_iff_ne_zero.mpr hu)

variable [IsDomain O] [CharZero O]

def FiniteTangent (B : Branch O L Z E γ) (q : Pencil O) (κ x₀ y₀ : O) (M : E) : Prop :=
  B.R.ρ (2*y₀)≠0 ∧ B.R.ρ (q.D*x₀+q.E)≠0 ∧
  B.R.ρ ((q.A-κ*q.D)*2*B.d*y₀-12*(3*x₀^2+4*x₀+2))*M=B.R.ρ (q.D*x₀+q.E)

theorem finite_digit (hH : B.Marks H x₀ y₀) (hf : q.Fiber B.d κ 1 x₀ y₀)
    (hk : κ*2=(k₀:O)) (ht : ¬ (31:ℤ) ∣ t)
    (hd : 2*s-k₀*t=31^(k+1)*d) (hM : B.FiniteTangent q κ x₀ y₀ M)
    (hg : B.Marks g x y) (hw : q.Fiber B.d s t x y) (hx : B.R.ρ x=B.R.ρ x₀) :
    B.HasDigit ((2*t) • (g-H)) k d M := by
  have hb := reference_reduction hf hk hd
  have hl := (Pencil.mapFiber B.R.ρ hw).2
  rw [map_intCast,map_intCast,hx,← hb.2] at hl
  have hu : (12:E)≠0 := by simpa using not_divisible B.R (U:=12) (by norm_num)
  have hy := mul_left_cancel₀ (mul_ne_zero hu (not_divisible B.R ht)) hl
  have hbase : (q.A-κ*q.D)*x₀-12*y₀+(q.C-κ*q.E)=0 := by
    simpa only [Pencil.B,Pencil.J,one_mul,mul_one] using
      (show q.B κ 1*x₀-12*1*y₀+q.J κ 1=0 by linear_combination -hf.2)
  have hline : ((2*t:ℤ):O)*((q.A-κ*q.D)*x-12*y+(q.C-κ*q.E)) =
      ((2*s-k₀*t:ℤ):O)*(q.D*x+q.E) := by
    have hh := hw.2
    unfold Pencil.B Pencil.J at hh
    push_cast
    linear_combination -2*hh-(t:O)*(q.D*x+q.E)*hk
  have hU : ¬ (31:ℤ) ∣ 2*t :=
    fun h => ht (((by decide : Prime (31:ℤ)).dvd_or_dvd h).resolve_left (by norm_num))
  obtain ⟨h1,h2,h3⟩ := hM
  have hδ := (mul_ne_zero_iff.mp (h3.symm ▸ h2 : B.R.ρ ((q.A-κ*q.D)*2*B.d*y₀-
    12*(3*x₀^2+4*x₀+2))*M≠0)).1
  exact finite_variation hg hH hx hy h1 hbase hline hU hd hδ h3

theorem finite_choice (htw : p.Twin γ (s:K) (t:K) g h)
    (hB : B.Match q p) (hl : B.R.LiftSquare)
    (hH : B.Marks H x₀ y₀) (hf : q.Fiber B.d κ 1 x₀ y₀)
    (hk : κ*2=(k₀:O)) (ht : ¬ (31:ℤ) ∣ t)
    (hd : 2*s-k₀*t=31^(k+1)*d) (hM : B.FiniteTangent q κ x₀ y₀ M) :
    B.HasDigit ((2*t) • (g-H)) k d M ∨ B.HasDigit ((2*t) • (h-H)) k d M := by
  obtain ⟨X,Y,X',Y',hg,hh,hf1,hf2,hSum,hProd⟩ := htw
  obtain ⟨x,y,hm,hw⟩ := hB.finite_lift hl ht hg hf1
  obtain ⟨x',y',hm',hw'⟩ := hB.finite_lift hl ht hh hf2
  have hred := reference_reduction hf hk hd
  rcases hB.reduction ht hg hm hh hm' hred hSum hProd with hx|hx'
  · exact Or.inl (finite_digit hH hf hk ht hd hM hm hw hx)
  · exact Or.inr (finite_digit hH hf hk ht hd hM hm' hw' hx')

end FctCube8.C31.Branch

end Bundled_C31FiniteChoice

/- C31Prepared -/
section Bundled_C31Prepared

namespace FctCube8.C31.Test
open WeierstrassCurve WeierstrassCurve.Affine
open FctCube8.C5.E7 (curve At)
@[local simp] private theorem local_map_ofNat_C31Prepared {R S F : Type*}
    [NonAssocSemiring R] [NonAssocSemiring S] [FunLike F R S] [RingHomClass F R S]
    (f : F) (n : ℕ) [Nat.AtLeastTwo n] : (f ofNat(n) : S) = OfNat.ofNat n :=
  map_ofNat f n

variable {K L O : Type*} [Field K] [Field L] [CommRing O]
    {c : Coordinates K} {k₀ : ℤ} {J : Site} {R : Residue O L Z E}

theorem site_values {κ : Z} {hs : Steps} (h : J.checked κ hs=true) :
    Q3.red J.γ≠0 ∧ Q3.red J.D≠0 ∧ Q3.red J.R.2≠0 ∧ Q3.red (J.D*J.R.1+J.H)≠0 ∧
    Q3.red (J.D*J.γ*J.inf)=12 ∧
    Q3.red (((J.A-κ*J.D)*2*J.γ*J.R.2-12*Cal.df J.R.1)*J.fin)=Q3.red (J.D*J.R.1+J.H) := by
  simp only [Site.checked,Site.geometric,Cal.unit,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_,h1⟩,h2⟩,_⟩,h3⟩,h4⟩,_⟩,h5⟩,h6⟩,_⟩,_⟩,_⟩,_⟩ := h
  exact ⟨h1,h2,h3,h4,h5,h6⟩

theorem tangent_data {l : Coordinates O} {κ : Z} {hs : Steps}
    (hr : R.red=Q3.red) (hst : (l.map R.τ).atSite J κ) (h : J.checked κ hs=true) :
    R.ρ l.γ≠0 ∧ R.ρ l.pencil.D≠0 ∧ R.ρ l.pencil.D*R.ρ l.γ*Q3.red J.inf=12 ∧
    R.ρ (2*l.R₀.2)≠0 ∧ R.ρ (l.pencil.D*l.R₀.1+l.pencil.E)≠0 ∧
    R.ρ ((l.pencil.A-l.κ*l.pencil.D)*2*l.γ*l.R₀.2-12*(3*l.R₀.1^2+4*l.R₀.1+2))*Q3.red J.fin=
      R.ρ (l.pencil.D*l.R₀.1+l.pencil.E) := by
  obtain ⟨hγ,hκ,ha,_,hd,he,_,_,_,_,hR⟩ := hst
  dsimp only [Coordinates.map,Pencil.map] at hγ hκ ha hd he hR
  have hx : R.τ l.R₀.1=J.R.1 := congrArg Prod.fst hR
  have hy : R.τ l.R₀.2=J.R.2 := congrArg Prod.snd hR
  obtain ⟨h1,h2,h3,h4,h5,h6⟩ := site_values h
  have hh (x : O) : R.ρ x=Q3.red (R.τ x) := by rw [R.compat,hr]
  refine ⟨by rw [hh,hγ];exact h1,by rw [hh,hd]; exact h2,?_,?_,?_,?_⟩
  · rw [hh,hh,hd,hγ,← map_mul,← map_mul,h5]
  · rw [map_mul,map_ofNat,hh,hy]
    have h₂ : (2:E)≠0 := by simpa using not_divisible R (U:=2) (by norm_num)
    exact mul_ne_zero h₂ h3
  · rw [hh,map_add,map_mul,hd,hx,he]; exact h4
  · rw [hh,hh,← map_mul]
    simpa only [map_mul,map_add,map_sub,map_ofNat,map_pow,ha,hκ,hd,hγ,hy,hx,he,Cal.df]
      using h6

variable [DecidableEq K] [DecidableEq L] [CharZero L] [IsDomain O] [CharZero O]

structure Prepared (W : Frame c) (J : Site) (k₀ : ℤ)
    (B : Branch O L Z E c.γ) (q : Pencil O) (κ x y : O) : Prop where
  lift : B.R.LiftSquare
  match_pencil : B.Match q c.pencil
  cal : Calibrated W B J
  hH : B.Marks W.H x y
  fiber : q.Fiber B.d κ 1 x y
  center : κ*2=(k₀:O)
  hD : B.R.ρ q.D≠0
  inf : B.R.ρ q.D*B.R.ρ B.d*Q3.red J.inf=12
  fin : B.FiniteTangent q κ x y (Q3.red J.fin)

theorem prepare (W : Frame c) (hc : c.Sound k₀) (hr : R.red=Q3.red)
    (hl : R.LiftSquare) (hL : Coordinates.Linked R c J) :
    ∃ (B : Branch O L Z E c.γ) (q : Pencil O) (κ x y : O), Prepared W J k₀ B q κ x y := by
  obtain ⟨l,f,κ,hs,hf,hst,hcheck⟩ := hL
  have hγ : R.ι l.γ=f c.γ := congrArg Coordinates.γ hf
  have hκ : R.ι l.κ=f c.κ := congrArg Coordinates.κ hf
  have hx : R.ι l.R₀.1=f c.R₀.1 := congrArg (fun c => c.R₀.1) hf
  have hy : R.ι l.R₀.2=f c.R₀.2 := congrArg (fun c => c.R₀.2) hf
  obtain ⟨hu,hD,hi,h2,hn,hM⟩ := tangent_data hr hst hcheck
  let B : Branch O L Z E c.γ := ⟨R,f,l.γ,hγ.symm,hu⟩
  have hB : B.Match l.pencil c.pencil := congrArg Coordinates.pencil hf
  refine ⟨B,l.pencil,l.κ,l.R₀.1,l.R₀.2,hl,hB,calibrations W hr hf rfl hst hcheck,
    Branch.marks_of_global W.hH hx hy,?_,?_,hD,hi,h2,hn,hM⟩
  · exact hB.transport hκ (by rw [map_one,map_one]) hx hy hc.fiber
  · apply R.inj
    rw [map_mul,hκ,map_ofNat,map_intCast]
    simpa only [map_mul,map_ofNat,map_intCast] using congrArg f hc.center

end FctCube8.C31.Test

end Bundled_C31Prepared

/- C31Rigid -/
section Bundled_C31Rigid

namespace FctCube8.C31.Test
open WeierstrassCurve WeierstrassCurve.Affine
open FctCube8.C5.E7 (curve)
@[local simp] private theorem local_map_ofNat_C31Rigid {R S F : Type*}
    [NonAssocSemiring R] [NonAssocSemiring S] [FunLike F R S] [RingHomClass F R S]
    (f : F) (n : ℕ) [Nat.AtLeastTwo n] : (f ofNat(n) : S) = OfNat.ofNat n :=
  map_ofNat f n

variable {K L O : Type*} [Field K] [Field L] [CommRing O]
    [DecidableEq K] [DecidableEq L] [CharZero L] [IsDomain O] [CharZero O]
    {c : Coordinates K} {k₀ s t : ℤ} {R : Residue O L Z E} {J : Site}
    {g h : (curve c.γ).Point}

theorem hits_infinity (W : Frame c) (hc : c.Sound k₀)
    (hr : R.red=Q3.red) (hl : R.LiftSquare) (hL : Coordinates.Linked R c J)
    (htw : c.pencil.Twin c.γ (s:K) (t:K) g h) (hs : ¬(31:ℤ) ∣ s)
    {k : ℕ} {d : ℤ} (hd : t=31^(k+1)*d) :
    Hits W.P W.Q W.S W.T (s • g) k (d:F) (J.pair false) ∨
    Hits W.P W.Q W.S W.T (s • h) k (d:F) (J.pair false) := by
  obtain ⟨B,q,κ,x,y,hp⟩ := prepare W hc hr hl hL
  exact (Branch.infinity_choice htw hp.match_pencil hp.lift hs hd hp.hD hp.inf).imp
    (hp.cal.hits (finite:=false)) (hp.cal.hits (finite:=false))

theorem hits_finite (W : Frame c) (hc : c.Sound k₀)
    (hr : R.red=Q3.red) (hl : R.LiftSquare) (hL : Coordinates.Linked R c J)
    (htw : c.pencil.Twin c.γ (s:K) (t:K) g h) (ht : ¬(31:ℤ) ∣ t)
    {k : ℕ} {d : ℤ} (hd : 2*s-k₀*t=31^(k+1)*d) :
    Hits W.P W.Q W.S W.T ((2*t) • (g-W.H)) k (d:F) (J.pair true) ∨
    Hits W.P W.Q W.S W.T ((2*t) • (h-W.H)) k (d:F) (J.pair true) := by
  obtain ⟨B,q,κ,x,y,hp⟩ := prepare W hc hr hl hL
  exact (Branch.finite_choice htw hp.match_pencil hp.lift hp.hH hp.fiber hp.center ht hd hp.fin).imp
    (hp.cal.hits (finite:=true)) (hp.cal.hits (finite:=true))

variable [CharZero K] [Module.Finite ℤ (curve c.γ).Point] {J0 J1 J2 J3 J4 : Site}

theorem discs (hc : c.Sound k₀) (hr : R.red=Q3.red) (hl : R.LiftSquare)
    (h0 : Coordinates.Linked R c J0) (h1 : Coordinates.Linked R c J1)
    (h2 : Coordinates.Linked R c J2) (h3 : Coordinates.Linked R c J3)
    (h4 : Coordinates.Linked R c J4)
    (hpass : ∀ finite : Bool, Pass (Site.profile J0 J1 J2 J3 J4 finite))
    (hrank : Module.finrank ℤ (curve c.γ).Point ≤ 4)
    (hcop : ¬((31:ℤ) ∣ s ∧ (31:ℤ) ∣ t))
    (hd : IsSquare (c.pencil.discr c.γ (s:K) (t:K))) :
    ((31:ℤ) ∣ t → t=0) ∧ ((31:ℤ) ∣ (2*s-k₀*t) → 2*s=k₀*t) := by
  have unit_t (hz : (31:ℤ) ∣ (2*s-k₀*t)) : ¬(31:ℤ) ∣ t := by
    intro ht
    have h2s : (31:ℤ) ∣ 2*s := (dvd_sub_left (dvd_mul_of_dvd_right ht k₀)).mp hz
    exact hcop ⟨((by decide : Prime (31:ℤ)).dvd_or_dvd h2s).resolve_left (by norm_num),ht⟩
  by_cases ht : t=0
  · exact ⟨fun _ => ht,fun hz => (unit_t hz (ht ▸ dvd_zero _)).elim⟩
  obtain ⟨g,h,htw⟩ := Pencil.twins hc.valid hc.nonzero (by exact_mod_cast ht : (t:K)≠0) hd
  obtain ⟨W⟩ := frame hc
  constructor
  · intro hz
    have hs : ¬(31:ℤ) ∣ s := fun hh => hcop ⟨hh,hz⟩
    apply rigid (P:=W.P) (Q:=W.Q) (S:=W.S) (T:=W.T) (W:=s • g) (Y:=s • h)
      hrank (hpass false) hz
    intro k d e
    have hi {J : Site} (hJ : Coordinates.Linked R c J) := hits_infinity W hc hr hl hJ htw hs e
    exact ⟨(hi h0).imp And.left And.left,hi h1,hi h2,hi h3,hi h4⟩
  · intro hz
    apply sub_eq_zero.mp
    apply rigid (P:=W.P) (Q:=W.Q) (S:=W.S) (T:=W.T)
      (W:=(2*t) • (g-W.H)) (Y:=(2*t) • (h-W.H)) hrank (hpass true) hz
    intro k d e
    have hi {J : Site} (hJ : Coordinates.Linked R c J) := hits_finite W hc hr hl hJ htw (unit_t hz) e
    exact ⟨(hi h0).imp And.left And.left,hi h1,hi h2,hi h3,hi h4⟩

end FctCube8.C31.Test

end Bundled_C31Rigid

/- TowerSupport -/
section Bundled_TowerSupport

namespace FctCube8.Tower
open ValuationSubring
variable {K L : Type} [Field K] [Field L]

def Supported (x : K) : Prop :=
  ∀ A : ValuationSubring K, A.valuation 2=1 → A.valuation 3=1 →
    ∃ y : K, A.valuation x = A.valuation y ^ 2

def AwayUnit (x : K) : Prop :=
  ∀ A : ValuationSubring K, A.valuation 2=1 → A.valuation 3=1 → A.valuation x = 1

theorem AwayUnit.supported {x : K} (h : AwayUnit x) : Supported x := by
  intro A h2 h3
  exact ⟨1,by rw [h A h2 h3,map_one,one_pow]⟩

theorem Supported.mul {x y : K} (hx : Supported x) (hy : Supported y) :
    Supported (x*y) := by
  intro A h2 h3
  obtain ⟨s,hs⟩ := hx A h2 h3
  obtain ⟨t,ht⟩ := hy A h2 h3
  exact ⟨s*t,by rw [map_mul,map_mul,hs,ht,mul_pow]⟩

theorem Supported.div {x y : K} (hx : Supported x) (hy : Supported y) :
    Supported (x/y) := by
  intro A h2 h3
  obtain ⟨s,hs⟩ := hx A h2 h3
  obtain ⟨t,ht⟩ := hy A h2 h3
  exact ⟨s/t,by rw [map_div₀,map_div₀,hs,ht,div_pow]⟩

theorem supported_sq (x : K) : Supported (x^2) := by
  intro A _ _
  exact ⟨x,map_pow _ _ _⟩

theorem valuation_comap_le (A : ValuationSubring L) (f : K →+* L) (x y : K) :
    (A.comap f).valuation x ≤ (A.comap f).valuation y ↔
    A.valuation (f x) ≤ A.valuation (f y) := by
  rw [valuation_le_iff,valuation_le_iff]
  constructor
  · rintro ⟨u,hu⟩
    refine ⟨⟨f u,u.property⟩,?_⟩
    change f u * f y = f x
    rw [← map_mul,hu]
  · rintro ⟨u,hu⟩
    by_cases hy : y=0
    · rw [hy,map_zero,mul_zero] at hu
      have hx : x=0 := f.injective (hu.symm.trans (map_zero f).symm)
      exact ⟨0,by rw [hx,hy,mul_zero]⟩
    have hfy : f y ≠ 0 := (map_ne_zero_iff f f.injective).mpr hy
    have hux : f (x/y) = ↑u := by rw [map_div₀,←hu,mul_div_cancel_right₀ _ hfy]
    refine ⟨⟨x/y,?_⟩,div_mul_cancel₀ _ hy⟩
    rw [mem_comap,hux]
    exact u.property

theorem valuation_comap_eq (A : ValuationSubring L) (f : K →+* L) (x y : K) :
    (A.comap f).valuation x = (A.comap f).valuation y ↔
    A.valuation (f x) = A.valuation (f y) := by
  rw [le_antisymm_iff,le_antisymm_iff,valuation_comap_le,valuation_comap_le]

theorem valuation_comap_one (A : ValuationSubring L) (f : K →+* L) (x : K) :
    (A.comap f).valuation x = 1 ↔ A.valuation (f x) = 1 := by
  simpa only [map_one] using valuation_comap_eq A f x 1

theorem Supported.map {x : K} (h : Supported x) (f : K →+* L) : Supported (f x) := by
  intro A h2 h3
  obtain ⟨y,hy⟩ := h (A.comap f)
    ((valuation_comap_one A f 2).mpr (by simpa only [map_ofNat] using h2))
    ((valuation_comap_one A f 3).mpr (by simpa only [map_ofNat] using h3))
  rw [←map_pow,valuation_comap_eq] at hy
  exact ⟨f y,by rw [hy,map_pow,map_pow]⟩

theorem AwayUnit.map {x : K} (h : AwayUnit x) (f : K →+* L) : AwayUnit (f x) := by
  intro A h2 h3
  apply (valuation_comap_one A f x).mp
  exact h (A.comap f)
    ((valuation_comap_one A f 2).mpr (by simpa only [map_ofNat] using h2))
    ((valuation_comap_one A f 3).mpr (by simpa only [map_ofNat] using h3))

theorem extend (f : K →+* L) (B : ValuationSubring K) :
    ∃ A : ValuationSubring L, A.comap f = B := by
  let F := f.comp B.subtype
  obtain ⟨A,hA,hlocal⟩ := IsLocalRing.exists_factor_valuationRing F
  refine ⟨A,?_⟩
  ext x
  rw [mem_comap]
  constructor
  · intro hx
    by_cases hxB : x ∈ B
    · exact hxB
    have hx0 : x ≠ 0 := fun h => hxB (h ▸ B.zero_mem)
    let z : B := ⟨x⁻¹,(B.mem_or_inv_mem x).resolve_left hxB⟩
    have hunit : IsUnit (F.codRestrict A.toSubring hA z) := by
      apply isUnit_iff_exists_inv.mpr
      refine ⟨⟨f x,hx⟩,Subtype.ext ?_⟩
      change f x⁻¹ * f x = 1
      rw [←map_mul,inv_mul_cancel₀ hx0,map_one]
    have hz : IsUnit z := IsUnit.of_map (F.codRestrict A.toSubring hA) z hunit
    obtain ⟨a,ha⟩ := isUnit_iff_exists_inv.mp hz
    have hax : x⁻¹ * (a:K) = 1 := congrArg Subtype.val ha
    have heq : (a:K) = x := by
      calc
        _ = x*(x⁻¹*(a:K)) := (mul_inv_cancel_left₀ hx0 _).symm
        _ = x := by rw [hax,mul_one]
    exact heq ▸ a.property
  · intro hx
    exact hA ⟨x,hx⟩

theorem elliptic_x {a b x y : K}
    (ha : ∀ A : ValuationSubring K, A.valuation 2=1 → A.valuation 3=1 → A.valuation a ≤ 1)
    (hb : AwayUnit b) (he : y^2=x*(x^2+a*x+b)) : Supported x := by
  intro A h2 h3
  let v := A.valuation
  have hA : v a ≤ 1 := ha A h2 h3
  have hB : v b = 1 := hb A h2 h3
  have hy := congrArg v he
  rw [map_pow,map_mul] at hy
  rcases lt_trichotomy (v x) 1 with h|h|h
  · have hleft : v (x^2+a*x)<v b := by
      rw [hB]
      apply v.map_add_lt
      · rw [map_pow]
        exact pow_lt_one₀ zero_le h (by decide)
      · rw [map_mul]
        exact (mul_le_of_le_one_left zero_le hA).trans_lt h
    rw [v.map_add_eq_of_lt_right hleft,hB,mul_one] at hy
    exact ⟨y,hy.symm⟩
  · exact ⟨1,by rw [map_one,one_pow]; exact h⟩
  · have hx2 : v x < v (x^2) := by
      rw [map_pow,sq]
      exact lt_mul_of_one_lt_right (lt_trans zero_lt_one h) h
    have hax : v (a*x) < v (x^2) := by
      rw [map_mul]
      exact (mul_le_of_le_one_left zero_le hA).trans_lt hx2
    have heq : v (x^2+a*x) = v (x^2) := v.map_add_eq_of_lt_left hax
    have hl : v b < v (x^2+a*x) := by rw [heq,hB]; exact h.trans hx2
    rw [v.map_add_eq_of_lt_left hl,heq,map_pow] at hy
    have hn : v x ≠ 0 := (lt_trans zero_lt_one h).ne'
    refine ⟨y/x,?_⟩
    change v x = v (y/x)^2
    rw [map_div₀,div_pow,hy,mul_div_cancel_right₀ _ (pow_ne_zero _ hn)]

end FctCube8.Tower

end Bundled_TowerSupport

/- TowerQuadratic -/
section Bundled_TowerQuadratic

namespace FctCube8.Tower
open ValuationSubring
variable {K L : Type} [Field K] [Field L]

structure Quad (f : K →+* L) where
  d : K
  r : L
  σ : L →+* L
  r_sq : r^2 = f d
  σr : σ r = -r
  σf : ∀ a : K, σ (f a) = f a
  rep : ∀ z : L, ∃ a b : K, z = f a + f b*r
  good : AwayUnit d

namespace Quad
variable {f : K →+* L} (q : Quad f)

theorem trace (z : L) : ∃ a : K, z + q.σ z = 2*f a := by
  obtain ⟨a,b,rfl⟩ := q.rep z
  refine ⟨a,?_⟩
  rw [map_add,map_mul,q.σf,q.σf,q.σr]
  ring

theorem norm (z : L) : ∃ n : K, z * q.σ z = f n := by
  obtain ⟨a,b,rfl⟩ := q.rep z
  refine ⟨a^2-b^2*q.d,?_⟩
  rw [map_add,map_mul,q.σf,q.σf,q.σr,map_sub,map_pow,map_mul,map_pow,←q.r_sq]
  ring

include q in
theorem lift_value (A : ValuationSubring L) (h2 : A.valuation 2=1)
    (h3 : A.valuation 3=1) (z : L) : ∃ a : K, A.valuation z = A.valuation (f a) := by
  let v := A.valuation
  have hv2 : v 2=1 := h2
  have hvd : v (f q.d)=1 := q.good.map f A h2 h3
  have hvr : v q.r = 1 := by
    apply (sq_eq_sq₀ zero_le zero_le).mp
    rw [←map_pow,q.r_sq,hvd,one_pow]
  obtain ⟨a,b,hz⟩ := q.rep z
  have ht : z + q.σ z = 2*f a := by
    rw [hz,map_add,map_mul,q.σf,q.σf,q.σr]
    ring
  have hd : z - q.σ z = 2*f b*q.r := by
    rw [hz,map_add,map_mul,q.σf,q.σf,q.σr]
    ring
  have ht' : v (z + q.σ z)=v (f a) := by rw [ht,map_mul,hv2,one_mul]
  have hd' : v (z - q.σ z)=v (f b) := by rw [hd,map_mul,map_mul,hvr,hv2,one_mul,mul_one]
  rcases lt_trichotomy (v z) (v (q.σ z)) with h|h|h
  · have hfa : v (q.σ z)=v (f a) := (v.map_add_eq_of_lt_right h).symm.trans ht'
    have hnz : v (q.σ z) ≠ 0 := (lt_of_le_of_lt zero_le h).ne'
    obtain ⟨n,hn⟩ := q.norm z
    refine ⟨n/a,?_⟩
    change v z = v (f (n/a))
    rw [map_div₀,map_div₀,←hn,map_mul,←hfa,mul_div_cancel_right₀ _ hnz]
  · have ha : v (f a) ≤ v z := ht' ▸ v.map_add_le le_rfl h.ge
    have hb : v (f b) ≤ v z := hd' ▸ v.map_sub_le le_rfl h.ge
    rw [hz] at ha hb ⊢
    rcases v.map_add' (f a) (f b*q.r) with h' | h'
    · exact ⟨a,le_antisymm h' ha⟩
    · rw [map_mul,hvr,mul_one] at h'
      exact ⟨b,le_antisymm h' hb⟩
  · exact ⟨a,(v.map_add_eq_of_lt_left h).symm.trans ht'⟩

include q in
theorem supported_iff (x : K) : Supported (f x) ↔ Supported x := by
  constructor
  · intro h B h2 h3
    obtain ⟨A,rfl⟩ := extend f B
    have hv2 : A.valuation 2 = 1 := by simpa only [map_ofNat] using (valuation_comap_one A f 2).mp h2
    have hv3 : A.valuation 3 = 1 := by simpa only [map_ofNat] using (valuation_comap_one A f 3).mp h3
    obtain ⟨z,hz⟩ := h A hv2 hv3
    obtain ⟨a,ha⟩ := q.lift_value A hv2 hv3 z
    exact ⟨a,by rw [←map_pow,valuation_comap_eq,map_pow,map_pow,hz,ha]⟩
  · exact fun h => h.map f

theorem norm_supported {x : L} {n : K} (h : Supported x)
    (hn : x * q.σ x = f n) : Supported n := by
  apply (q.supported_iff n).mp
  rw [←hn]
  exact h.mul (h.map q.σ)

theorem square_norm_descent [CharZero L] {x : L} {n : K} (hx : x ≠ 0)
    (hs : Supported x) (hn : x*q.σ x = f n ^ 2) :
    ∃ a : K, Supported a ∧ ∃ z : L, x = f a * z^2 := by
  obtain ⟨c,hc⟩ := q.trace x
  have he (b : K) (hb : x*q.σ x = f b ^ 2) (hne : x+f b ≠ 0) :
      ∃ a : K, Supported a ∧ ∃ z : L, x = f a * z^2 := by
    have hq : (x+f b)^2 = x*f (2*c+2*b) := by
      rw [map_add,map_mul,map_mul,map_ofNat,←hc]
      linear_combination -hb
    have hnz : f (2*c+2*b) ≠ 0 := right_ne_zero_of_mul (hq ▸ pow_ne_zero 2 hne)
    have hq' : x = f ((2*c+2*b)⁻¹)*(x+f b)^2 := by
      rw [map_inv₀,hq,mul_comm, mul_assoc,mul_inv_cancel₀ hnz,mul_one]
    refine ⟨(2*c+2*b)⁻¹,(q.supported_iff _).mp ?_,x+f b,hq'⟩
    have hh := hs.div (supported_sq (x+f b))
    rwa [show x/(x+f b)^2=f ((2*c+2*b)⁻¹) from
      (div_eq_iff (pow_ne_zero 2 hne)).mpr hq'] at hh
  by_cases h : x+f n=0
  · apply he (-n)
    · rw [map_neg,neg_sq,hn]
    · rw [map_neg]
      intro h'
      have hm : (2:L)*x=0 := by linear_combination h+h'
      exact mul_ne_zero (by norm_num : (2:L) ≠ 0) hx hm
  · exact he n hn h

end Quad
end FctCube8.Tower

end Bundled_TowerQuadratic

/- TowerBasis -/
section Bundled_TowerBasis

namespace FctCube8.Tower
variable {R : Type} [CommRing R]

def eta (b : R) := b-1
def pi3 (b : R) := 1+b
def P (b t : R) := b^2-t
def Q (b t : R) := b^2+t
def m (b t : R) := 1-b+b^2+(2+b)*t
def B (b t : R) := -1-b-(1+b+b^2)*t
def h (b t : R) := -2+b+b^2+(-1+b-b^2)*t
def D0 (b t : R) := b-b^2+2*t
def scale7 (b t : R) := 3+b-2*b^2+(2*b-1)*t
def scale9 (b t : R) := -1+b+2*b^2-(1+2*b+b^2)*t

def WP (b t w : R) := 2*(2+b+b*t + (2*b+(b+b^2)*t)*w)
def Wh (b t w : R) := 2*(-b+b^2-(2+b)*t - b*w)
def Wm (b t w : R) := 2*(-2*b+b^2-b^2*t + (-2-(2+2*b+b^2)*t)*w)
def WB (b t w : R) := 2*(2+b-b^2+(2+b+b^2)*t - b*t*w)
end FctCube8.Tower

end Bundled_TowerBasis

/- TowerMasks -/
section Bundled_TowerMasks

namespace FctCube8.Tower
variable {R : Type} [CommRing R]

def class6 (b t : R) (e i p q u v k : Bool) : R :=
  (-1:R)^e.toNat * b^i.toNat * (P b t)^p.toNat * (Q b t)^q.toNat *
  (m b t)^u.toNat * (B b t)^v.toNat * (h b t)^k.toNat

def class12 (b t w : R) (e i p q u v a c d f : Bool) : R :=
  (-1:R)^e.toNat * b^i.toNat * (P b t)^p.toNat * (Q b t)^q.toNat *
  (m b t)^u.toNat * (B b t)^v.toNat * (WP b t w)^a.toNat * (Wh b t w)^c.toNat *
  (Wm b t w)^d.toNat * (WB b t w)^f.toNat

def gamma7Num (b t w : R) : R :=
  b+(2+b+b^2)*t - (2+b+(2+2*b+b^2)*t)*w

def gamma9Num (b t w : R) : R :=
  3*b-b^2-(2+b)*t + (2-b-2*b^2+2*b*t)*w

def gamma7 {K : Type} [Field K] (b t w : K) := gamma7Num b t w / 2
def gamma9 {K : Type} [Field K] (b t w : K) := gamma9Num b t w / 2
end FctCube8.Tower

end Bundled_TowerMasks

/- C31Forms -/
section Bundled_C31Forms

namespace FctCube8.C31.Test

structure Form where
  a : ℤ
  b : ℤ
  c : ℤ
  d : ℤ
  e : ℤ
  f : ℤ
  g : ℤ
  h : ℤ
  i : ℤ
  j : ℤ
  k : ℤ
  l : ℤ

variable {R S' : Type} [CommRing R] [CommRing S']

def Form.eval (b t w z : R) (p : Form) : R :=
  z*((p.a+p.b*b+p.c*b^2+(p.d+p.e*b+p.f*b^2)*t)+
    (p.g+p.h*b+p.i*b^2+(p.j+p.k*b+p.l*b^2)*t)*w)

theorem Form.map_eval (f : R →+* S') (b t w z : R) (p : Form) :
    f (Form.eval b t w z p) = Form.eval (f b) (f t) (f w) (f z) p := by
  simp [Form.eval]

def evaluate (a : Coordinates Form) (b t w z : R) : Coordinates R :=
  let f := Form.eval b t w z
  ⟨f a.γ,f a.κ,⟨f a.pencil.A,f a.pencil.C,f a.pencil.D,f a.pencil.E,f a.pencil.h⟩,
    (f a.P.1,f a.P.2),(f a.Q.1,f a.Q.2),(f a.S.1,f a.S.2),
    (f a.T.1,f a.T.2),(f a.R₀.1,f a.R₀.2)⟩

theorem map_evaluate (f : R →+* S') (a : Coordinates Form) (b t w z : R) :
    (evaluate a b t w z).map f = evaluate a (f b) (f t) (f w) (f z) := by
  simp only [Coordinates.map,Pencil.map,evaluate,Form.map_eval]

def form7 : Coordinates Form :=
  ⟨⟨0,12,0,24,12,12,-24,-12,0,-24,-24,-12⟩,
   ⟨12,0,0,0,0,0,0,0,0,0,0,0⟩,
   ⟨⟨96,0,-24,-48,-48,0,-48,-120,-72,0,72,0⟩,
     ⟨48,96,-24,48,24,48,120,-24,0,24,72,-24⟩,
     ⟨0,-96,48,96,0,48,96,0,48,0,0,0⟩,
     ⟨96,48,96,-48,-24,24,120,72,24,-72,-24,-24⟩,
     ⟨-12,0,0,-6,6,0,6,-6,-3,-30,-24,-21⟩⟩,
   (⟨0,48,-48,-72,24,36,-96,60,12,-24,-60,36⟩,
    ⟨192,120,-216,-216,144,12,-288,324,-84,-144,-132,180⟩),
   (⟨-24,0,0,0,0,0,0,0,-12,-24,0,-12⟩,
    ⟨0,24,0,0,0,0,24,0,0,24,24,0⟩),
   (⟨24,0,0,24,24,24,-24,-24,0,0,-24,-24⟩,
    ⟨0,24,-48,-48,-24,-24,48,-24,24,48,48,0⟩),
   (⟨-22,10,8,2,-2,-4,-4,-2,2,2,-2,2⟩,
    ⟨-8,2,1,10,8,1,0,-10,2,16,4,3⟩),
   (⟨-22,10,8,2,-2,-4,-4,-2,2,2,-2,2⟩,
    ⟨-8,2,1,10,8,1,0,-10,2,16,4,3⟩)⟩

def family7 (b t w z : R) := evaluate form7 b t w z

def form9 : Coordinates Form :=
  ⟨⟨0,36,-12,-24,-12,0,24,-12,-24,0,24,0⟩,
   ⟨108,0,0,0,0,0,0,0,0,0,0,0⟩,
   ⟨⟨0,0,-144,0,0,-72,0,72,0,-96,24,48⟩,
     ⟨0,72,-72,144,0,0,24,-24,24,24,48,24⟩,
     ⟨-96,0,-48,-96,0,-48,0,0,0,0,0,48⟩,
     ⟨0,24,-48,48,0,24,-24,-24,24,24,0,0⟩,
     ⟨-12,0,0,6,6,6,6,0,-3,-6,6,-3⟩⟩,
   (⟨8,-8,8,-8,-16,-8,-8,-16,-8,-16,-8,-16⟩,
    ⟨-32,-40,-8,-64,-8,-16,0,8,-16,-16,-16,0⟩),
   (⟨-56,-16,16,8,-32,-16,16,-64,-8,-40,-32,-64⟩,
    ⟨224,-40,72,224,216,40,288,160,-32,160,328,192⟩),
   (⟨-24,24,0,48,24,0,0,0,-12,-24,-24,-12⟩,
    ⟨0,24,24,48,48,24,-24,-48,0,-72,-24,-24⟩),
   (⟨-12,0,0,6,6,6,6,0,-3,-6,6,-3⟩,
    ⟨3,-6,0,-9,0,6,-6,6,0,-3,-9,-3⟩),
   (⟨6,-6,12,6,-18,-18,-12,12,12,-18,-36,-12⟩,
    ⟨-30,0,9,0,0,9,0,24,-6,-60,-36,-21⟩)⟩

def family9 (b t w z : R) := evaluate form9 b t w z

theorem gamma7_eq {K : Type} [Field K] [CharZero K] (b t w : K) :
    (family7 b t w (1/24)).γ = Tower.gamma7 b t w := by
  norm_num [family7,evaluate,Form.eval,form7,Tower.gamma7,Tower.gamma7Num]
  ring

theorem gamma9_eq {K : Type} [Field K] [CharZero K] (b t w : K) :
    (family9 b t w (1/24)).γ = Tower.gamma9 b t w := by
  norm_num [family9,evaluate,Form.eval,form9,Tower.gamma9,Tower.gamma9Num]
  ring

end FctCube8.C31.Test

end Bundled_C31Forms

/- C31Cal7 -/
section Bundled_C31Cal7

namespace FctCube8.C31.Test

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 8192 in
def k7 : Z := ⟨481,0⟩

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 8192 in
def J70 : Site :=
  ⟨⟨268,0⟩,⟨301,0⟩,⟨304,0⟩,⟨193,0⟩,
   (⟨312,0⟩,⟨584,0⟩),
   (⟨265,0⟩,⟨94,0⟩),
   (⟨814,0⟩,⟨297,0⟩),
   (⟨839,0⟩,⟨625,0⟩),
   (⟨839,0⟩,⟨625,0⟩),
   ⟨277,0⟩,⟨170,0⟩,⟨812,0⟩,⟨479,0⟩,
   ⟨19,0⟩,⟨1,0⟩,⟨23,0⟩,⟨18,0⟩,⟨18,0⟩,⟨25,0⟩⟩

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 8192 in
def L70 : Steps :=
  ⟨[⟨687,0⟩,⟨156,0⟩,⟨902,0⟩,⟨784,0⟩,⟨392,0⟩,⟨70,0⟩,⟨106,0⟩,⟨292,0⟩,⟨597,0⟩,⟨82,0⟩,⟨908,0⟩,⟨251,0⟩,⟨1,0⟩,⟨377,0⟩],
   [⟨512,0⟩,⟨748,0⟩,⟨327,0⟩,⟨611,0⟩,⟨865,0⟩,⟨193,0⟩,⟨412,0⟩,⟨253,0⟩,⟨411,0⟩,⟨143,0⟩,⟨432,0⟩,⟨850,0⟩,⟨771,0⟩,⟨249,0⟩,⟨73,0⟩,⟨352,0⟩,⟨63,0⟩,⟨585,0⟩,⟨509,0⟩,⟨60,0⟩,⟨887,0⟩,⟨690,0⟩,⟨749,0⟩,⟨257,0⟩,⟨565,0⟩,⟨524,0⟩,⟨704,0⟩,⟨265,0⟩,⟨469,0⟩,⟨605,0⟩],
   [⟨227,0⟩,⟨475,0⟩],
   [⟨615,0⟩,⟨30,0⟩,⟨834,0⟩,⟨642,0⟩,⟨600,0⟩,⟨395,0⟩,⟨607,0⟩,⟨328,0⟩,⟨85,0⟩,⟨104,0⟩,⟨456,0⟩,⟨369,0⟩,⟨743,0⟩,⟨119,0⟩]⟩

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 8192 in
theorem check70 : J70.checked k7 L70 = true := by decide +kernel

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 8192 in
def J71 : Site :=
  ⟨⟨283,0⟩,⟨0,528⟩,⟨643,89⟩,⟨151,96⟩,
   (⟨142,826⟩,⟨8,428⟩),
   (⟨574,631⟩,⟨928,173⟩),
   (⟨374,108⟩,⟨701,617⟩),
   (⟨795,804⟩,⟨635,734⟩),
   (⟨795,804⟩,⟨635,734⟩),
   ⟨94,515⟩,⟨154,802⟩,⟨410,171⟩,⟨770,217⟩,
   ⟨17,3⟩,⟨28,3⟩,⟨20,4⟩,⟨29,26⟩,⟨7,5⟩,⟨16,17⟩⟩

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 8192 in
def L71 : Steps :=
  ⟨[⟨323,651⟩,⟨389,511⟩,⟨284,509⟩,⟨225,297⟩,⟨400,62⟩,⟨784,462⟩,⟨113,247⟩,⟨470,606⟩,⟨525,849⟩,⟨61,685⟩,⟨669,441⟩,⟨430,283⟩,⟨430,141⟩,⟨871,741⟩,⟨486,693⟩,⟨951,321⟩,⟨282,493⟩,⟨616,730⟩,⟨523,562⟩,⟨18,720⟩,⟨557,499⟩,⟨153,229⟩,⟨191,885⟩,⟨237,402⟩,⟨350,896⟩,⟨121,558⟩,⟨814,638⟩,⟨408,261⟩,⟨420,852⟩,⟨664,930⟩],
   [⟨660,534⟩,⟨567,344⟩,⟨507,44⟩,⟨854,456⟩,⟨448,338⟩,⟨409,28⟩,⟨358,339⟩,⟨729,276⟩,⟨790,446⟩,⟨530,620⟩,⟨785,911⟩,⟨532,521⟩,⟨63,905⟩,⟨722,923⟩,⟨111,482⟩,⟨266,141⟩,⟨288,396⟩,⟨652,254⟩,⟨408,56⟩,⟨630,291⟩,⟨902,899⟩,⟨790,229⟩,⟨543,803⟩,⟨792,742⟩,⟨409,121⟩,⟨603,28⟩,⟨792,394⟩,⟨879,354⟩,⟨877,623⟩,⟨691,937⟩],
   [⟨493,640⟩,⟨50,469⟩,⟨172,744⟩,⟨801,906⟩,⟨723,885⟩,⟨16,522⟩,⟨15,298⟩,⟨485,595⟩,⟨489,521⟩,⟨477,735⟩,⟨482,770⟩,⟨849,232⟩,⟨717,595⟩,⟨564,834⟩,⟨793,445⟩,⟨948,290⟩,⟨223,524⟩,⟨4,564⟩,⟨539,635⟩,⟨761,894⟩,⟨694,673⟩,⟨396,831⟩,⟨516,502⟩,⟨294,298⟩,⟨388,119⟩,⟨41,296⟩,⟨925,7⟩,⟨48,0⟩,⟨267,655⟩,⟨927,888⟩],
   [⟨503,594⟩,⟨0,939⟩,⟨393,568⟩,⟨913,205⟩,⟨505,608⟩,⟨56,818⟩,⟨48,476⟩,⟨823,11⟩,⟨335,725⟩,⟨350,577⟩,⟨510,639⟩,⟨610,754⟩,⟨93,567⟩,⟨472,625⟩]⟩

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 8192 in
theorem check71 : J71.checked k7 L71 = true := by decide +kernel

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 8192 in
def J72 : Site :=
  ⟨⟨410,0⟩,⟨0,473⟩,⟨400,18⟩,⟨361,528⟩,
   (⟨653,945⟩,⟨370,34⟩),
   (⟨697,729⟩,⟨608,942⟩),
   (⟨106,447⟩,⟨117,6⟩),
   (⟨647,907⟩,⟨909,664⟩),
   (⟨647,907⟩,⟨909,664⟩),
   ⟨248,427⟩,⟨785,352⟩,⟨353,389⟩,⟨789,172⟩,
   ⟨22,8⟩,⟨22,6⟩,⟨22,20⟩,⟨18,28⟩,⟨21,4⟩,⟨2,13⟩⟩

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 8192 in
def L72 : Steps :=
  ⟨[⟨1,412⟩,⟨93,479⟩,⟨474,412⟩,⟨313,632⟩,⟨335,844⟩,⟨626,500⟩,⟨153,607⟩,⟨910,249⟩,⟨811,914⟩,⟨3,886⟩,⟨74,692⟩,⟨249,534⟩,⟨783,122⟩,⟨881,514⟩,⟨306,205⟩,⟨275,391⟩,⟨292,731⟩,⟨504,339⟩,⟨652,100⟩,⟨663,630⟩,⟨592,18⟩,⟨408,914⟩,⟨228,776⟩,⟨928,948⟩,⟨502,903⟩,⟨552,937⟩,⟨778,849⟩,⟨71,9⟩,⟨310,727⟩,⟨621,350⟩],
   [⟨420,84⟩,⟨705,169⟩,⟨363,376⟩,⟨222,184⟩,⟨182,587⟩,⟨608,907⟩,⟨288,745⟩,⟨200,688⟩,⟨365,1⟩,⟨534,745⟩,⟨247,145⟩,⟨833,20⟩,⟨574,29⟩,⟨611,313⟩,⟨6,408⟩,⟨223,873⟩,⟨301,809⟩,⟨450,339⟩,⟨275,547⟩,⟨650,517⟩,⟨348,590⟩,⟨334,807⟩,⟨107,626⟩,⟨9,683⟩,⟨608,256⟩,⟨306,91⟩,⟨811,339⟩,⟨115,66⟩,⟨829,479⟩,⟨48,890⟩],
   [⟨886,753⟩,⟨812,3⟩,⟨278,309⟩,⟨460,561⟩,⟨382,695⟩,⟨706,509⟩,⟨288,629⟩,⟨130,396⟩,⟨301,198⟩,⟨953,330⟩,⟨810,208⟩,⟨695,660⟩,⟨913,491⟩,⟨440,958⟩,⟨303,879⟩,⟨861,724⟩,⟨905,803⟩,⟨820,584⟩,⟨912,877⟩,⟨4,239⟩,⟨147,330⟩,⟨797,74⟩,⟨471,737⟩,⟨412,133⟩,⟨179,230⟩,⟨630,695⟩,⟨57,158⟩,⟨61,30⟩,⟨905,716⟩,⟨235,939⟩],
   [⟨497,249⟩,⟨103,289⟩,⟨419,715⟩,⟨365,736⟩,⟨669,679⟩,⟨347,882⟩,⟨220,121⟩,⟨561,772⟩,⟨161,541⟩,⟨18,617⟩,⟨861,798⟩,⟨16,684⟩,⟨599,785⟩,⟨466,404⟩]⟩

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 8192 in
theorem check72 : J72.checked k7 L72 = true := by decide +kernel

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 8192 in
def J73 : Site :=
  ⟨⟨410,0⟩,⟨0,488⟩,⟨561,18⟩,⟨49,653⟩,
   (⟨326,77⟩,⟨291,199⟩),
   (⟨262,729⟩,⟨212,942⟩),
   (⟨857,682⟩,⟨42,717⟩),
   (⟨764,343⟩,⟨674,391⟩),
   (⟨764,343⟩,⟨674,391⟩),
   ⟨871,590⟩,⟨727,438⟩,⟨872,121⟩,⟨259,555⟩,
   ⟨0,11⟩,⟨26,12⟩,⟨4,20⟩,⟨25,15⟩,⟨10,20⟩,⟨29,1⟩⟩

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 8192 in
def L73 : Steps :=
  ⟨[⟨879,394⟩,⟨748,670⟩,⟨67,623⟩,⟨603,948⟩,⟨63,87⟩,⟨356,257⟩,⟨501,510⟩,⟨41,846⟩,⟨155,221⟩,⟨762,426⟩,⟨577,426⟩,⟨62,543⟩,⟨835,650⟩,⟨519,473⟩,⟨927,703⟩,⟨183,52⟩,⟨457,907⟩,⟨742,557⟩,⟨589,574⟩,⟨794,829⟩,⟨731,271⟩,⟨124,376⟩,⟨940,288⟩,⟨191,727⟩,⟨418,381⟩,⟨776,304⟩,⟨14,235⟩,⟨129,530⟩,⟨903,732⟩,⟨42,22⟩],
   [⟨841,141⟩,⟨709,388⟩,⟨197,251⟩,⟨188,809⟩,⟨914,868⟩,⟨819,795⟩,⟨893,211⟩,⟨851,792⟩,⟨335,142⟩,⟨886,307⟩,⟨676,753⟩,⟨654,418⟩,⟨261,543⟩,⟨441,463⟩,⟨761,128⟩,⟨48,35⟩,⟨348,401⟩,⟨633,264⟩,⟨344,635⟩,⟨87,846⟩,⟨328,741⟩,⟨428,111⟩,⟨355,172⟩,⟨738,180⟩,⟨199,640⟩,⟨759,186⟩,⟨467,654⟩,⟨321,282⟩,⟨368,388⟩,⟨717,544⟩],
   [⟨846,612⟩,⟨675,206⟩,⟨248,682⟩,⟨751,724⟩,⟨163,792⟩,⟨626,873⟩,⟨805,769⟩,⟨30,738⟩,⟨533,408⟩,⟨907,668⟩,⟨379,786⟩,⟨682,930⟩,⟨179,609⟩,⟨164,85⟩],
   [⟨714,666⟩,⟨150,779⟩,⟨829,835⟩,⟨555,871⟩,⟨168,17⟩,⟨89,452⟩,⟨255,620⟩,⟨658,93⟩,⟨926,731⟩,⟨664,110⟩,⟨307,530⟩,⟨519,277⟩,⟨429,934⟩,⟨621,573⟩]⟩

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 8192 in
theorem check73 : J73.checked k7 L73 = true := by decide +kernel

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 8192 in
def J74 : Site :=
  ⟨⟨283,0⟩,⟨0,433⟩,⟨318,89⟩,⟨132,384⟩,
   (⟨647,807⟩,⟨814,351⟩),
   (⟨385,631⟩,⟨599,173⟩),
   (⟨589,779⟩,⟨483,41⟩),
   (⟨297,350⟩,⟨720,693⟩),
   (⟨297,350⟩,⟨720,693⟩),
   ⟨223,659⟩,⟨501,199⟩,⟨552,316⟩,⟨95,166⟩,
   ⟨15,0⟩,⟨24,27⟩,⟨4,2⟩,⟨25,21⟩,⟨24,30⟩,⟨15,6⟩⟩

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 8192 in
def L74 : Steps :=
  ⟨[⟨256,241⟩,⟨220,400⟩,⟨391,13⟩,⟨234,877⟩,⟨201,164⟩,⟨72,288⟩,⟨222,531⟩,⟨397,684⟩,⟨512,425⟩,⟨674,538⟩,⟨386,202⟩,⟨425,340⟩,⟨583,702⟩,⟨124,217⟩,⟨13,165⟩,⟨540,413⟩,⟨93,620⟩,⟨738,547⟩,⟨425,805⟩,⟨603,512⟩,⟨829,755⟩,⟨605,673⟩,⟨397,219⟩,⟨594,128⟩,⟨785,40⟩,⟨821,226⟩,⟨730,846⟩,⟨391,323⟩,⟨561,958⟩,⟨876,396⟩],
   [⟨70,98⟩,⟨583,438⟩,⟨548,862⟩,⟨639,681⟩,⟨28,618⟩,⟨917,289⟩,⟨660,725⟩,⟨238,274⟩,⟨372,531⟩,⟨827,35⟩,⟨392,84⟩,⟨182,652⟩,⟨333,371⟩,⟨251,834⟩,⟨181,246⟩,⟨367,246⟩,⟨34,927⟩,⟨240,619⟩,⟨182,931⟩,⟨702,766⟩,⟨207,500⟩,⟨899,4⟩,⟨610,212⟩,⟨133,942⟩,⟨142,444⟩,⟨896,897⟩,⟨360,309⟩,⟨83,862⟩,⟨149,562⟩,⟨256,563⟩],
   [⟨255,362⟩,⟨755,563⟩,⟨13,377⟩,⟨833,412⟩,⟨67,583⟩,⟨588,455⟩,⟨454,669⟩,⟨231,665⟩,⟨920,227⟩,⟨64,585⟩,⟨262,467⟩,⟨234,598⟩,⟨178,404⟩,⟨897,625⟩,⟨762,358⟩,⟨731,17⟩,⟨835,5⟩,⟨705,404⟩,⟨358,350⟩,⟨479,343⟩,⟨126,337⟩,⟨21,320⟩,⟨324,727⟩,⟨237,297⟩,⟨340,331⟩,⟨408,924⟩,⟨120,195⟩,⟨943,873⟩,⟨693,253⟩,⟨410,517⟩],
   [⟨300,96⟩,⟨143,531⟩,⟨946,126⟩,⟨163,19⟩,⟨604,310⟩,⟨314,158⟩,⟨16,88⟩,⟨760,181⟩,⟨593,809⟩,⟨480,868⟩,⟨504,329⟩,⟨78,467⟩,⟨143,934⟩,⟨331,220⟩]⟩

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 8192 in
theorem check74 : J74.checked k7 L74 = true := by decide +kernel

end FctCube8.C31.Test

end Bundled_C31Cal7
