import Conjectures.Erdos.Oai14Nagell.Actual
import Conjectures.Erdos.Oai14Nagell.Auxiliary
import Conjectures.Erdos.Oai14Nagell.Frame
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Algebra.CharP.Basic
import Mathlib.Data.Nat.ModEq
import Mathlib.Algebra.CharP.Frobenius
import Mathlib.RingTheory.Ideal.Quotient.Operations

noncomputable section
namespace NagellFive


namespace Fifth

variable {R : Type} [CommRing R] [IsDomain R] [CharZero R] (F : Fifth R)

def curve (u : R) := (u-F.c u)*F.s (u-F.c u)

lemma curve_mul {u : R} (h : F.c u=u) (a : R) :
    F.curve (u*a)=(u*F.s u)*F.curve a := by
  unfold curve
  rw [map_mul,h,←mul_sub,map_mul]
  ring

lemma curve_pow {q : ℕ} (a : R) :
    F.curve (a^q) =
      let w := ∑ j ∈ Finset.range q, a^j*(F.c a)^(q-1-j)
      (w*F.s w)*F.curve a := by
  unfold curve
  rw [map_pow,←geom_sum₂_mul,map_mul]
  ring

lemma curve_shift (x : ℕ) : F.curve ((x:R)-F.z)=F.curve F.z := by
  unfold curve
  rw [map_sub,map_natCast,show (x:R)-F.z-((x:R)-F.c F.z)= -(F.z-F.c F.z) by ring,map_neg]
  ring

lemma curve_z : F.curve F.z=(F.z-F.z^4)*(F.z^2-F.z^3) := by
  rw [curve,map_sub,F.s_z,F.sc_z,F.c_z]

lemma curve_dvd_five : F.curve F.z ∣ (5:R) := by
  rw [F.curve_z]
  refine ⟨(F.z-F.z^4)*(F.z^2-F.z^3),?_⟩
  let z := F.z
  linear_combination (-z^10 + 3*z^9 - 3*z^8 + 3*z^7 - 6*z^6 + 5*z^5 - 5*z + 5)*F.phi

lemma z_conj_dvd (a : R) : F.z-F.c F.z ∣ a-F.c a := by
  obtain ⟨b,c,d,e,rfl⟩ := F.repr a
  refine ⟨(c:R)+(d:R)*(F.z+F.c F.z)+(e:R)*(F.z^2+F.z*F.c F.z+(F.c F.z)^2),?_⟩
  simp only [map_add,map_mul,map_intCast,map_pow]
  ring

lemma quot_unit {a η : R} {x q : ℕ} (rη : F.c η=η)
    (eq : (x:R)-F.z=η*a^q) :
    IsUnit (∑ j ∈ Finset.range q, a^j*(F.c a)^(q-1-j)) := by
  obtain ⟨b,hb⟩ := F.z_conj_dvd a
  have m := congrArg F.c eq
  rw [map_sub,map_natCast,map_mul,rη,map_pow] at m
  have sep : F.z-F.c F.z ≠ 0 := by rw [F.c_z]; exact sub_ne_zero.mpr F.z_ne_bar
  let w := ∑ j ∈ Finset.range q, a^j*(F.c a)^(q-1-j)
  have hw : w*(a-F.c a)=a^q-(F.c a)^q := geom_sum₂_mul _ _ _
  rw [hb] at hw
  refine isUnit_iff_dvd_one.mpr ⟨-η*b,?_⟩
  apply mul_left_cancel₀ sep
  linear_combination m - eq + η * hw

private lemma chi_mod {q : ℕ} (hne : ¬5∣q) : (chi q:ZMod 5)=(q:ZMod 5)^2 := by
  rw [CharP.natCast_eq_natCast_mod (ZMod 5) 5 q]
  unfold chi
  have h : q % 5≠0 := fun he => hne (Nat.dvd_of_mod_eq_zero he)
  have k := Nat.mod_lt q (by decide : 0 < 5)
  have gr : 1 ≤ q % 5 := by omega
  interval_cases q % 5 <;> decide +kernel

lemma signature {a η : R} {x q : ℕ} (rη : F.c η=η) (eq : (x:R)-F.z=η*a^q)
    (hne : ¬5∣q) (odd : Odd q) (a0 : F.toFive a ≠ 0) :
    F.curve (a^q)=(chi q:R)*F.curve a := by
  let w := ∑ j ∈ Finset.range q, a^j*(F.c a)^(q-1-j)
  have uw : IsUnit w := F.quot_unit rη eq
  have rw' : F.c w=w := by
    dsimp [w]
    rw [RingHom.map_geom_sum₂,F.cc, geom_sum₂_comm]
  have m : F.toFive w=q*(F.toFive a)^(q-1) := by
    dsimp [w]
    rw [RingHom.map_geom_sum₂,F.toFive_c,geom_sum₂_self]
  have y : (F.toFive a)^4 =1 :=
    (by decide +kernel : ∀ t:ZMod 5,t≠0→t^4=1) _ a0
  have h : F.toFive (w*F.s w)=(chi q:ZMod 5) := by
    obtain ⟨k,hk⟩ := odd
    rw [map_mul,F.toFive_s,m,←sq,mul_pow,←pow_mul,show (q-1)*2=4*k by omega,pow_mul,y,
      one_pow,mul_one,chi_mod hne]
  have e : w*F.s w=(chi q:R) := by
    have cv : chi q=1 ∨ chi q= -1 := by unfold chi; split <;> simp
    rcases F.real_sign uw rw' with z|z <;> rcases cv with cv|cv <;> rw [z,cv] at h ⊢
    · simp
    · rw [map_one] at h
      exact False.elim ((by decide +kernel : (1:ZMod 5) ≠ ((-1:ℤ):ZMod 5)) h)
    · rw [map_neg,map_one] at h
      exact False.elim ((by decide +kernel : (-1:ZMod 5) ≠ ((1:ℤ):ZMod 5)) h)
    · simp
  rw [F.curve_pow]
  exact congrArg (· * F.curve a) e

end Fifth
end NagellFive
end



noncomputable section

namespace NagellFive

abbrev Red (R : Type) [CommRing R] (n : ℕ) :=
  R ⧸ Ideal.span ({(n:R)} : Set R)

abbrev red {R : Type} [CommRing R] (n : ℕ) : R →+* Red R n :=
  Ideal.Quotient.mk _

variable {R : Type} [CommRing R]

lemma red_zero {a : R} {n : ℕ} : red n a=0 ↔ (n:R) ∣ a := by
  rw [red, Ideal.Quotient.eq_zero_iff_mem,Ideal.mem_span_singleton]

lemma red_eq {a b : R} {n : ℕ} : red n a=red n b ↔ (n:R) ∣ a-b := by
  rw [←sub_eq_zero,←map_sub,red_zero]

lemma red_map {a b : R} {n : ℕ} (h : red n a=red n b) (f : R →+* R) :
    red n (f a)=red n (f b) := by
  rw [red_eq,←map_sub,←map_natCast f n]
  exact map_dvd f (red_eq.mp h)

lemma red_n (n : ℕ) : (n:Red R n)=0 := by
  rw [←map_natCast (red n : R →+* Red R n)]
  exact red_zero.mpr (dvd_refl _)

lemma raise_mod {a b : R} {l : ℕ} (h : red l a=red l b) (m : ℕ) :
    red (l^(m+1)) (a^(l^m)) = red (l^(m+1)) (b^(l^m)) := by
  induction m with
  | zero =>
    rw [red_eq]
    simpa only [zero_add,pow_one,pow_zero] using red_eq.mp h
  | succ k ih =>
    rw [red_eq,pow_succ l (k+1),Nat.cast_mul,pow_succ l k,pow_mul,pow_mul,
      ←geom_sum₂_mul,mul_comm (_ : R) (_ - _)]
    refine mul_dvd_mul (red_eq.mp ih) (red_zero.mp ?_)
    rw [RingHom.map_geom_sum₂,map_pow,map_pow,h,geom_sum₂_self,red_n,zero_mul]

lemma red_lower {m n : ℕ} {a b : R} (h : red n a=red n b) (dv : m ∣ n) :
    red m a=red m b :=
  red_eq.mpr ((map_dvd (Nat.castRingHom R) dv).trans (red_eq.mp h))

namespace Fifth

variable [IsDomain R] [CharZero R] (F : Fifth R)

include F

lemma int_lift {m n : ℕ} (hn : 0 < n) (d : (n:R) ∣ (m:R)) : n ∣ m := by
  obtain ⟨a, h⟩ := d
  have fs : F.s a=a := by
    apply mul_left_cancel₀ (by exact_mod_cast hn.ne' : (n:R) ≠ 0)
    have v := congrArg F.s h
    rw [map_natCast,map_mul,map_natCast] at v
    exact v.symm.trans h
  obtain ⟨b,hb⟩ := F.fixed_integer fs
  rw [hb] at h
  have he : (m:ℤ)=(n:ℤ)*b := by exact_mod_cast h
  have hd : (n:ℤ) ∣ (m:ℤ) := ⟨b,he⟩
  exact_mod_cast hd

lemma red_char (n : ℕ) (hn : 0< n) : CharP (Red R n) n := by
  constructor
  intro m
  rw [←map_natCast (red n : R →+* Red R n), red_zero]
  exact ⟨F.int_lift hn, fun h => map_dvd (Nat.castRingHom R) h⟩

lemma frobenius_four {l : ℕ} (lp : l.Prime) (ne : l≠5) (a : R) :
    (red l a)^(l^4) = red l a := by
  letI : Fact l.Prime := ⟨lp⟩
  letI := F.red_char l lp.pos
  have m : l^4 % 5=1 := by
    have u : l % 5 ≠ 0 := by
      intro h
      rcases lp.eq_one_or_self_of_dvd 5 (Nat.dvd_of_mod_eq_zero h) with e|e <;> omega
    have e := Nat.mod_lt l (by decide : 0<5)
    rw [Nat.pow_mod]
    have v : 1 ≤ l % 5 := by omega
    interval_cases l % 5 <;> decide
  refine F.map_eq (f:=(iterateFrobenius (Red R l) l 4).comp (red l)) (g:=red l) ?_ a
  change (red l F.z)^(l^4)=red l F.z
  rw [←map_pow,F.power_period (l^4),m,pow_one]

lemma frobenius_unit {l : ℕ} (lp : l.Prime) (ne : l≠5) {a : R} (h : IsUnit (red l a)) :
    red l (a^(l^4-1)) = 1 := by
  rw [map_pow]
  apply h.mul_right_cancel
  rw [←pow_succ, Nat.sub_add_cancel (show 1 ≤ l^4 from pow_pos lp.pos _),
     F.frobenius_four lp ne,one_mul]

lemma frobenius_two (a : R) : red 2 (F.s a) = (red 2 a)^2 := by
  letI := F.red_char 2 (by decide)
  refine F.map_eq (f:=(red 2).comp F.s) (g:=(frobenius (Red R 2) 2).comp (red 2)) ?_ a
  change red 2 (F.s F.z)=(red 2 F.z)^2
  rw [F.s_z,map_pow]

end Fifth
end NagellFive
end



noncomputable section

namespace NagellFive

lemma chi_sq (q : ℕ) {R : Type} [CommRing R] : (chi q:R)^2=1 := by
  unfold chi
  split <;> simp

lemma prime_away {l x : ℕ} (lp : l.Prime) (ne : l≠5) (other : l % 5≠1) :
    ¬l∣1+x+x^2+x^3+x^4 := by
  intro hd
  letI : Fact l.Prime := ⟨lp⟩
  let z := (x : ZMod l)
  have phi : 1+z+z^2+z^3+z^4=0 := by
    have h := (CharP.cast_eq_zero_iff (ZMod l) l _).mpr hd
    push_cast at h
    exact h
  have h : z^5=1 := by linear_combination (z-1)*phi
  have a : z^(l % 5)=z := by
    calc
      z^(l % 5) = z^(l % 5+5*(l/5)) := by rw [pow_add,pow_mul,h,one_pow,mul_one]
      _ = z^l := congrArg (fun i : ℕ => z^i) (Nat.mod_add_div l 5)
      _ = _ := map_natCast (frobenius (ZMod l) l) x
  have nz : l % 5 ≠0 := fun h =>
    (lp.eq_one_or_self_of_dvd 5 (Nat.dvd_of_mod_eq_zero h)).elim (by omega) (by omega)
  have b : z=1 := by
    have ls := Nat.mod_lt l (by decide : 0<5)
    have step (h2:z^2=z) : z=1 := by
      have g : z^5=z := calc
        z^5 = z^2*z^2*z := by ring
        _ = z := by rw [h2,←sq,h2,←sq,h2]
      exact g.symm.trans h
    rcases (show l % 5=2 ∨ l % 5=3 ∨ l % 5=4 by omega) with g|g|g <;> rw [g] at a
    · exact step a
    · have t : z^5=z := calc
        z^5 = z^3*z^2 := by ring
        _ = z := by rw [a,←pow_succ',a]
      exact t.symm.trans h
    · apply step
      calc
        z^2 = z^5*z^2 := by rw [h,one_mul]
        _ = z^4*z^3 := by ring
        _ = z := by rw [a,←pow_succ',a]
  rw [b] at phi
  have e : (↑(5:ℕ):ZMod l)=0 := by linear_combination phi
  have d := (CharP.cast_eq_zero_iff (ZMod l) l 5).mp e
  rcases Nat.prime_five.eq_one_or_self_of_dvd l d with e|e
  · exact lp.ne_one e
  · exact ne e

namespace Fifth

variable {R : Type} [CommRing R] [IsDomain R] [CharZero R] (F : Fifth R)

def Good (n d : ℕ) (a : R) := red n (F.c (a^d))=red n (a^d) ∧
  red n ((a^d)*F.s (a^d))=1

lemma good_mono {n d : ℕ} {a : R} (h : F.Good n d a) (t : ℕ) :
    F.Good n (d*t) a := by
  constructor
  · rw [pow_mul,map_pow,map_pow,h.1,← map_pow]
  · rw [pow_mul,map_pow,←mul_pow,map_pow,h.2,one_pow]

lemma good_lift {l d : ℕ} {a : R} (h : F.Good l d a) (k : ℕ) :
    F.Good (l^(k+1)) (d*l^k) a := by
  constructor
  · rw [pow_mul,map_pow]
    exact raise_mod h.1 k
  · rw [pow_mul,map_pow,←mul_pow]
    have he : red l ((a^d)*F.s (a^d))=red l 1 := by rw [h.2,map_one]
    simpa only [one_pow,map_one] using raise_mod he k

lemma good_full {a : R} {l : ℕ} (lp : l.Prime) (ne : l≠5) (ha : IsUnit (red l a)) :
    F.Good l (l^4-1) a := by
  have h := F.frobenius_unit lp ne ha
  have hh : red l (a^(l^4-1))=red l 1 := by rw [h,map_one]
  have h1 := red_map hh F.c
  have h2 := red_map hh F.s
  simp only [map_one] at h1 h2
  exact ⟨h1.trans h.symm,by rw [map_mul,h,h2,one_mul]⟩

lemma good_two {a : R} (ha : IsUnit (red 2 a)) : F.Good 2 5 a := by
  have p : (red 2 a)^15=1 := by
    rw [←map_pow]
    exact F.frobenius_unit Nat.prime_two (by decide) ha
  constructor
  · rw [←F.ss,F.frobenius_two,F.frobenius_two,map_pow,←pow_mul,←pow_mul,
      show (5*2)*2=15+5 by decide,pow_add,p,one_mul]
  · rw [map_mul,F.frobenius_two,map_pow,←pow_mul,←pow_add]
    exact p

lemma curve_remove {u : R} {n : ℕ} (r : red n (F.c u)=red n u)
    (p : red n (u*F.s u)=1) (b : R) :
    red n (F.curve (u*b)) = red n (F.curve b) := by
  have d : red n (u*b-F.c (u*b)) = red n (u*(b-F.c b)) := by
    simp only [map_mul,map_sub,r]
    ring
  unfold curve
  rw [map_mul,d,red_map d F.s,map_mul F.s,map_mul,map_mul,map_mul]
  rw [map_mul] at p
  linear_combination red n (b-F.c b)*red n (F.s (b-F.c b))*p

lemma curve_index {x q n d e : ℕ} {η a : R} (rη : F.c η=η)
    (uη : IsUnit η) (eq : (x:R)-F.z=η*a^q) (hne : ¬5∣q) (odd : Odd q)
    (a0 : F.toFive a ≠ 0) (ok : F.Good n d a) (oddE : Odd e) (d2 : 1 < d)
    (me : Nat.ModEq d (q*e) 1) :
    red n (F.curve (((x:R)-F.z)^e))=(chi q:Red R n)*red n (F.curve F.z) := by
  have hge : 1 ≤ q*e := Nat.mul_pos (by obtain ⟨k,h⟩ := odd; omega)
    (by obtain ⟨k,h⟩ := oddE; omega)
  obtain ⟨t,ht⟩ := (Nat.modEq_iff_exists_eq_add hge).mp me.symm
  have main : red n (F.curve ((a^q)^e)) = red n (F.curve a) := by
    rw [←pow_mul,ht,pow_add,pow_one,mul_comm a]
    exact F.curve_remove (F.good_mono ok t).1 (F.good_mono ok t).2 _
  have norm : (η*F.s η)^e=η*F.s η := by
    rcases F.real_sign uη rη with g|g <;> simp [g,oddE.neg_one_pow]
  have hz : F.curve F.z=(η*F.s η)*((chi q:R)*F.curve a) := by
    rw [←F.curve_shift x,eq,F.curve_mul rη,F.signature rη eq hne odd a0]
  rw [eq,mul_pow,F.curve_mul (show F.c (η^e)=η^e by rw [map_pow,rη]),map_pow F.s,
    ←mul_pow,norm,map_mul,main,hz]
  simp only [map_mul,map_intCast]
  linear_combination -red n η*red n (F.s η)*red n (F.curve a)*chi_sq (R:=Red R n) q

end Fifth
end NagellFive
end



noncomputable section

namespace NagellFive

structure Pair where
  a : ℤ
  b : ℤ
deriving DecidableEq

def Pair.diff (p q : Pair) : Pair := ⟨p.a-q.a,p.b-q.b⟩
def Pair.timesT (p : Pair) : Pair := ⟨p.b,p.a-p.b⟩
def Pair.nrm (p : Pair) : ℤ := p.a^2-p.a*p.b-p.b^2
def Pair.cross (p q : Pair) : ℤ := 2*p.a*q.a-p.a*q.b-p.b*q.a-2*p.b*q.b

def coords (b : Bool) : ℕ → Pair × Pair
  | 0 => (⟨1,0⟩, ⟨0,0⟩)
  | k+1 =>
    let p := (coords b k).1
    let q := (coords b k).2
    if b then (q.diff p, ((⟨0,0⟩ : Pair).diff p).diff q.timesT |>.diff q)
    else (q, ((⟨0,0⟩ : Pair).diff p).diff q.timesT)

def coeff (b : Bool) (k : ℕ) : Pair := (coords b k).2

def branch (b : Bool) (r : ℕ) : ℤ :=
  match r with
  | 3 => if b then -1 else -2
  | 7 => if b then 3 else 1
  | 9 => if b then -2 else 1
  | _ => if b then -3 else -2

def sign (r : ℕ) : ℤ := if r=3 ∨ r=7 then -1 else 1

lemma tenth_coordinates (b : Bool) :
    coeff b 10=⟨0,0⟩ ∧ (coords b 10).1.nrm=1 := by
  cases b <;> decide +kernel

lemma coefficient_table {r : ℕ} (b : Bool) (hr : r=3 ∨ r=7 ∨ r=9 ∨ r=11) :
    (coeff b r).nrm = sign r ∧
    (coeff b r).cross (coeff b (if r=11 then 9 else r-1)) = branch b r := by
  rcases hr with rfl|rfl|rfl|rfl <;> cases b <;> decide +kernel

namespace Fifth
variable {R : Type} [CommRing R] (F : Fifth R)

def evalPair (p : Pair) := (p.a:R)+(p.b:R)*F.t
def center (b : Bool) := if b then -1-F.z else -F.z

lemma eval_diff (p q : Pair) : F.evalPair (p.diff q)=F.evalPair p-F.evalPair q := by
  simp only [evalPair,Pair.diff,Int.cast_sub]
  ring

lemma eval_timesT (p : Pair) : F.evalPair p.timesT=F.evalPair p * F.t := by
  simp only [evalPair,Pair.timesT,Int.cast_sub]
  linear_combination -(p.b:R)*F.golden

@[simp] lemma eval_zero : F.evalPair ⟨0,0⟩=0 := by simp [evalPair]
@[simp] lemma eval_one : F.evalPair ⟨1,0⟩=1 := by simp [evalPair]
@[simp] lemma eval_real (p : Pair) : F.c (F.evalPair p)=F.evalPair p := by simp [evalPair]
@[simp] lemma eval_norm (p : Pair) : F.evalPair p*F.s (F.evalPair p)=(p.nrm:R) :=
  F.real_norm

lemma coords_spec (b : Bool) (n : ℕ) : F.center b ^ n =
    F.evalPair (coords b n).1 + F.evalPair (coords b n).2 * F.z := by
  have h : F.z^2 = F.t * F.z - 1 := by
    rw [t]
    linear_combination -F.fifth
  induction n with
  | zero => simp [coords]
  | succ n ih =>
    rw [pow_succ, ih,coords]
    cases b <;> simp only [center, Bool.false_eq_true, ite_false, ite_true,eval_diff,
      eval_timesT,eval_zero]
    · linear_combination -(F.evalPair (coords false n).2)*h
    · linear_combination -(F.evalPair (coords true n).2)*h

lemma tenth_real (b : Bool) : F.c (F.center b ^ 10)=F.center b^10 ∧
    F.center b^10 * F.s (F.center b^10)=1 := by
  obtain ⟨a,d⟩ := tenth_coordinates b
  rw [F.coords_spec b 10,← coeff,a,eval_zero,zero_mul,add_zero,eval_norm,d]
  simp

lemma anti (b : Bool) (r : ℕ) : F.center b ^ r - F.c (F.center b ^ r) =
    F.evalPair (coeff b r)*(F.z-F.c F.z) := by
  rw [F.coords_spec b r]
  simp only [map_add,map_mul,eval_real,coeff]
  ring

lemma eval_cross (p q : Pair) :
    F.evalPair p * F.s (F.evalPair q)+F.evalPair q*F.s (F.evalPair p)=(p.cross q:R) := by
  simp only [evalPair,Pair.cross,map_add,map_mul,map_intCast,F.s_t]
  push_cast
  linear_combination -(2:R)*p.b*q.b*F.golden

lemma eval_curve {x : R} (p q : Pair) (d : R) (ds : F.s d=d)
    (hx : x-F.c x=(F.evalPair p + d*F.evalPair q)*(F.z-F.c F.z)) :
    F.curve x = ((p.nrm:R)+(p.cross q:R)*d+(q.nrm:R)*d^2)*F.curve F.z := by
  rw [curve,hx,map_mul,map_add,map_mul,ds,curve,←F.eval_norm,←F.eval_norm,
    ←F.eval_cross]
  ring

end Fifth
end NagellFive
end
