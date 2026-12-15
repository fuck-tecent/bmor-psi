import Conjectures.Erdos.Oai14Nagell.Dual
import Mathlib.Algebra.Ring.Basic
import Mathlib.Data.Int.Order.Units
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.RingTheory.PrincipalIdealDomain

namespace NagellFive

private def FifthOrbit {R : Type*} [CommRing R] (v z : R) : Prop :=
  ∃ k : ℕ, k < 5 ∧ ∃ u : R, z = v^k*u^5

private theorem orbit_one {R : Type*} [CommRing R] (v : R) : FifthOrbit v 1 :=
  ⟨0,by omega,1,by simp⟩

private theorem orbit_neg {R : Type*} [CommRing R] {v z : R}
    (h : FifthOrbit v z) : FifthOrbit v (-z) := by
  obtain ⟨k,hk,u,hu⟩ := h
  exact ⟨k,hk,-u,by rw [hu]; ring⟩

private theorem orbit_forward {R : Type*} [CommRing R] {v z : R}
    (h : FifthOrbit v z) : FifthOrbit v (v*z) := by
  obtain ⟨k,hk,u,hu⟩ := h
  by_cases h4 : k=4
  · subst k
    refine ⟨0,by omega,v*u,?_⟩
    rw [hu]
    ring
  · refine ⟨k+1,by omega,u,?_⟩
    rw [hu,pow_succ]
    ring

private theorem orbit_backward {R : Type*} [CommRing R] {v t z : R}
    (hv : v*t=1) (h : FifthOrbit v z) : FifthOrbit v (t*z) := by
  obtain ⟨k,hk,u,hu⟩ := h
  by_cases h0 : k=0
  · subst k
    refine ⟨4,by omega,t*u,?_⟩
    rw [hu]
    calc
      t*(v^0*u^5) = t*u^5 := by ring
      _ = (v*t)^4*t*u^5 := by rw [hv]; ring
      _ = v^4*(t*u)^5 := by ring
  · obtain ⟨j,hj⟩ : ∃ j : ℕ, k=j+1 := ⟨k-1,by omega⟩
    subst k
    refine ⟨j,by omega,u,?_⟩
    rw [hu,pow_succ]
    calc
      t*(v^j*v*u^5) = v^j*(v*t)*u^5 := by ring
      _ = v^j*u^5 := by rw [hv]; ring

private theorem positive_same_bound {a b : ℤ} (ha : 0< a) (hb : 0< b)
    (h : -1 ≤ a^2-a*b-b^2) : b≤ a := by
  by_contra! hab
  have hsq : a^2 ≤ b^2 := by
    nlinarith [mul_nonneg (show 0≤ b-a by omega) (show 0≤ b+a by omega)]
  have hprod : 2≤ a*b := by
    nlinarith [mul_nonneg (show 0≤ a-1 by omega) (show 0≤ b-2 by omega)]
  omega

private theorem positive_opposite_bound {a b : ℤ} (ha : 0< a) (hb : 0< b)
    (h : a^2+a*b-b^2 ≤ 1) : a≤ b := by
  by_contra! hba
  have hsq : b^2 ≤ a^2 := by
    nlinarith [mul_nonneg (show 0≤ a-b by omega) (show 0≤ a+b by omega)]
  have hprod : 2≤ a*b := by
    nlinarith [mul_nonneg (show 0≤ a-2 by omega) (show 0≤ b-1 by omega)]
  omega

private theorem height_descent (a b : ℤ) (ha : a≠0) (hb : b≠0)
    (h : a^2-a*b-b^2=1 ∨ a^2-a*b-b^2= -1) :
    (|b|+|a-b| < |a|+|b|) ∨ (|a+b|+|a| < |a|+|b|) := by
  have hlo : -1 ≤ a^2-a*b-b^2 := by omega
  have hhi : a^2-a*b-b^2 ≤ 1 := by omega
  rcases lt_or_gt_of_ne ha with ha | ha
  · rcases lt_or_gt_of_ne hb with hb | hb
    · have hab : a≤ b := by
        have hh := positive_same_bound (a := -a) (b := -b) (by omega) (by omega)
          (by nlinarith : -1 ≤ (-a)^2-(-a)*(-b)-(-b)^2)
        omega
      left
      rw [abs_of_neg ha,abs_of_neg hb,abs_of_nonpos (show a-b≤0 by omega)]
      omega
    · have hab : -a≤ b := positive_opposite_bound (a := -a) (b := b)
        (by omega) hb (by nlinarith)
      right
      rw [abs_of_neg ha,abs_of_pos hb,abs_of_nonneg (show 0≤ a+b by omega)]
      omega
  · rcases lt_or_gt_of_ne hb with hb | hb
    · have hab : a≤ -b := positive_opposite_bound (a := a) (b := -b)
        ha (by omega) (by nlinarith)
      right
      rw [abs_of_pos ha,abs_of_neg hb,abs_of_nonpos (show a+b≤0 by omega)]
      omega
    · have hab : b≤ a := positive_same_bound ha hb hlo
      left
      rw [abs_of_pos ha,abs_of_pos hb,abs_of_nonneg (show 0≤ a-b by omega)]
      omega

private theorem real_unit_aux {R : Type*} [CommRing R] (t : R)
    (ht : t^2+t=1) (m : ℕ) (a b : ℤ) (hm : |a|+|b|=(m:ℤ))
    (h : a^2-a*b-b^2=1 ∨ a^2-a*b-b^2= -1) :
    FifthOrbit (1+t) ((a:R)+(b:R)*t) := by
  have hv : (1+t)*t=1 := by linear_combination ht
  induction m using Nat.strong_induction_on generalizing a b with
  | ind m ih =>
    by_cases ha : a=0
    · subst a
      have hb : b=1 ∨ b= -1 := by
        rcases h with h|h
        · nlinarith [sq_nonneg b]
        · have : b^2=1 := by nlinarith
          have fac : (b-1)*(b+1)=0 := by nlinarith
          rcases mul_eq_zero.mp fac with hh|hh
          · left;omega
          · right;omega
      rcases hb with rfl|rfl
      · simpa using orbit_backward hv (orbit_one (1+t))
      · simpa using orbit_neg (orbit_backward hv (orbit_one (1+t)))
    by_cases hb : b=0
    · subst b
      have ha1 : a=1 ∨ a= -1 := by
        have haa : a^2=1 := by rcases h with h|h <;> nlinarith [sq_nonneg a]
        have fac : (a-1)*(a+1)=0 := by nlinarith
        rcases mul_eq_zero.mp fac with hh|hh
        · left;omega
        · right;omega
      rcases ha1 with rfl|rfl
      · simpa using orbit_one (1+t)
      · simpa using orbit_neg (orbit_one (1+t))
    rcases height_descent a b ha hb h with hd|hd
    · have hn : b^2-b*(a-b)-(a-b)^2=1 ∨ b^2-b*(a-b)-(a-b)^2= -1 := by
        rcases h with h|h
        · right;linear_combination -h
        · left;linear_combination -h
      have hz : 0 ≤ |b|+|a-b| := by positivity
      have hw := ih (|b|+|a-b|).toNat (by omega) b (a-b) (by omega) hn
      have he : (a:R)+(b:R)*t = (1+t)*((b:R)+((a-b:ℤ):R)*t) := by
        push_cast
        linear_combination -((a:R)-(b:R))*ht
      rw [he]
      exact orbit_forward hw
    · have hn : (a+b)^2-(a+b)*a-a^2=1 ∨ (a+b)^2-(a+b)*a-a^2= -1 := by
        rcases h with h|h
        · right;linear_combination -h
        · left;linear_combination -h
      have hz : 0 ≤ |a+b|+|a| := by positivity
      have hw := ih (|a+b|+|a|).toNat (by omega) (a+b) a (by omega) hn
      have he : (a:R)+(b:R)*t = t*(((a+b:ℤ):R)+(a:R)*t) := by
        push_cast
        linear_combination -(a:R)*ht
      rw [he]
      exact orbit_backward hv hw

theorem real_unit_fifth {R : Type*} [CommRing R] (t : R)
    (ht : t^2+t=1) (a b : ℤ)
    (h : a^2-a*b-b^2=1 ∨ a^2-a*b-b^2= -1) :
    ∃ k : ℕ, k<5 ∧ ∃ u : R, (a:R)+(b:R)*t=(1+t)^k*u^5 := by
  have hpos : 0≤|a|+|b| := by positivity
  exact real_unit_aux t ht (|a|+|b|).toNat a b (by omega) h

end NagellFive

namespace NagellFive

private def PhaseShape (a b c d : ℤ) : Prop :=
  (a = 1 ∧ b = 0 ∧ c = 0 ∧ d = 0) ∨
  (a = (-1) ∧ b = 0 ∧ c = 0 ∧ d = 0) ∨
  (a = 0 ∧ b = 1 ∧ c = 0 ∧ d = 0) ∨
  (a = 0 ∧ b = (-1) ∧ c = 0 ∧ d = 0) ∨
  (a = 0 ∧ b = 0 ∧ c = 1 ∧ d = 0) ∨
  (a = 0 ∧ b = 0 ∧ c = (-1) ∧ d = 0) ∨
  (a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 1) ∨
  (a = 0 ∧ b = 0 ∧ c = 0 ∧ d = (-1)) ∨
  (a = 1 ∧ b = 1 ∧ c = 1 ∧ d = 1) ∨
  (a = (-1) ∧ b = (-1) ∧ c = (-1) ∧ d = (-1))

private instance (a b c d : ℤ) : Decidable (PhaseShape a b c d) := by
  unfold PhaseShape
  infer_instance

set_option maxRecDepth 6000 in
private theorem phase_table : ∀ i j k l : Fin 5,
    let a := (i.val:ℤ)-2
    let b := (j.val:ℤ)-2
    let c := (k.val:ℤ)-2
    let d := (l.val:ℤ)-2
    a^2+b^2+c^2+d^2+(a-b)^2+(a-c)^2+(a-d)^2+
      (b-c)^2+(b-d)^2+(c-d)^2=4 → PhaseShape a b c d := by
  decide +kernel

theorem phase_of_trace {R : Type*} [CommRing R] (z : R)
    (hz : 1+z+z^2+z^3+z^4=0) (a b c d : ℤ)
    (h : a^2+b^2+c^2+d^2+(a-b)^2+(a-c)^2+(a-d)^2+
      (b-c)^2+(b-d)^2+(c-d)^2=4) :
    ∃ j : ℕ, j<5 ∧ ((a:R)+(b:R)*z+(c:R)*z^2+(d:R)*z^3=z^j ∨
      (a:R)+(b:R)*z+(c:R)*z^2+(d:R)*z^3= -z^j) := by
  have hlim : a^2+b^2+c^2+d^2≤4 := by
    nlinarith only [h,sq_nonneg (a-b),sq_nonneg (a-c),sq_nonneg (a-d),
      sq_nonneg (b-c),sq_nonneg (b-d),sq_nonneg (c-d)]
  have a4 : a^2≤4 := by nlinarith only [hlim,sq_nonneg b,sq_nonneg c,sq_nonneg d]
  have b4 : b^2≤4 := by nlinarith only [hlim,sq_nonneg a,sq_nonneg c,sq_nonneg d]
  have c4 : c^2≤4 := by nlinarith only [hlim,sq_nonneg a,sq_nonneg b,sq_nonneg d]
  have d4 : d^2≤4 := by nlinarith only [hlim,sq_nonneg a,sq_nonneg b,sq_nonneg c]
  have ba : -2≤ a ∧ a≤2 := by constructor <;> nlinarith only [a4]
  have bb : -2≤ b ∧ b≤2 := by constructor <;> nlinarith only [b4]
  have bc : -2≤ c ∧ c≤2 := by constructor <;> nlinarith only [c4]
  have bd : -2≤ d ∧ d≤2 := by constructor <;> nlinarith only [d4]
  let i : Fin 5 := ⟨(a+2).toNat,by omega⟩
  let j : Fin 5 := ⟨(b+2).toNat,by omega⟩
  let k : Fin 5 := ⟨(c+2).toNat,by omega⟩
  let l : Fin 5 := ⟨(d+2).toNat,by omega⟩
  have ea : (i.val:ℤ)-2=a := by dsimp [i];omega
  have eb : (j.val:ℤ)-2=b := by dsimp [j];omega
  have ec : (k.val:ℤ)-2=c := by dsimp [k];omega
  have ed : (l.val:ℤ)-2=d := by dsimp [l];omega
  have hh := phase_table i j k l
  dsimp only at hh
  rw [ea,eb,ec,ed] at hh
  have hs := hh h
  unfold PhaseShape at hs
  rcases hs with hs|hs|hs|hs|hs|hs|hs|hs|hs|hs
  all_goals rcases hs with ⟨rfl,rfl,rfl,rfl⟩
  · refine ⟨0,by decide,Or.inl ?_⟩
    norm_num
  · refine ⟨0,by decide,Or.inr ?_⟩
    norm_num
  · refine ⟨1,by decide,Or.inl ?_⟩
    norm_num
  · refine ⟨1,by decide,Or.inr ?_⟩
    norm_num
  · refine ⟨2,by decide,Or.inl ?_⟩
    norm_num
  · refine ⟨2,by decide,Or.inr ?_⟩
    norm_num
  · refine ⟨3,by decide,Or.inl ?_⟩
    norm_num
  · refine ⟨3,by decide,Or.inr ?_⟩
    norm_num
  · refine ⟨4,by decide,Or.inr ?_⟩
    norm_num
    linear_combination hz
  · refine ⟨4,by decide,Or.inl ?_⟩
    norm_num
    linear_combination -hz

end NagellFive



noncomputable section

namespace NagellFive

structure Fifth (R : Type) [CommRing R] where
  z : R
  phi : 1+z+z^2+z^3+z^4 = 0
  repr : ∀ u : R, ∃ a b c d : ℤ, u=(a:R)+(b:R)*z+(c:R)*z^2+(d:R)*z^3
  lift : ∀ {S : Type} [CommRing S] (y : S), 1+y+y^2+y^3+y^4=0 → ∃ f : R →+* S, f z=y

namespace Fifth

variable {R S : Type} [CommRing R] [CommRing S] (F : Fifth R)

theorem fifth : F.z^5 = 1 := by linear_combination (F.z-1)*F.phi

theorem phi_sq : 1+F.z^2+(F.z^2)^2+(F.z^2)^3+(F.z^2)^4=0 := by
  linear_combination (1-F.z+F.z^2-F.z^3+F.z^4)*F.phi

def s : R →+* R := Classical.choose (F.lift _ F.phi_sq)

@[simp] theorem s_z : F.s F.z=F.z^2 := Classical.choose_spec (F.lift _ F.phi_sq)

def c : R →+* R := F.s.comp F.s

@[simp] theorem ss (a : R) : F.s (F.s a) = F.c a := rfl

@[simp] theorem c_z : F.c F.z=F.z^4 := by
  rw [← F.ss,F.s_z,map_pow,F.s_z,←pow_mul]

theorem sc (a : R) : F.s (F.c a)=F.c (F.s a) := rfl

theorem sc_z : F.s (F.c F.z)=F.z^3 := by
  rw [F.c_z,map_pow,F.s_z,←pow_mul,show 2*4=5+3 by decide,pow_add,F.fifth,one_mul]

theorem map_eq {f g : R →+* S} (eq : f F.z=g F.z) (a : R) : f a=g a := by
  obtain ⟨i,j,k,l,rfl⟩ := F.repr a
  simp only [map_add,map_mul,map_intCast,map_pow,eq]

@[simp] theorem cc (a : R) : F.c (F.c a)=a := by
  refine F.map_eq (f := F.c.comp F.c) (g := RingHom.id R) ?_ a
  change F.c (F.c F.z) = F.z
  rw [F.c_z,map_pow,F.c_z,←pow_mul,show 4*4=5*3+1 by decide,pow_succ,pow_mul,F.fifth,
    one_pow,one_mul]

theorem c_sq : (F.z^4)^2 = F.z^3 := by
  rw [←pow_mul,show 4*2=5+3 by decide,pow_add,F.fifth,one_mul]

theorem c_cube : (F.z^4)^3 = F.z^2 := by
  rw [←pow_mul,show 4*3=5*2+2 by decide,pow_add,pow_mul,F.fifth,one_pow,one_mul]

theorem s_cube : (F.z^2)^3 = F.z := by
  rw [←pow_mul,show 2*3=5+1 by decide,pow_succ,F.fifth,one_mul]

def t : R := F.z + F.z^4

theorem golden : F.t^2 + F.t = 1 := by
  unfold t
  linear_combination (F.z^4-F.z^3+2*F.z-1)*F.phi

@[simp] theorem s_t : F.s F.t = -1-F.t := by
  have h : F.s (F.z^4) = F.z^3 := by rw [← F.c_z,F.sc_z]
  rw [t, map_add, F.s_z,h]
  linear_combination F.phi

@[simp] theorem c_t : F.c F.t = F.t := by
  rw [← F.ss,F.s_t,map_sub,map_neg,map_one,F.s_t]
  ring

def toFive : R →+* ZMod 5 := Classical.choose (F.lift (1:ZMod 5) (by decide))

@[simp] theorem toFive_z : F.toFive F.z = 1 :=
  Classical.choose_spec (F.lift (1:ZMod 5) (by decide))

@[simp] theorem toFive_s (a : R) : F.toFive (F.s a)=F.toFive a :=
  F.map_eq (f := F.toFive.comp F.s) (g := F.toFive) (by simp) a

@[simp] theorem toFive_c (a : R) : F.toFive (F.c a)=F.toFive a := by
  rw [←F.ss,F.toFive_s,F.toFive_s]

variable [IsDomain R] [CharZero R]

omit [IsDomain R] in
theorem not_one : F.z ≠ 1 := by
  intro eq
  have h := F.phi
  rw [eq] at h
  norm_num at h

omit [IsDomain R] in
theorem z_ne_bar : F.z ≠ F.z^4 := by
  intro e
  have h : F.z^2=1 := calc
    F.z^2 = F.z*F.z := sq _
    _ = F.z^4*F.z := congrArg (·*F.z) e
    _ = 1 := by rw [← pow_succ, F.fifth]
  have eq := F.fifth
  rw [show 5=2*2+1 by decide,pow_succ,pow_mul,h,one_pow,one_mul] at eq
  exact F.not_one eq

omit [IsDomain R] in
theorem t_ne : F.t ≠ F.s F.t := by
  intro e
  rw [F.s_t] at e
  have h : (5:R)=0 := by linear_combination (2*F.t+1)*e - 4*F.golden
  norm_num at h

theorem real_pair {u : R} (hu : F.c u=u) :
    ∃ a b : ℤ, u=(a:R)+(b:R)*F.t := by
  obtain ⟨a,b,c,d,rfl⟩ := F.repr u
  simp only [map_add,map_mul,map_pow,map_intCast,F.c_z,F.c_sq,F.c_cube] at hu
  have h : (F.z-F.z^4)*((b:R)+((c:R)-(d:R))*F.t)=0 := by
    unfold t
    linear_combination -hu + (F.z^4*(-(c:R)+(d:R))+F.z^3*((c:R)-(d:R)))*F.phi
  have h' := (mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr F.z_ne_bar)
  have g := congrArg F.s h'
  simp only [map_add,map_mul,map_sub,map_intCast,map_zero] at g
  have m : ((c:R)-(d:R))*(F.t-F.s F.t)=0 := by linear_combination h'-g
  have eq := sub_eq_zero.mp ((mul_eq_zero.mp m).resolve_right (sub_ne_zero.mpr F.t_ne))
  rw [eq,sub_self,zero_mul,add_zero] at h'
  refine ⟨a-d,-d,?_⟩
  rw [h',eq,t,Int.cast_sub,Int.cast_neg]
  linear_combination (d:R)*F.phi

omit [IsDomain R] [CharZero R] in
theorem real_norm {a b : ℤ} :
    ((a:R)+(b:R)*F.t)*F.s ((a:R)+(b:R)*F.t)=((a^2-a*b-b^2:ℤ):R) := by
  rw [map_add,map_mul,map_intCast,map_intCast,F.s_t]
  push_cast
  linear_combination -(b:R)^2*F.golden

theorem fixed_integer {u : R} (h : F.s u=u) : ∃ a : ℤ, u=(a:R) := by
  obtain ⟨a,b,rfl⟩ := F.real_pair (show F.c u=u by rw [←F.ss,h,h])
  rw [map_add,map_mul,map_intCast,map_intCast] at h
  have m : (b:R)*(F.t-F.s F.t)=0 := by linear_combination -h
  have e := (mul_eq_zero.mp m).resolve_right (sub_ne_zero.mpr F.t_ne)
  exact ⟨a,by rw [e,zero_mul,add_zero]⟩

end Fifth
end NagellFive
end



noncomputable section
namespace NagellFive.Fifth

variable {R : Type} [CommRing R] [IsDomain R] [CharZero R] (F : Fifth R)

omit [IsDomain R] [CharZero R] in
lemma trace_phase_aux {z a b c d : R} (hz : 1+z+z^2+z^3+z^4=0)
    (u : (a+b*z+c*z^2+d*z^3)*(a+b*z^4+c*z^3+d*z^2)=1)
    (v : (a+b*z^2+c*z^4+d*z)*(a+b*z^3+c*z+d*z^4)=1) :
    a^2+b^2+c^2+d^2+(a-b)^2+(a-c)^2+(a-d)^2+
      (b-c)^2+(b-d)^2+(c-d)^2 = 4 := by
  linear_combination 2*u+2*v +
    (-2*a*b - 2*a*c - 2*a*d + 4*b^2 - 2*b*c - 2*b*d + 4*c^2 - 2*c*d*z^4 -
    2*c*d*z^2 - 2*c*d + 4*d^2 + z^3*(-2*b*c - 2*b*d + 2*c*d) +
    z*(-4*b^2 + 2*b*c + 2*b*d - 4*c^2 + 2*c*d - 4*d^2))*hz

lemma phase {u : R} (un : u*F.c u=1) (res : F.toFive u = 1) :
    ∃ j : ℕ, j < 5 ∧ u = F.z^j := by
  obtain ⟨a,b,c,d,rfl⟩ := F.repr u
  have e : (F.z^2)^2=F.z^4 := by rw [←pow_mul]
  have h : (F.z^2)^4=F.z^3 := by
    rw [←pow_mul, show 2*4=5+3 by decide,pow_add,F.fifth,one_mul]
  simp only [map_add,map_mul,map_intCast,map_pow,F.c_z,F.c_sq,F.c_cube] at un
  have vs := congrArg F.s un
  simp only [map_mul,map_add,map_pow,map_one,map_intCast,F.s_z,F.s_cube,e,h] at vs
  have trace := trace_phase_aux F.phi un vs
  obtain ⟨j,lj,hj⟩ := phase_of_trace F.z F.phi a b c d (by exact_mod_cast trace)
  refine ⟨j,lj,hj.resolve_right ?_⟩
  intro bad
  rw [bad,map_neg,map_pow,F.toFive_z,one_pow] at res
  exact (by decide : (-1:ZMod 5)≠1) res

omit [IsDomain R] [CharZero R] in
lemma power_period (a : ℕ) : F.z^a=F.z^(a % 5) := by
  conv_lhs => rw [←Nat.mod_add_div a 5,pow_add,pow_mul,F.fifth,one_pow,mul_one]

lemma rot_unit {v : R} (h : IsUnit v) :
    ∃ j : ℕ, j<5 ∧ ∃ η : R, IsUnit η ∧ F.c η=η ∧ v = F.z^j * η := by
  obtain ⟨w,hw⟩ := isUnit_iff_dvd_one.mp h
  have hw' := congrArg F.c hw
  rw [map_one,map_mul] at hw'
  let d := v*F.c w
  have dd : d*F.c d=1 := by
    dsimp [d]
    rw [map_mul,F.cc]
    calc
      _ = (v*w)*(F.c v*F.c w) := by ring
      _ = _ := by rw [←hw,←hw',one_mul]
  have d1 : F.toFive d=1 := by
    dsimp [d]
    rw [map_mul,F.toFive_c,←map_mul,←hw,map_one]
  obtain ⟨j,_,dj⟩ := F.phase dd d1
  have veq : v=F.z^j*F.c v := by
    rw [←dj]
    dsimp [d]
    calc
      _ = v*1 := (mul_one _).symm
      _ = v*(F.c v*F.c w) := by rw [←hw']
      _ = _ := by ring
  have zz : IsUnit F.z := isUnit_iff_dvd_one.mpr ⟨F.z^4, by rw [←pow_succ',F.fifth]⟩
  refine ⟨3*j % 5,Nat.mod_lt _ (by decide),F.z^(2*j)*v,(zz.pow _).mul h,?_,?_⟩
  · rw [map_mul,map_pow,F.c_z]
    calc
      _ = F.z^(2*j)*F.z^j*F.c v := by
        rw [←pow_mul,←pow_add,show 4*(2*j)=5*j+(2*j+j) by omega,pow_add,pow_mul,F.fifth,
          one_pow,one_mul]
      _ = _ := by rw [mul_assoc,←veq]
  · rw [←F.power_period (3*j),←mul_assoc,←pow_add,show 3*j+2*j=5*j by omega,pow_mul,
      F.fifth,one_pow,one_mul]

lemma real_sign {v : R} (uv : IsUnit v) (rv : F.c v=v) :
    v*F.s v=1 ∨ v*F.s v= -1 := by
  have fs : F.s (v*F.s v) = v*F.s v := by rw [map_mul,F.ss,rv,mul_comm]
  obtain ⟨a,ha⟩ := F.fixed_integer fs
  have ua := uv.mul (uv.map F.s)
  obtain ⟨w,hw⟩ := isUnit_iff_dvd_one.mp ua
  have fw : F.s w=w := by
    apply mul_left_cancel₀ ua.ne_zero
    rw [←fs,←map_mul,fs,←hw,map_one]
  obtain ⟨b,hb⟩ := F.fixed_integer fw
  rw [ha,hb] at hw
  have e : 1=a*b := by exact_mod_cast hw
  have x := Int.isUnit_iff_natAbs_eq.mp (isUnit_iff_dvd_one.mpr (show a ∣ 1 from ⟨b,e⟩))
  rw [ha]
  rcases (show a=1 ∨ a= -1 by omega) with rfl|rfl <;> simp

lemma fifth_unit {v : R} (uv : IsUnit v) :
    ∃ j k : ℕ, j < 5 ∧ k < 5 ∧ ∃ w : R, v=F.z^j*(1+F.t)^k*w^5 := by
  obtain ⟨j,lj,η,hη,rη,hv⟩ := F.rot_unit uv
  have h := F.real_sign hη rη
  obtain ⟨a,b,e⟩ := F.real_pair rη
  rw [e,F.real_norm] at h
  obtain ⟨k,hk,u,hu⟩ := real_unit_fifth F.t F.golden a b (by exact_mod_cast h)
  exact ⟨j,k,lj,hk,u,by rw [hv,e,hu,mul_assoc]⟩

end NagellFive.Fifth
end



noncomputable section
namespace NagellFive.Fifth

variable {R : Type} [CommRing R] [IsDomain R] [CharZero R] (F : Fifth R)

omit [IsDomain R] [CharZero R] in
lemma fifth_product (x : R) :
    (x-F.z)*(((x-F.z^2)*(x-F.z^3))*(x-F.z^4))=1+x+x^2+x^3+x^4 := by
  let z := F.z
  linear_combination (-x^3 + x^2*z^3 - x^2 - x + z^6 + z^5*(-x-1) +
    z*(x^2+x+1)-1)*F.phi

omit [IsDomain R] [CharZero R] in
lemma ramified :
    F.z*(F.z-1)*(F.z-F.z^2)*(F.z-F.z^3)*(F.z-F.z^4)=5 := by
  let z := F.z
  linear_combination (-z^7+3*z^6-2*z^5-z^4+5*z-5)*F.phi

theorem extract [IsPrincipalIdealRing R] {x y q : ℕ} (hy : ¬ 5 ∣ y)
    (eqn : 1+x+x^2+x^3+x^4=y^q) :
    ∃ u a : R, IsUnit u ∧ (x:R)-F.z=u*a^q := by
  have h := F.fifth_product (x:R)
  have he : 1+(x:R)+x^2+x^3+x^4=(y:R)^q := by exact_mod_cast eqn
  rw [he] at h
  have p5 : IsCoprime ((y:R)^q) 5 := by
    have h' : Nat.Coprime y 5 := (Nat.prime_five.coprime_iff_not_dvd.mpr hy).symm
    have cp : IsCoprime ((y:R)^q) ((5:ℕ):R) := (h'.cast (R:=R)).pow_left
    simpa using cp
  have cp : IsCoprime ((x:R)-F.z) 5 := p5.of_isCoprime_of_dvd_left ⟨_,h.symm⟩
  have one (z : R) (dv : F.z-z ∣ 5) : IsCoprime ((x:R)-F.z) ((x:R)-z) := by
    obtain ⟨a,b,e⟩ := cp.of_isCoprime_of_dvd_right dv
    exact ⟨a-b,b,by linear_combination e⟩
  have a := one (F.z^2) ⟨F.z*(F.z-1)*(F.z-F.z^3)*(F.z-F.z^4),by
    linear_combination -F.ramified⟩
  have b := one (F.z^3) ⟨F.z*(F.z-1)*(F.z-F.z^2)*(F.z-F.z^4),by
    linear_combination -F.ramified⟩
  have c := one (F.z^4) ⟨F.z*(F.z-1)*(F.z-F.z^2)*(F.z-F.z^3),by
    linear_combination -F.ramified⟩
  obtain ⟨r,u,e⟩ := exists_associated_pow_of_mul_eq_pow' ((a.mul_right b).mul_right c) h
  exact ⟨u,r,u.isUnit,by rw [mul_comm,e]⟩


lemma power_residue {q d : ℕ} (hq : ¬ 5 ∣ q) :
    ∃ l : ℕ, F.z^(l*q) = F.z^d := by
  have small : ∀ u v : Fin 5, u.val ≠ 0 → ∃ w : Fin 5, (w.val*u.val) % 5=v.val := by decide +kernel
  obtain ⟨w,hw⟩ := small ⟨q % 5,Nat.mod_lt _ (by decide)⟩ ⟨d % 5,Nat.mod_lt _ (by decide)⟩
    (fun he => hq (Nat.dvd_of_mod_eq_zero he))
  refine ⟨w.val,?_⟩
  rw [F.power_period (w.val*q),F.power_period d]
  change (w.val*(q % 5)) % 5=d % 5 at hw
  rw [Nat.mul_mod, Nat.mod_eq_of_lt w.isLt, hw]

lemma extract_real [IsPrincipalIdealRing R] {x y q : ℕ} (hy : ¬5∣y) (hq : ¬5∣q)
    (eqn : 1+x+x^2+x^3+x^4=y^q) :
    ∃ η a : R, IsUnit η ∧ F.c η=η ∧ (x:R)-F.z=η*a^q := by
  obtain ⟨u,a,hu,eq⟩ := F.extract hy eqn
  obtain ⟨j,_,η,hη,rη,he⟩ := F.rot_unit hu
  obtain ⟨l,hl⟩ := F.power_residue (d:=j) hq
  exact ⟨η,F.z^l*a,hη,rη,by rw [eq,he,mul_pow,←pow_mul,hl];ring⟩

lemma extract_fifth [IsPrincipalIdealRing R] {x y : ℕ} (hy : ¬5∣y)
    (eqn : 1+x+x^2+x^3+x^4=y^5) :
    ∃ j k : ℕ, j < 5 ∧ k < 5 ∧ ∃ a : R, (x:R)-F.z=F.z^j*(1+F.t)^k*a^5 := by
  obtain ⟨u,a,hu,eq⟩ := F.extract hy eqn
  obtain ⟨j,k,hj,hk,v,hv⟩ := F.fifth_unit hu
  exact ⟨j,k,hj,hk,v*a,by rw [eq,hv,mul_pow,mul_assoc]⟩

end NagellFive.Fifth
end
