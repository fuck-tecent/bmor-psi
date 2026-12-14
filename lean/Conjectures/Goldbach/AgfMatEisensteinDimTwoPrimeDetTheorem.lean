import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination


namespace EisenSteps
open QuadraticAlgebra
abbrev E := QuadraticAlgebra ℤ (-1) 1

theorem normE (a : E) : a.norm = a.re^2 + a.re*a.im + a.im^2 := by
  rw [norm_def];ring

theorem normP (a : E) (ha : a ≠ 0) : 0 < a.norm := by
  rw [normE]
  by_cases hr : a.re = 0
  · have hi : a.im ≠ 0 := fun h => ha (QuadraticAlgebra.ext hr h)
    nlinarith [sq_pos_of_ne_zero hi]
  nlinarith [sq_pos_of_ne_zero hr,sq_nonneg a.im,sq_nonneg (a.re+a.im)]

theorem starEq (a : E) : a*star a = (a.norm:E) := by
  simpa using (algebraMap_norm_eq_mul_star a).symm

theorem approx (m x : ℤ) (hm : 0 < m) : ∃ q : ℤ, 4*(x-m*q)^2 ≤ m^2 := by
  let q := (2*x+m)/(2*m)
  have he : 2*m*q+(2*x+m) % (2*m) = 2*x+m := Int.mul_ediv_add_emod _ _
  have hu := Int.emod_lt_of_pos (2*x+m) (by omega : 0 < 2*m)
  have hl := Int.emod_nonneg (2*x+m) (by omega : 2*m ≠ 0)
  have h1 : 0 ≤ m-2*(x-m*q) := by linarith
  have h2 : 0 ≤ m+2*(x-m*q) := by linarith
  exact ⟨q,by nlinarith [mul_nonneg h1 h2]⟩

theorem division (a b : E) (ha : a ≠ 0) :
    ∃ q : E, (b-a*q).norm.natAbs < a.norm.natAbs := by
  have h := normP a ha
  obtain ⟨x,hx⟩ := approx a.norm (b*star a).re h
  obtain ⟨y,hy⟩ := approx a.norm (b*star a).im h
  let q : E := ⟨x,y⟩
  let r := b-a*q
  let z := r * star a
  have he : z = b*star a - (a.norm:E)*q := by unfold z r;rw [← starEq];ring
  have e1 : 4*z.re^2 ≤ a.norm^2 := by rw [he];simpa [q] using hx
  have e2 : 4*z.im^2 ≤ a.norm^2 := by rw [he];simpa [q] using hy
  have hlt : z.norm < a.norm^2 := by
    rw [normE]
    nlinarith [sq_nonneg (z.re-z.im),sq_pos_of_pos h]
  have hh : r.norm < a.norm := by
    unfold z at hlt
    rw [map_mul,norm_star,sq] at hlt
    exact lt_of_mul_lt_mul_right hlt h.le
  refine ⟨q,?_⟩
  have hr : 0 ≤ r.norm := by rw [normE];nlinarith [sq_nonneg r.re,sq_nonneg r.im,sq_nonneg (r.re+r.im)]
  change r.norm.natAbs < _
  omega

theorem noRoot (p : ℕ) (hp : p.Prime) (hm : p % 3 = 2)
    (x y : ZMod p) (h : x^2+x*y+y^2=0) : x=0 ∧ y=0 := by
  haveI : Fact p.Prime := ⟨hp⟩
  have h3 : (3:ZMod p) ≠ 0 := by
    have hn : ¬p ∣ 3 := by rw [Nat.dvd_prime Nat.prime_three];omega
    simpa using mt (ZMod.natCast_eq_zero_iff 3 p).mp hn
  by_cases hy : y=0
  · simp [hy] at h;exact ⟨h,hy⟩
  by_cases hx : x=0
  · simp [hx] at h;exact ⟨hx,h⟩
  have eq : x^3=y^3 := by
    have e := congrArg (fun z => (x-y)*z) h
    linear_combination e
  have he : p-1 = 3*(p/3)+1 := by omega
  have e1 := ZMod.pow_card_sub_one_eq_one hx
  have e2 := ZMod.pow_card_sub_one_eq_one hy
  rw [he,pow_succ,pow_mul,eq] at e1
  rw [he,pow_succ,pow_mul] at e2
  have e : x=y := mul_left_cancel₀ (pow_ne_zero _ (pow_ne_zero _ hy)) (e1.trans e2.symm)
  rw [e] at h
  have he' : 3*y^2 = 0 := by linear_combination h
  exact False.elim (mul_ne_zero h3 (pow_ne_zero _ hy) he')

theorem divides (p : ℕ) (hp : p.Prime) (hm : p % 3 = 2) (z : E)
    (he : (z.norm : ZMod p) = 0) : (p:E) ∣ z := by
  rw [normE] at he
  push_cast at he
  obtain ⟨x,y⟩ := noRoot p hp hm _ _ he
  obtain ⟨u,hu⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp x
  obtain ⟨v,hv⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp y
  exact ⟨⟨u,v⟩,QuadraticAlgebra.ext (by simpa using hu) (by simpa using hv)⟩

theorem inert (p : ℕ) (hp : p.Prime) (hm : p % 3 = 2) : Prime (p:E) := by
  haveI : Fact p.Prime := ⟨hp⟩
  have h (a : E) (hd : (p:E) ∣ a) : (a.norm:ZMod p) = 0 := by
    obtain ⟨c,rfl⟩ := hd
    rw [map_mul,norm_natCast]
    push_cast;simp
  refine ⟨fun e => hp.ne_zero (by simpa using congrArg QuadraticAlgebra.re e),?_,?_⟩
  · intro hu
    have := h 1 hu.dvd
    simp at this
  · intro a b hd
    have hh := h _ hd
    rw [map_mul,Int.cast_mul] at hh
    exact (mul_eq_zero.mp hh).imp (divides p hp hm _) (divides p hp hm _)

end EisenSteps

namespace EisenTwo

abbrev F := EisenSteps.E
variable (R : F → F → Prop)

def good (a b c d : F) := ∃ x y z w : F,
  R (x*w-y*z) ((a-x)*(d-w)-(b-y)*(c-z))

theorem turn {a b c d : F} (q : F)
    (h : good R (b-a*q) (-a) (d-c*q) (-c)) : good R a b c d := by
  obtain ⟨x,y,z,w,h⟩ := h
  refine ⟨-y,x-y*q,-w,z-w*q,?_⟩
  convert h using 1 <;> ring

theorem swap {a b c d : F} (h : good R a c b d) : good R a b c d := by
  obtain ⟨x,y,z,w,h⟩ := h
  refine ⟨x,z,y,w,?_⟩
  convert h using 1 <;> ring

theorem shear {a d : F} (p q : F)
    (h : good R a 0 0 (d-(a*p)*q)) : good R a (a*q) (a*p) d := by
  obtain ⟨x,y,z,w,h⟩ := h
  refine ⟨x,y+x*q,z+x*p,w+y*p+(z+x*p)*q,?_⟩
  convert h using 1 <;> ring

theorem pivot (hr : ∀ a : F, a ≠ 0 → ∃ p t : F, R (a*t+p) p)
    (a b c d : F) (ha : a ≠ 0) : good R a b c d := by
  generalize he : a.norm.natAbs = m
  induction m using Nat.strong_induction_on generalizing a b c d with
  | ind m ih =>
    obtain ⟨q,hq⟩ := EisenSteps.division a b ha
    obtain ⟨p,hp⟩ := EisenSteps.division a c ha
    rw [he] at hq hp
    by_cases hb : b-a*q = 0
    · by_cases hc : c-a*p = 0
      · rw [sub_eq_zero.mp hb,sub_eq_zero.mp hc]
        obtain ⟨u,v,h⟩ := hr a ha
        apply shear R p q
        refine ⟨a,1,-u,v,?_⟩
        convert h using 1 <;> ring
      · apply swap R
        apply turn R p
        exact ih _ hp _ _ _ _ hc rfl
    · apply turn R q
      exact ih _ hq _ _ _ _ hb rfl

theorem reduce (hr : ∀ a : F, a ≠ 0 → ∃ p t : F, R (a*t+p) p)
    (a b c d : F) (hn : a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0 ∨ d ≠ 0) : good R a b c d := by
  rcases hn with h|h|h|h
  · exact pivot R hr _ _ _ _ h
  · apply turn R 0
    exact pivot R hr _ _ _ _ (by simpa using h)
  · apply swap R
    apply turn R 0
    exact pivot R hr _ _ _ _ (by simpa using h)
  · apply turn R 0
    apply swap R
    apply turn R 0
    exact pivot R hr _ _ _ _ (by simpa using h)

theorem build (A : Matrix (Fin 2) (Fin 2) F)
    (h : good R (A 0 0) (A 0 1) (A 1 0) (A 1 1)) :
    ∃ X Y : Matrix (Fin 2) (Fin 2) F, R X.det Y.det ∧ X + Y = A := by
  obtain ⟨x,y,z,w,he⟩ := h
  refine ⟨!![x,y;z,w],A-!![x,y;z,w],?_,add_sub_cancel _ _⟩
  rw [Matrix.det_fin_two_of,Matrix.det_fin_two]
  simp only [Matrix.sub_apply]
  exact he

end EisenTwo

namespace EisenSteps


theorem factor (n : ℕ) (hn : n % 3 = 2) : ∃ p : ℕ, p.Prime ∧ p % 3 = 2 ∧ p ∣ n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hp : n.Prime
    · exact ⟨n,hp,hn,dvd_refl _⟩
    obtain ⟨a,b,ha,hb,h⟩ := (Nat.not_prime_iff_exists_mul_eq (by omega : 2 ≤ n)).mp hp
    rw [← h,Nat.mul_mod] at hn
    have hab : a % 3 = 2 ∨ b % 3 = 2 := by
      by_contra! he
      have hx : a % 3 = 0 ∨ a % 3 = 1 := by omega
      rcases hx with e|e <;> rw [e] at hn <;> omega
    rcases hab with hx|hx
    · obtain ⟨p,hp,hm,hd⟩ := ih a ha hx
      exact ⟨p,hp,hm,dvd_trans hd ⟨b,h.symm⟩⟩
    obtain ⟨p,hp,hm,hd⟩ := ih b hb hx
    exact ⟨p,hp,hm,dvd_trans hd ⟨a,by rw [mul_comm,h]⟩⟩

theorem many : Set.Infinite {p : ℕ | p.Prime ∧ p % 3 = 2} := by
  apply Set.infinite_of_forall_exists_gt
  intro n
  have hf := Nat.factorial_pos n
  obtain ⟨p,hp,hm,hd⟩ := factor (3*n.factorial-1) (by omega)
  refine ⟨p,⟨hp,hm⟩,?_⟩
  by_contra! h
  have h1 := Nat.dvd_sub (dvd_mul_of_dvd_right (Nat.dvd_factorial hp.pos h) 3) hd
  rw [show 3*n.factorial-(3*n.factorial-1)=1 by omega] at h1
  exact hp.ne_one (Nat.eq_one_of_dvd_one h1)

theorem choice (a : E) (ha : a ≠ 0) :
    ∃ p t : E, Prime (a*t+p) ∧ Prime p ∧ ¬Associated (a*t+p) p := by
  have hn : a.norm ≠ 0 := (normP a ha).ne'
  let N := a.norm.natAbs
  haveI : NeZero N := ⟨Int.natAbs_ne_zero.mpr hn⟩
  obtain ⟨p,⟨hp,hp3⟩,q,⟨hq,hq3⟩,hne,h⟩ :=
    many.exists_ne_map_eq_of_mapsTo
      (f:=fun p : ℕ => (p:ZMod N)) (fun _ _ => Set.mem_univ _) Set.finite_univ
  haveI : Fact p.Prime := ⟨hp⟩
  haveI : Fact q.Prime := ⟨hq⟩
  have he : a.norm ∣ (q:ℤ)-p := Int.natAbs_dvd.mp
    ((ZMod.intCast_eq_intCast_iff (p:ℤ) (q:ℤ) N).mp (by push_cast;exact h)).dvd
  obtain ⟨t,ht⟩ := he
  have e : a*(star a * (t:E)) + p = q := by
    have hs := congrArg (fun v : ℤ => (v:E)) ht
    push_cast at hs
    rw [← starEq] at hs
    rw [← mul_assoc,← hs,sub_add_cancel]
  refine ⟨p,star a * (t:E),?_⟩
  rw [e]
  refine ⟨inert q hq hq3,
    inert p hp hp3,?_⟩
  intro hA
  obtain ⟨u,hu⟩ := hA.dvd
  have hd : q ∣ p := by
    apply Int.natCast_dvd_natCast.mp
    refine ⟨u.re,?_⟩
    simpa using congrArg QuadraticAlgebra.re hu
  exact hne (hp.eq_one_or_self_of_dvd _ hd |>.resolve_left hq.ne_one).symm

end EisenSteps

theorem Conjectures.Goldbach.AgfMatEisensteinDimTwoPrimeDetTheorem : (by
  classical
  exact ∀ A : Matrix (Fin 2) (Fin 2) (QuadraticAlgebra ℤ (-1) 1),
    (A ≠ 0 ↔
      ∃ X Y : Matrix (Fin 2) (Fin 2) (QuadraticAlgebra ℤ (-1) 1),
        Prime X.det ∧ Prime Y.det ∧ ¬ Associated X.det Y.det ∧ X + Y = A)) := by
  intro A
  constructor
  · intro h
    let R := fun p q : EisenSteps.E => Prime p ∧ Prime q ∧ ¬Associated p q
    have hn : A 0 0 ≠ 0 ∨ A 0 1 ≠ 0 ∨ A 1 0 ≠ 0 ∨ A 1 1 ≠ 0 := by
      by_contra! he
      apply h
      apply Matrix.ext;intro i j
      fin_cases i <;> fin_cases j <;> simp [he.1,he.2.1,he.2.2.1,he.2.2.2]
    obtain ⟨X,Y,⟨hx,hy,hd⟩,he⟩ := EisenTwo.build R A
      (EisenTwo.reduce R EisenSteps.choice _ _ _ _ hn)
    exact ⟨X,Y,hx,hy,hd,he⟩
  · rintro ⟨X,Y,_,_,hn,rfl⟩ h
    have he : X = -Y := eq_neg_of_add_eq_zero_left h
    apply hn
    rw [he,Matrix.det_neg]
    simp
