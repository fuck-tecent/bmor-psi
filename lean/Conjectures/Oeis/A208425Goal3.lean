import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import Mathlib.Data.Nat.Choose.Central
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
/-!
Zhi-Wei Sun, https://oeis.org/A208425 (2016).
We credit the proof strategy in wiseguy325's description of Formal Conjectures
PR 8670: https://github.com/google-deepmind/formal-conjectures/pull/8670 .
This independent implementation uses one cubic transformation, a weighted
Euler operator, and an inverse-moment functional on polynomials.
-/
noncomputable section
namespace CubicPeriod3
open Finset
open Polynomial hiding map_add map_mul map_pow map_sum map_neg map_sub map_one map_natCast
variable {p : ℕ} [Fact p.Prime]

def third (p : ℕ) := (3 : ZMod p)⁻¹

def U (p : ℕ) : (ZMod p)[X] := C (third p) * (1 - X^3)

def aexp (p k : ℕ) := 3*p - 2*(3*k+1)

def w (p k : ℕ) : ZMod p := (-4)^k * ((p/2).choose k : ZMod p)

def f (p k : ℕ) : ZMod p := w p k * ((↑(3*k+1 : ℕ) : ZMod p))⁻¹

def total (p : ℕ) : ZMod p := ∑ k ∈ range (p/2+1), f p k

def termA (p k : ℕ) : (ZMod p)[X] := X^(aexp p k) * (U p)^(3*k+1)

def A (p : ℕ) : (ZMod p)[X] :=
  ∑ k ∈ range (p/2+1), C (f p k) * termA p k

def B (p : ℕ) : (ZMod p)[X] :=
  ∑ k ∈ range (p/2+1), C (f p k) * X^(3*k+1)

def D (p : ℕ) : (ZMod p)[X] :=
  C (3 : ZMod p)*A p + C ((-3 : ZMod p)^(p/2))*((X^(3*p)+C 2)*B p)

def body (r s : (ZMod p)[X]) : (ZMod p)[X] :=
  ∑ k ∈ range (p/2+1), C (f p k * (↑(3*k+1 : ℕ) : ZMod p)) * r^k * s^(p/2-k)

omit [Fact p.Prime] in
lemma half_odd (hp : p.Prime) (ho : p ≠ 2) : 2*(p/2)+1=p := by
  have h := Nat.two_mul_odd_div_two (hp.eq_two_or_odd.resolve_left ho)
  have := hp.pos
  omega

lemma small_ne {k : ℕ} (hk : 0 < k) (hk' : k < p) : (k : ZMod p) ≠ 0 :=
  fun h => Nat.not_dvd_of_pos_of_lt hk hk' ((ZMod.natCast_eq_zero_iff _ _).mp h)

lemma three_ne (hp : 3 < p) : (3 : ZMod p) ≠ 0 := by
  simpa using small_ne (by decide : 0 < 3) hp

lemma third_spec (hp : 3 < p) : (3 : ZMod p) * third p = 1 :=
  mul_inv_cancel₀ (three_ne hp)

lemma cp_third (hp : 3 < p) : (3 : (ZMod p)[X]) * C (third p) = 1 := by
  simpa only [map_mul,map_one,map_ofNat] using congrArg (C : ZMod p →+* (ZMod p)[X])
    (third_spec hp)

omit [Fact p.Prime] in
lemma twice_aexp (hp : p.Prime) (ho : p ≠ 2) {k : ℕ} (hk : k ≤ p/2) :
    aexp p k = 1 + 6 * (p/2-k) := by
  have := half_odd hp ho
  unfold aexp
  omega

omit [Fact p.Prime] in
lemma exponent_lt {k : ℕ} (hp : 3 < p) (hk : k ≤ p/2) (hk' : 3*k+1 ≠ p) :
    ¬ p ∣ 3*k+1 := by
  intro h
  obtain ⟨m,hm⟩ := h
  have hm' : m < 2 := by
    by_contra! hge
    have := Nat.mul_le_mul_left p hge
    omega
  interval_cases m <;> simp_all

lemma regular_ratio {k : ℕ} (hp : 3 < p) (hk : k ≤ p/2) (hk' : 3*k+1 ≠ p) :
    f p k * (↑(3*k+1 : ℕ) : ZMod p) = w p k := by
  have hn : ((↑(3*k+1 : ℕ) : ZMod p)) ≠ 0 := fun h =>
    exponent_lt hp hk hk' ((ZMod.natCast_eq_zero_iff _ _).mp h)
  rw [f,mul_assoc,inv_mul_cancel₀ hn,mul_one]

lemma vanish_ratio {k : ℕ} (hk : 3*k+1=p) : f p k = 0 := by
  rw [f,hk,ZMod.natCast_self]
  simp

lemma raw (r s : (ZMod p)[X]) :
    (∑ k ∈ range (p/2+1), C (w p k) * r^k * s^(p/2-k)) = (s-4*r)^(p/2) := by
  rw [show s-4*r = (-4)*r+s by ring,add_pow]
  apply sum_congr rfl
  intro k _
  rw [w,map_mul,map_pow,map_neg,map_ofNat,C_eq_natCast,mul_pow]
  ring

lemma body_two (hp : 3 < p) (hc : p % 3 = 2) (r s : (ZMod p)[X]) :
    body r s = (s-4*r)^(p/2) := by
  rw [body,← raw]
  apply sum_congr rfl
  intro k hk
  rw [regular_ratio hp (Nat.le_of_lt_succ (mem_range.mp hk)) (by omega)]

lemma body_one (hp : 3 < p) {m : ℕ} (hm : 3*m+1=p) (r s : (ZMod p)[X]) :
    body r s = (s-4*r)^(p/2) - C (w p m) * r^m * s^(p/2-m) := by
  rw [body,← raw,eq_sub_iff_add_eq,add_comm,← eq_sub_iff_add_eq,← sum_sub_distrib,
    sum_eq_single m]
  · rw [vanish_ratio hm]
    simp
  · intro j hj hj'
    rw [regular_ratio hp (Nat.le_of_lt_succ (mem_range.mp hj)) (by omega),sub_self]
  · intro h
    exact (h (mem_range.mpr (by omega))).elim

def E (P : (ZMod p)[X]) : (ZMod p)[X] := X * derivative P

lemma E_sum {s : Finset ℕ} {g : ℕ → (ZMod p)[X]} :
    E (∑ k ∈ s, g k) = ∑ k ∈ s, E (g k) := by
  rw [E,derivative_sum,mul_sum]
  rfl

lemma E_mul (P Q : (ZMod p)[X]) : E (P*Q) = E P*Q + P*E Q := by
  rw [E,E,E,derivative_mul]
  ring

lemma E_add (P Q : (ZMod p)[X]) : E (P+Q) = E P + E Q := by
  rw [E,E,E,map_add,mul_add]

lemma E_sub (P Q : (ZMod p)[X]) : E (P-Q) = E P - E Q := by
  rw [E,E,E,map_sub,mul_sub]

lemma E_C (c : ZMod p) (P : (ZMod p)[X]) : E (C c*P) = C c * E P := by
  rw [E,E,derivative_C_mul,mul_left_comm]

lemma E_X (n : ℕ) : E (X^n : (ZMod p)[X]) = C (n : ZMod p)*X^n := by
  cases n with
  | zero => simp [E]
  | succ n =>
    rw [E,derivative_X_pow,Nat.add_sub_cancel,pow_succ]
    ring

lemma E_U (hp : 3 < p) : E (U p) = -X^3 := by
  rw [U,E_C,E_sub,E_X,show E (1 : (ZMod p)[X]) = 0 by simp [E],Nat.cast_ofNat,map_ofNat]
  linear_combination -X^3*cp_third hp

lemma E_term (hp : 3 < p) {k : ℕ} (hk : k ≤ p/2) :
    3*E (termA p k) =
      -(X^3+2)*X * (C (↑(3*k+1 : ℕ) : ZMod p) * ((U p)^3)^k * (X^6)^(p/2-k)) := by
  have hp' : p.Prime := Fact.out
  have ha := twice_aexp hp' (by omega) hk
  have hcast : (aexp p k : ZMod p) = -2*(↑(3*k+1 : ℕ) : ZMod p) := by
    have hh := half_odd hp' (by omega)
    rw [aexp,Nat.cast_sub (by omega),Nat.cast_mul,ZMod.natCast_self,Nat.cast_mul,Nat.cast_two]
    ring
  have he : E ((U p)^(3*k+1)) =
      C (↑(3*k+1 : ℕ) : ZMod p) * (U p)^(3*k) * (-X^3) := by
    rw [← E_U hp,E,E,derivative_pow,Nat.add_sub_cancel]
    ring
  rw [termA,E_mul,E_X,hcast,he,ha,pow_add,pow_one,pow_mul X 6,
    pow_succ (U p) (3*k),pow_mul (U p) 3,map_mul,map_neg,map_ofNat]
  have hh : 3*U p = 1-X^3 := by rw [U,← mul_assoc,cp_third hp,one_mul]
  linear_combination -2*X*(X^6)^(p/2-k)*C (↑(3*k+1 : ℕ) : ZMod p)*((U p)^3)^k*hh

lemma E_A (hp : 3 < p) :
    3*E (A p) = -(X^3+2)*X * body ((U p)^3) (X^6) := by
  rw [A,E_sum,mul_sum,body,mul_sum]
  apply sum_congr rfl
  intro k hk
  rw [E_C,map_mul]
  linear_combination C (f p k)*E_term hp (Nat.le_of_lt_succ (mem_range.mp hk))

lemma E_B : E (B p) = X * body (X^3 : (ZMod p)[X]) 1 := by
  rw [B,E_sum,body,mul_sum]
  apply sum_congr rfl
  intro k _
  rw [E_C,E_X,map_mul,pow_succ X (3*k),pow_mul,one_pow]
  ring

lemma E_D (hp : 3 < p) :
    E (D p) = X * (-(X^3+2) * body ((U p)^3) (X^6) +
      C ((-3 : ZMod p)^(p/2)) * (X^(3*p)+2) * body (X^3) 1) := by
  rw [D,E_add,E_C,map_ofNat,E_A hp,E_C,E_mul,E_add,E_X,Nat.cast_mul,
    ZMod.natCast_self,mul_zero,map_zero,zero_mul,E_B,map_ofNat]
  have he : E (2 : (ZMod p)[X]) = 0 := by simp [E]
  rw [he]
  ring

lemma cubic_map (hp : 3 < p) :
    X^6 - 4*(U p)^3 = C (-(third p)^3) * (X^3+2)^2 * (1-4*X^3) := by
  rw [U,map_neg,map_pow]
  linear_combination -X^6*((3*C (third p))^2+3*C (third p)+1)*cp_third hp

lemma third_pow (hp : 3 < p) : (-(third p)^3)^(p/2) = (-3 : ZMod p)^(p/2) := by
  have hp' : p.Prime := Fact.out
  have h := half_odd hp' (by omega)
  have hh : ((3:ZMod p)^4)^(p/2) = 1 := by
    rw [← pow_mul,show 4*(p/2)=(p-1)*2 by omega,pow_mul,
      ZMod.pow_card_sub_one_eq_one (three_ne hp),one_pow]
  have ha : -(third p)^3 * 3^4 = -3 := by
    linear_combination -3*((3*third p)^2 + 3*third p + 1)*third_spec hp
  rw [← mul_one ((-(third p)^3)^(p/2)),← hh,← mul_pow,ha]

lemma full_relation (hp : 3 < p) :
    (X^3+2) * (X^6 - 4*(U p)^3)^(p/2) =
      C ((-3 : ZMod p)^(p/2)) * (X^(3*p)+2) * (1-4*X^3)^(p/2) := by
  have hp' : p.Prime := Fact.out
  have h := half_odd hp' (by omega)
  have hf : (X^3+2 : (ZMod p)[X])^p = X^(3*p)+2 := by
    rw [← frobenius_def,map_add,map_ofNat,frobenius_def,pow_mul X]
  have he : (X^3+2 : (ZMod p)[X])^p = (X^3+2)^(2*(p/2))*(X^3+2) := by
    rw [← pow_succ,h]
  rw [cubic_map hp,mul_pow,mul_pow,← Polynomial.C_pow,third_pow hp,
    ← pow_mul,← hf,he]
  ring

lemma E_two (hp : 3 < p) (hc : p % 3 = 2) : E (D p) = 0 := by
  rw [E_D hp,body_two hp hc,body_two hp hc,neg_mul,full_relation hp,neg_add_cancel,mul_zero]

lemma E_one (hp : 3 < p) {m : ℕ} (hm : 3*m+1=p) (hr : (-3:ZMod p)^(p/2) = 1) :
    E (D p) = C (w p m) * X^p * ((X^3+2)*(1-X^3)^(p-1) - (X^(3*p)+2)) := by
  have hp' : p.Prime := Fact.out
  have hh := half_odd hp' (by omega)
  have ht : third p ≠ 0 := inv_ne_zero (three_ne hp)
  have he : ((U p)^3)^m * (X^6)^(p/2-m) = (1-X^3)^(p-1) * X^(p-1) := by
    rw [← pow_mul,← pow_mul,show 3*m=p-1 by omega,show 6*(p/2-m)=p-1 by omega,
      U,mul_pow,← Polynomial.C_pow,ZMod.pow_card_sub_one_eq_one ht,map_one,one_mul]
  have hf := full_relation hp
  rw [hr,map_one] at hf
  rw [E_D hp,body_one hp hm,body_one hp hm,hr,map_one,
    mul_assoc (C (w p m)),he,one_pow,← pow_mul,show 3*m=p-1 by omega]
  conv_rhs =>
    rw [show X^p = (X:(ZMod p)[X]) * X^(p-1) by rw [← pow_succ',Nat.sub_add_cancel (by omega)]]
  linear_combination -X*hf

def M (x c : ZMod p) : (ZMod p)[X] →ₗ[ZMod p] ZMod p :=
  lsum (fun j => ((x^j - c) * (j:ZMod p)⁻¹) • LinearMap.id)

lemma M_C (x c a : ZMod p) (P : (ZMod p)[X]) :
    M x c (C a*P) = a * M x c P := by
  rw [← smul_eq_C_mul,map_smul,smul_eq_mul]

lemma M_X (x c : ZMod p) (n : ℕ) :
    M x c (X^n) = (x^n-c)*(n:ZMod p)⁻¹ := by
  have h : (X^n : (ZMod p)[X]) = monomial n 1 := by
    rw [← C_mul_X_pow_eq_monomial,map_one,one_mul]
  rw [M,lsum_apply,h,sum_monomial_index _ _ (by simp)]
  simp

lemma M_shift (j : ℕ) (P : (ZMod p)[X]) :
    M 1 0 (X^(j*p)*P) = M 1 0 P := by
  induction P using Polynomial.induction_on' with
  | add P Q hp hq => rw [mul_add,map_add,map_add,hp,hq]
  | monomial n a =>
    rw [← C_mul_X_pow_eq_monomial,mul_left_comm,← pow_add,M_C,M_C,M_X,M_X,
      one_pow,one_pow,Nat.cast_add,Nat.cast_mul,ZMod.natCast_self,mul_zero,zero_add]

def Good (x c : ZMod p) (P : (ZMod p)[X]) : Prop :=
  M x c (E P) = P.eval x - c * P.eval 1

lemma Good.add {x c : ZMod p} {P Q : (ZMod p)[X]} (hP : Good x c P) (hQ : Good x c Q) :
    Good x c (P+Q) := by
  rw [Good,E_add,map_add,hP,hQ,eval_add,eval_add]
  ring

lemma Good.const {x c : ZMod p} {P : (ZMod p)[X]} (hP : Good x c P) (a : ZMod p) :
    Good x c (C a * P) := by
  rw [Good,E_C,M_C,hP,eval_mul,eval_mul,eval_C,eval_C]
  ring

lemma Good.sum {x c : ZMod p} {s : Finset ℕ} {g : ℕ → (ZMod p)[X]}
    (hg : ∀ i ∈ s, Good x c (g i)) : Good x c (∑ i ∈ s, g i) := by
  rw [Good,E_sum,map_sum,eval_finsetSum,eval_finsetSum,mul_sum,← sum_sub_distrib]
  exact sum_congr rfl hg

lemma Good.zero (x c : ZMod p) : Good x c 0 := by simp [Good,E]

lemma good_X (x c : ZMod p) (m : ℕ) (h : p ∣ m → x^m=c) : Good x c (X^m) := by
  rw [Good,E_X,M_C,M_X,eval_pow,eval_X,eval_pow,eval_X,one_pow,mul_one]
  by_cases hm : (m : ZMod p) = 0
  · rw [h ((ZMod.natCast_eq_zero_iff _ _).mp hm),sub_self,zero_mul,mul_zero]
  · rw [mul_left_comm,mul_inv_cancel₀ hm,mul_one]

lemma good_poly (x c : ZMod p) (a n : ℕ)
    (h : ∀ j ≤ n, p ∣ a + 3*j → x^(a+3*j)=c) : Good x c (X^a * (U p)^n) := by
  rw [U,mul_pow,mul_left_comm,← Polynomial.C_pow]
  apply Good.const
  rw [show (1-X^3 : (ZMod p)[X]) = C (-1)*X^3+1 by simp; ring,add_pow,mul_sum]
  apply Good.sum
  intro j hj
  rw [one_pow,mul_one,mul_pow,← Polynomial.C_pow,← pow_mul,
    show X^a * (C ((-1:ZMod p)^j) * X^(3*j) * (n.choose j : (ZMod p)[X])) =
      C ((-1:ZMod p)^j * (n.choose j : ZMod p)) * X^(a+3*j) by
        rw [map_mul,C_eq_natCast,pow_add]; ring]
  apply Good.const
  exact good_X x c _ (h j (Nat.le_of_lt_succ (mem_range.mp hj)))

lemma good_B (hp : 3 < p) (x c : ZMod p) : Good x c ((X^(3*p)+C 2)*B p) := by
  rw [B,mul_sum]
  apply Good.sum
  intro k hk
  by_cases hs : 3*k+1=p
  · rw [vanish_ratio hs,map_zero,zero_mul,mul_zero]
    exact Good.zero x c
  have he := exponent_lt hp (Nat.le_of_lt_succ (mem_range.mp hk)) hs
  rw [mul_left_comm,add_mul,← pow_add]
  apply Good.const
  apply Good.add
  · apply good_X
    intro h
    exact (he ((Nat.dvd_add_iff_right (dvd_mul_left p 3)).mpr h)).elim
  · apply Good.const
    exact good_X x c _ (fun h => (he h).elim)

lemma good_D (hp : 3 < p) (x c : ZMod p) (h : Good x c (A p)) : Good x c (D p) :=
  (h.const _).add ((good_B hp x c).const _)

lemma a_one : (A p).eval 1 = 0 := by
  rw [A,eval_finsetSum]
  apply sum_eq_zero
  intro k _
  simp [termA,U]

lemma b_one : (B p).eval 1 = total p := by
  rw [B,eval_finsetSum,total]
  apply sum_congr rfl
  intro k _
  simp

lemma d_one : (D p).eval 1 = (-3:ZMod p)^(p/2)*3*total p := by
  rw [D,eval_add,eval_mul,eval_mul,eval_C,eval_C,a_one,eval_mul,b_one,eval_add,
    eval_C,eval_pow,eval_X,one_pow]
  ring

lemma sign_three (hp : 3 < p) :
    (-3 : ZMod p)^(p/2) = (legendreSym 3 p : ZMod p) := by
  have ht := legendreSym.quadratic_reciprocity' (by omega : p ≠ 2) (by decide : (3 : ℕ) ≠ 2)
  have he := congrArg (fun i : ℤ => (i : ZMod p)) ht
  rw [Int.cast_mul,legendreSym.eq_pow p,Int.cast_pow,Int.cast_neg,Int.cast_one,
    Int.cast_natCast,show 3/2=(1:ℕ) by decide,mul_one,← mul_pow] at he
  norm_num at he
  exact he.symm

lemma sign_one (hp : 3 < p) (hc : p % 3 = 1) : (-3 : ZMod p)^(p/2) = 1 := by
  have h1 : (p:ZMod 3) = 1 := by rw [← ZMod.natCast_mod,hc,Nat.cast_one]
  have he : legendreSym 3 p = 1 :=
    (legendreSym.eq_one_iff' 3 (show (p:ZMod 3) ≠ 0 by rw [h1]; decide)).mpr ⟨1,by rw [h1,one_mul]⟩
  rw [sign_three hp,he,Int.cast_one]

lemma sign_two (hp : 3 < p) (hc : p % 3 = 2) : (-3 : ZMod p)^(p/2) = -1 := by
  have h2 : (p:ZMod 3) = 2 := by rw [← ZMod.natCast_mod,hc,Nat.cast_two]
  have he : legendreSym 3 p = -1 := by
    apply (legendreSym.eq_neg_one_iff' 3).mpr
    rw [h2]
    exact (by decide : ¬ ∃ x : ZMod 3, 2=x*x)
  rw [sign_three hp,he,Int.cast_neg,Int.cast_one]
section
variable {R : Type} [CommRing R]
lemma hsCol (n j : ℕ) : ((j : R)+1) * n.choose (j+1) = ((n : R)-j)*n.choose j := by
  by_cases hj : j ≤ n
  · have h := congrArg (fun a : ℕ => (a : R)) (Nat.choose_succ_right_eq n j)
    rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_sub hj,Nat.cast_add,Nat.cast_one] at h
    exact (mul_comm _ _).trans (h.trans (mul_comm _ _))
  · rw [Nat.choose_eq_zero_of_lt (by omega : n < j+1),
      Nat.choose_eq_zero_of_lt (by omega : n < j)]
    simp

lemma hsCentral (k : ℕ) : ((k : R)+1) * (k+1).centralBinom =
    2*(2*(k : R)+1)*k.centralBinom := by
  have h := congrArg (fun n : ℕ => (n : R)) (Nat.succ_mul_centralBinom_succ k)
  push_cast at h
  exact h
end

abbrev R2 (p : ℕ) := ZMod (p^2)

lemma halfBinom (hp : p.Prime) (ho : p ≠ 2) (k : ℕ) (hk : k < p) :
    (k.centralBinom : ZMod p) = (-4 : ZMod p)^k * (p/2).choose k := by
  let _ : Fact p.Prime := ⟨hp⟩
  have htw : 2*((↑(p/2 : ℕ)) : ZMod p) = -1 := by
    have h := Nat.two_mul_odd_div_two (hp.eq_two_or_odd.resolve_left ho)
    have he := congrArg (fun n : ℕ => (n : ZMod p)) h
    rw [Nat.cast_mul,Nat.cast_two,Nat.cast_sub hp.pos,Nat.cast_one,ZMod.natCast_self,
      zero_sub] at he
    exact he
  induction k with
  | zero => simp
  | succ k ih =>
    have hne : (↑(k+1 : ℕ) : ZMod p) ≠ 0 :=
      fun he => hk.not_ge (Nat.le_of_dvd (Nat.succ_pos k)
        ((CharP.cast_eq_zero_iff (ZMod p) p _).mp he))
    have hu := hsCentral (R := ZMod p) k
    rw [ih (by omega)] at hu
    apply mul_left_cancel₀ hne
    rw [Nat.cast_succ,hu,pow_succ (-4 : ZMod p),mul_left_comm ((k : ZMod p)+1),
      hsCol (R := ZMod p) (p/2) k]
    linear_combination 2 * (-4 : ZMod p)^k * (↑((p/2).choose k) : ZMod p) * htw


def seq (n : ℕ) : ℕ :=
  ∑ k ∈ range (n+1), n.choose k * (n-k).choose k * (n+k).choose k

def term (p k : ℕ) : ℕ := (3*k).choose k * k.centralBinom * (p+k).choose (3*k+1)

lemma row (n k : ℕ) :
    n.choose k * (n-k).choose k * (n+k).choose k =
    (3*k).choose k * k.centralBinom * (n+k).choose (3*k) := by
  have ha := Nat.choose_mul (n:=n) (show k ≤ 2*k by omega)
  have hb := Nat.choose_mul (n:=n+k) (show k ≤ 3*k by omega)
  rw [show 2*k-k=k by omega] at ha
  rw [Nat.add_sub_cancel,show 3*k-k=2*k by omega] at hb
  rw [← ha,Nat.centralBinom_eq_two_mul_choose]
  calc
    _ = (n+k).choose k * n.choose (2*k) * (2*k).choose k := by ring
    _ = _ := by rw [← hb]; ring

lemma stick (p k : ℕ) :
    ∑ n ∈ range p, (n+k).choose (3*k) = (p+k).choose (3*k+1) := by
  induction p with
  | zero =>
    rw [sum_range_zero,Nat.choose_eq_zero_of_lt (by omega)]
  | succ p ih =>
    rw [sum_range_succ,ih,show p+1+k=p+k+1 by omega,Nat.choose_succ_succ]
    exact Nat.add_comm _ _

omit [Fact p.Prime] in
lemma reduce (hp : p.Prime) (ho : p ≠ 2) :
    ∑ n ∈ range p, seq n = ∑ k ∈ range (p/2+1), term p k := by
  have hh := half_odd hp ho
  calc
    _ = ∑ n ∈ range p, ∑ k ∈ range p, (3*k).choose k * k.centralBinom *
        (n+k).choose (3*k) := by
      apply sum_congr rfl
      intro n hn
      rw [seq]
      simp_rw [row]
      refine sum_subset (range_mono (mem_range.mp hn)) ?_
      intro k _ hk
      have ht := mt mem_range.mpr hk
      rw [Nat.choose_eq_zero_of_lt (by omega : n+k < 3*k),mul_zero]
    _ = ∑ k ∈ range p, term p k := by
      rw [sum_comm]
      apply sum_congr rfl
      intro k _
      rw [← mul_sum,stick,term]
    _ = _ := by
      symm
      refine sum_subset (range_mono (by omega : p/2+1 ≤ p)) ?_
      intro k _ hk
      have ht := mt mem_range.mpr hk
      rw [term,Nat.choose_eq_zero_of_lt (by omega : p+k < 3*k+1),mul_zero]

omit [Fact p.Prime] in
lemma term_scale (hp : 0 < p) (k : ℕ) :
    term p k * (3*k+1) = p * (k.centralBinom * (p-1).choose (2*k) * (p+k).choose k) := by
  have ha := Nat.choose_mul (n:=p-1+k) (show k ≤ 3*k by omega)
  rw [Nat.add_sub_cancel,show 3*k-k=2*k by omega] at ha
  have hb := Nat.add_one_mul_choose_eq (p-1+k) (3*k)
  have hc := Nat.choose_mul_succ_eq (p-1+k) k
  rw [show p-1+k+1=p+k by omega] at hb hc
  rw [Nat.add_sub_cancel] at hc
  rw [term,mul_assoc,← hb]
  calc
    _ = ((p-1+k).choose (3*k) * (3*k).choose k)*(p+k)*k.centralBinom := by ring
    _ = ((p-1+k).choose k*(p+k))*(p-1).choose (2*k)*k.centralBinom := by rw [ha]; ring
    _ = _ := by rw [hc]; ring

omit [Fact p.Prime] in
lemma pn_zero : (p:R2 p)^2 = 0 := by
  rw [← Nat.cast_pow]
  exact ZMod.natCast_self _

omit [Fact p.Prime] in
lemma punit (hp : p.Prime) {j : ℕ} (hj : 0<j) (hlt : j < p) : IsUnit (j : R2 p) :=
  (ZMod.isUnit_natCast_iff_not_dvd_pow hp (by decide : 0 < 2)).mpr
    (Nat.not_dvd_of_pos_of_lt hj hlt)

omit [Fact p.Prime] in
lemma paired (hp : p.Prime) (j : ℕ) (hj : j < p) :
    ((p-1).choose j : R2 p)*(p+j).choose j = (-1:R2 p)^j := by
  induction j with
  | zero => simp
  | succ j ih =>
    have u : IsUnit ((j:R2 p)+1) := by simpa using punit hp (by omega : 0<j+1) hj
    have h1 := hsCol (R := R2 p) (p-1) j
    rw [Nat.cast_sub hp.pos,Nat.cast_one] at h1
    have h2 := congrArg (fun t : ℕ => (t:R2 p)) (Nat.add_one_mul_choose_eq (p+j) j)
    push_cast at h2
    apply (u.pow 2).mul_left_cancel
    rw [← Nat.add_assoc,pow_succ (-1:R2 p)]
    have he : ((p:R2 p)-1-j)*(p+j+1) = -((j:R2 p)+1)^2 := by
      linear_combination (pn_zero (p:=p))
    calc
      _ = (((j:R2 p)+1)*(p-1).choose (j+1)) *
        (((p+j+1).choose (j+1) : R2 p)*((j:R2 p)+1)) := by ring
      _ = ((p:R2 p)-1-j)*(p+j+1)*(((p-1).choose j : R2 p)*(p+j).choose j) := by
        rw [h1,← h2]; ring
      _ = _ := by rw [he,ih (by omega)]; ring

lemma modulo_rows (hp : p.Prime) (j : ℕ) (hj : j < p) :
    ((p-1).choose j : ZMod p) = (-1:ZMod p)^j ∧ ((p+j).choose j : ZMod p) = 1 := by
  induction j with
  | zero => simp
  | succ j ih =>
    obtain ⟨ha,hb⟩ := ih (by omega)
    have u : ((j:ZMod p)+1) ≠ 0 := by simpa using small_ne (by omega : 0<j+1) hj
    have h1 := hsCol (R := ZMod p) (p-1) j
    rw [Nat.cast_sub hp.pos,Nat.cast_one,ZMod.natCast_self,ha] at h1
    have h2 := congrArg (fun t : ℕ => (t:ZMod p)) (Nat.add_one_mul_choose_eq (p+j) j)
    push_cast at h2
    rw [ZMod.natCast_self,hb] at h2
    constructor
    · apply mul_left_cancel₀ u
      rw [pow_succ (-1:ZMod p)]
      linear_combination h1
    · apply mul_left_cancel₀ u
      rw [← Nat.add_assoc]
      linear_combination -h2

def rho (p : ℕ) : R2 p →+* ZMod p :=
  ZMod.castHom (show p ∣ p^2 by rw [sq]; exact dvd_mul_right _ _) (ZMod p)

def rep (x : ZMod p) : R2 p := p * (x.val : R2 p)

lemma rep_nat (n : ℕ) : rep (n : ZMod p) = (p : R2 p)*n := by
  rw [rep,ZMod.val_natCast]
  have ha := congrArg (fun t : ℕ => (t:R2 p)) (Nat.mod_add_div n p)
  rw [Nat.cast_add,Nat.cast_mul] at ha
  linear_combination (p:R2 p) * ha - (↑(n/p) : R2 p) * (pn_zero (p:=p))

def pack (p : ℕ) [Fact p.Prime] : ZMod p →+ R2 p where
  toFun := rep
  map_zero' := by simp [rep]
  map_add' x y := by
    rw [← ZMod.natCast_zmod_val x,← ZMod.natCast_zmod_val y,
      ← Nat.cast_add,rep_nat,rep_nat,rep_nat,Nat.cast_add,mul_add]

lemma pack_nat (n : ℕ) : pack p (n : ZMod p) = (p : R2 p)*n := rep_nat n

lemma pack_reduce (t : R2 p) : pack p (rho p t) = p*t := by
  rw [← ZMod.natCast_zmod_val t,map_natCast,pack_nat]

lemma pack_mul (a : R2 p) (z : ZMod p) :
    pack p z * a = pack p (z * rho p a) := by
  rw [← ZMod.natCast_zmod_val z,pack_nat,← map_natCast (rho p),← map_mul,pack_reduce,mul_assoc]

lemma term_reg (hp : 3 < p) {k : ℕ} (hk : k ≤ p/2) (hk' : 3*k+1 ≠ p) :
    (term p k : R2 p) = pack p (f p k) := by
  have hp' : p.Prime := Fact.out
  have hu : IsUnit (↑(3*k+1 : ℕ) : R2 p) :=
    (ZMod.isUnit_natCast_iff_not_dvd_pow hp' (by decide : 0 < 2)).mpr (exponent_lt hp hk hk')
  apply hu.mul_right_cancel
  rw [← Nat.cast_mul,term_scale (by omega),Nat.cast_mul,← pack_reduce,pack_mul,map_natCast (rho p),map_natCast (rho p),
    regular_ratio hp hk hk']
  have hh := half_odd hp' (by omega)
  have ha := (modulo_rows hp' (2*k) (by omega)).1
  have hb := (modulo_rows hp' k (by omega)).2
  rw [Nat.cast_mul,Nat.cast_mul,ha,hb,pow_mul,show (-1:ZMod p)^2=1 by ring,
    one_pow,mul_one,mul_one,w,halfBinom hp' (by omega) k (by omega)]

omit [Fact p.Prime] in
lemma term_exc (hp : p.Prime) (ho : p ≠ 2) {m : ℕ} (hm : 3*m+1=p) :
    (term p m : R2 p) = (m.centralBinom : R2 p) := by
  have hh := half_odd hp ho
  have he : (-1:R2 p)^m = 1 := by
    have : Even m := ⟨m/2,by omega⟩
    exact this.neg_one_pow
  have ha : (p+m).choose (3*m+1) = (p+m).choose m := by rw [hm,Nat.choose_symm_add]
  rw [term,ha,show 3*m=p-1 by omega,Nat.cast_mul,Nat.cast_mul,mul_right_comm,
    paired hp m (by omega),he,one_mul]

def moment (p n : ℕ) : ZMod p :=
  ∑ k ∈ range (n+1), (-1:ZMod p)^k * n.choose k * (↑(3*k+1 : ℕ) : ZMod p)⁻¹

lemma good_A_two (hp : 3 < p) (hc : p % 3=2) (x : ZMod p) :
    Good x (x^2) (A p) := by
  have hp' : p.Prime := Fact.out
  have hh := half_odd hp' (by omega)
  rw [A]
  apply Good.sum
  intro k hk
  have hk' := Nat.le_of_lt_succ (mem_range.mp hk)
  apply Good.const
  rw [termA]
  apply good_poly
  intro j hj hdiv
  obtain ⟨q,hq⟩ := hdiv
  have he := twice_aexp hp' (by omega) hk'
  have hq' : q < 5 := by
    by_contra! h5
    have := Nat.mul_le_mul_left p h5
    omega
  have ht : q = 2 := by interval_cases q <;> omega
  rw [hq,ht,pow_mul,ZMod.pow_card]

lemma eval_A_at {x : ZMod p} (hp : 3 < p) (hx : 4*x^3 = 1) :
    (A p).eval x = x^3 * (B p).eval x := by
  have hp' : p.Prime := Fact.out
  have hy : (U p).eval x = x^3 := by
    rw [U,eval_mul,eval_C,eval_sub,eval_one,eval_pow,eval_X]
    linear_combination -third p*hx + x^3*third_spec hp
  rw [A,B,eval_finsetSum,eval_finsetSum,mul_sum]
  apply sum_congr rfl
  intro k hk
  have hk' := Nat.le_of_lt_succ (mem_range.mp hk)
  have hh := half_odd hp' (by omega)
  have he : aexp p k + 3*(3*k+1)=p*3+(3*k+1) := by unfold aexp; omega
  simp only [termA,eval_mul,eval_C,eval_pow,eval_X,hy]
  rw [← pow_mul,← pow_add,he,pow_add,pow_mul x p,ZMod.pow_card]
  ring

lemma eval_B_at {x : ZMod p} (hx : 4*x^3 = 1) :
    (B p).eval x = x * moment p (p/2) := by
  rw [B,moment,eval_finsetSum,mul_sum]
  apply sum_congr rfl
  intro k _
  have he : (-4:ZMod p)^k*(x^3)^k=(-1)^k := by rw [← mul_pow,neg_mul,hx]
  rw [eval_mul,eval_C,eval_pow,eval_X,pow_succ x (3*k),pow_mul,f,w,← he]
  ring

lemma total_two_aux (hp : 3 < p) (hc : p % 3=2) {x : ZMod p} (hx : 4*x^3=1) :
    2*x*total p = moment p (p/2) := by
  have hg := good_D hp x (x^2) (good_A_two hp hc x)
  rw [Good,E_two hp hc,map_zero,d_one,sign_two hp hc] at hg
  have he : (D p).eval x = (2*x^3-2)*x*moment p (p/2) := by
    rw [D,eval_add,eval_mul,eval_mul,eval_C,eval_C,eval_A_at hp hx,eval_mul,eval_add,
      eval_C,eval_pow,eval_X,eval_B_at hx,sign_two hp hc,mul_comm 3 p,pow_mul x p,ZMod.pow_card]
    ring
  rw [he] at hg
  have hn : x ≠ 0 := by intro h; rw [h] at hx; simp at hx
  apply mul_left_cancel₀ (mul_ne_zero (three_ne hp) hn)
  linear_combination -2*hg - x*moment p (p/2)*hx

lemma total_two (hp : 3 < p) (hc : p % 3=2) {s : ℕ} (hs : 6*s=p+1) :
    (-4 : ZMod p)^(2*s)*total p = 2*moment p (p/2) := by
  let x := (2:ZMod p)^(4*s-2)
  have hn : (2:ZMod p) ≠ 0 := by simpa using small_ne (by decide : 0 < 2) (by omega : 2<p)
  have hx : 4*x^3=1 := by
    rw [show (4:ZMod p) = 2^2 by norm_num]
    dsimp only [x]
    rw [← pow_mul,← pow_add,show 2+(4*s-2)*3=(p-1)*2 by omega,
      pow_mul,ZMod.pow_card_sub_one_eq_one hn,one_pow]
  have he : (-4:ZMod p)^(2*s) = 4*x := by
    dsimp only [x]
    rw [pow_mul,show (-4:ZMod p)^2=2^4 by norm_num,← pow_mul,
      show (4:ZMod p)=2^2 by norm_num,← pow_add,show 2+(4*s-2)=4*s by omega]
  rw [he]
  linear_combination 2*total_two_aux hp hc hx
lemma otherBinom (hp : p.Prime) (ho : p ≠ 2) (k : ℕ) (hk : k < p) :
    (((p/2+k).choose k) : ZMod p) = (-1 : ZMod p)^k * (p/2).choose k := by
  let _ : Fact p.Prime := ⟨hp⟩
  have htw : 2*((↑(p/2 : ℕ)) : ZMod p) = -1 := by
    have h := Nat.two_mul_odd_div_two (hp.eq_two_or_odd.resolve_left ho)
    have he := congrArg (fun n : ℕ => (n : ZMod p)) h
    rw [Nat.cast_mul,Nat.cast_two,Nat.cast_sub hp.pos,Nat.cast_one,ZMod.natCast_self,
      zero_sub] at he
    exact he
  induction k with
  | zero => simp
  | succ k ih =>
    have hne : (↑(k+1 : ℕ) : ZMod p) ≠ 0 :=
      fun he => hk.not_ge (Nat.le_of_dvd (Nat.succ_pos k)
        ((CharP.cast_eq_zero_iff (ZMod p) p _).mp he))
    have hu := congrArg (fun n : ℕ => (n : ZMod p)) (Nat.add_one_mul_choose_eq (p/2+k) k)
    push_cast at hu
    rw [ih (by omega)] at hu
    apply mul_left_cancel₀ hne
    rw [Nat.cast_succ,← Nat.add_assoc, mul_comm ((k : ZMod p)+1),← hu,
      pow_succ (-1 : ZMod p),mul_left_comm ((k : ZMod p)+1),
      hsCol (R := ZMod p) (p/2) k]
    linear_combination (-1 : ZMod p)^k * (↑((p/2).choose k) : ZMod p) * htw


lemma beta_step (hp : 3 < p) (hc : p % 3=2) {n : ℕ} (hn : n+1 ≤ p/2) :
    (3*((n:ZMod p)+1)+1) * moment p (n+1) = 3*((n:ZMod p)+1) * moment p n := by
  have h0 := congrArg (fun t : ℤ => (t:ZMod p))
    (Int.alternating_sum_range_choose_of_ne (Nat.succ_ne_zero n))
  push_cast at h0
  rw [moment,mul_sum]
  calc
    _ = (∑ k ∈ range (n+1+1), (-1:ZMod p)^k * (n+1).choose k) +
        3*((n:ZMod p)+1) * ∑ k ∈ range (n+1+1),
          (-1:ZMod p)^k * n.choose k * (↑(3*k+1 : ℕ) : ZMod p)⁻¹ := by
      rw [mul_sum,← sum_add_distrib]
      apply sum_congr rfl
      intro k hk
      have hk' := mem_range.mp hk
      have hd : (↑(3*k+1 : ℕ) : ZMod p) ≠ 0 := fun h =>
        exponent_lt hp (by omega) (by omega) ((ZMod.natCast_eq_zero_iff _ _).mp h)
      have he := congrArg (fun t : ℕ => (t:ZMod p)) (Nat.choose_mul_succ_eq n k)
      rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_sub (by omega),Nat.cast_add,Nat.cast_one] at he
      have hf := mul_inv_cancel₀ hd
      rw [Nat.cast_add,Nat.cast_one,Nat.cast_mul,Nat.cast_ofNat] at hf ⊢
      linear_combination (-1:ZMod p)^k * ((↑((n+1).choose k) : ZMod p) * hf -
        3 * (3*(k:ZMod p)+1)⁻¹ * he)
    _ = _ := by
      rw [h0,zero_add,sum_range_succ,Nat.choose_eq_zero_of_lt (by omega : n < n+1),
        Nat.cast_zero,mul_zero,zero_mul,add_zero,moment]

lemma beta_recip (hp : 3 < p) (hc : p % 3=2) {s : ℕ} (hs : 6*s=p+1)
    (n : ℕ) (hn : n ≤ p/2) :
    ((n+2*s).choose (2*s) : ZMod p) * moment p n = 1 := by
  induction n with
  | zero => simp [moment]
  | succ n ih =>
    have hu := beta_step hp hc hn
    have ht : 3*((n:ZMod p)+1)+1 = 3*(↑(n+2*s+1 : ℕ) : ZMod p) := by
      have he := congrArg (fun t : ℕ => (t:ZMod p)) hs
      rw [Nat.cast_mul,Nat.cast_ofNat,Nat.cast_add,Nat.cast_one,ZMod.natCast_self] at he
      push_cast
      linear_combination -he
    rw [ht] at hu
    have he := mul_left_cancel₀ (three_ne hp)
      (show (3:ZMod p)*(↑(n+2*s+1 : ℕ)*moment p (n+1)) = 3*(((n:ZMod p)+1)*moment p n) by
        rw [← mul_assoc,← mul_assoc,hu])
    have ha := congrArg (fun t : ℕ => (t:ZMod p)) (Nat.choose_mul_succ_eq (n+2*s) (2*s))
    rw [Nat.cast_mul,Nat.cast_mul,show n+2*s+1-2*s=n+1 by omega,Nat.cast_succ n] at ha
    have hn' : (n:ZMod p)+1 ≠ 0 := by
      simpa using small_ne (by omega : 0<n+1) (by omega : n+1 < p)
    apply mul_left_cancel₀ hn'
    rw [show n+1+2*s=n+2*s+1 by omega]
    linear_combination ((n+2*s).choose (2*s) : ZMod p) * he -
      moment p (n+1)*ha + ((n:ZMod p)+1) * ih (by omega)

lemma total_factor (hp : 3 < p) (hc : p % 3=2) {s : ℕ} (hs : 6*s=p+1) :
    total p * ((2*s).centralBinom : ZMod p) = 2 := by
  have hp' : p.Prime := Fact.out
  have he := beta_recip hp hc hs (p/2) le_rfl
  rw [otherBinom hp' (by omega) (2*s) (by omega),pow_mul,
    show (-1:ZMod p)^2 = 1 by ring,one_pow,one_mul] at he
  rw [halfBinom hp' (by omega) (2*s) (by omega)]
  linear_combination (((p/2).choose (2*s) : ZMod p) * total_two hp hc hs) + 2*he

lemma completed_two (hp : 3 < p) (hc : p % 3=2) {s : ℕ} (hs : 6*s=p+1) :
    ((∑ n ∈ range p, seq n : ℕ) : R2 p) * (2*s).centralBinom = 2*p := by
  have hp' : p.Prime := Fact.out
  rw [reduce hp' (by omega),Nat.cast_sum]
  have he : (∑ k ∈ range (p/2+1), (term p k : R2 p)) = pack p (total p) := by
    rw [total,map_sum]
    apply sum_congr rfl
    intro k hk
    exact term_reg hp (Nat.le_of_lt_succ (mem_range.mp hk)) (by omega)
  rw [he,pack_mul,map_natCast (rho p),total_factor hp hc hs]
  simpa only [Nat.cast_two] using (pack_nat (p:=p) 2).trans (mul_comm _ _)

omit [Fact p.Prime] in
lemma rational_num {t b : ℕ} (hb : 0 < b) (hu : IsUnit (b : R2 p))
    (ht : (t : R2 p)*b = 2*p) :
    ((t:ℚ) - (2*p:ℚ)/b).num % (p^2 : ℤ) = 0 := by
  let z : ℚ := t - (2*p:ℚ)/b
  have hb' : (b:ℚ) ≠ 0 := by exact_mod_cast hb.ne'
  have hd : (z.den:ℚ) ≠ 0 := by exact_mod_cast z.den_ne_zero
  have hz : (z.num:ℚ) / z.den = ((t:ℚ)*b-2*p)/b := by
    rw [Rat.num_div_den,sub_div,mul_div_cancel_right₀ _ hb']
  have he : z.num * (b:ℤ) = ((t:ℤ)*b-2*p)*z.den := by
    exact_mod_cast (div_eq_div_iff hd hb').mp hz
  have ha := congrArg (fun i : ℤ => (i:R2 p)) he
  push_cast at ha
  rw [ht,sub_self,zero_mul] at ha
  have h0 : (z.num:R2 p)=0 := hu.mul_right_cancel (ha.trans (zero_mul (b:R2 p)).symm)
  apply Int.emod_eq_zero_of_dvd
  rw [← Nat.cast_pow]
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h0

omit [Fact p.Prime] in
lemma goal_three (hp : p.Prime) (hc : p % 3=2) :
    ((∑ n ∈ range p, (seq n : ℚ)) -
      (2*p:ℚ)/((2*(p+1)/3).choose ((p+1)/3) : ℚ)).num % (p^2 : ℤ) = 0 := by
  by_cases h : p=2
  · subst p
    norm_num [seq,sum_range_succ,Nat.choose]
  let _ : Fact p.Prime := ⟨hp⟩
  let s := (p+1)/6
  have hh := half_odd hp h
  have h3 : 3 < p := by omega
  have hs : 6*s=p+1 := by dsimp only [s]; omega
  have he := total_factor h3 hc hs
  have hn : ((2*s).centralBinom : ZMod p) ≠ 0 := by
    intro hz
    rw [hz,mul_zero] at he
    exact (show (2 : ZMod p) ≠ 0 by simpa using small_ne (by decide : 0<2) (by omega : 2<p))
      he.symm
  have hu : IsUnit ((2*s).centralBinom : R2 p) :=
    (ZMod.isUnit_natCast_iff_not_dvd_pow hp (by decide : 0 < 2)).mpr (fun h' =>
      hn ((ZMod.natCast_eq_zero_iff _ _).mpr h'))
  rw [← Nat.cast_sum,show (p+1)/3=2*s by omega,show 2*(p+1)/3=2*(2*s) by omega,
    ← Nat.centralBinom_eq_two_mul_choose]
  exact rational_num (Nat.centralBinom_pos _) hu (completed_two h3 hc hs)

end CubicPeriod3
end

theorem Conjectures.Oeis.A208425Goal3 : (by
  classical
  exact
    let a (n : ℕ) : ℕ :=
      ∑ k ∈ Finset.range (n + 1), n.choose k * (n - k).choose k * (n + k).choose k
    ∀ p : ℕ, p.Prime → p % 3 = 2 → ((∑ k ∈ Finset.range p, (a k : ℚ)) -
          (2 * p : ℚ) / ((2 * (p + 1) / 3).choose ((p + 1) / 3) : ℚ)).num % (p ^ 2 : ℤ) = 0) := by
  exact fun _ hp hc => CubicPeriod3.goal_three hp hc
