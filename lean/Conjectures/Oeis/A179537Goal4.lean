import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import Mathlib.Data.Nat.Choose.Lucas
import Mathlib.Data.Nat.Choose.Central
import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
/-!
Z.-W. Sun's A179537, fourth conjecture. Earlier verified result: PetrouilFan,
https://lefttosolve.com/p/OeisA179537.conjecture4 (2026-11-28).
This proof uses a pair of signed column moments; the two certificates are
1 and 2n−3j−3.  The weighted central-binomial identity is proved below
using a separate elementary telescoping certificate.
-/
namespace SignedColumn
open Finset
section
variable {R : Type} [CommRing R]
lemma hsRow (n j : ℕ) : ((n : R)+1) * n.choose j =
    (((n : R)+1)-j) * (n+1).choose j := by
  by_cases hj : j ≤ n+1
  · have h := congrArg (fun a : ℕ => (a : R)) (Nat.choose_mul_succ_eq n j)
    rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_sub hj,Nat.cast_add,Nat.cast_one] at h
    exact (mul_comm _ _).trans (h.trans (mul_comm _ _))
  · rw [Nat.choose_eq_zero_of_lt (by omega : n < j),
      Nat.choose_eq_zero_of_lt (by omega : n+1 < j)]
    simp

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

def B (p j n : ℕ) : R2 p := (-1)^n * (n.choose j : R2 p)^2
def S (p j : ℕ) : R2 p := ∑ n ∈ range p, B p j n
def T (p j : ℕ) : R2 p := ∑ n ∈ range p, (2*(n : R2 p)+1-j)*B p j n

lemma pp (p : ℕ) : (p : R2 p)^2 = 0 := by
  rw [← Nat.cast_pow]
  exact ZMod.natCast_self _

lemma unit {p n : ℕ} (hp : p.Prime) (hn : 0 < n) (hlt : n < p) :
    IsUnit (n : R2 p) :=
  (ZMod.isUnit_natCast_iff_not_dvd_pow hp (by decide : 0 < 2)).mpr
    (fun h => hlt.not_ge (Nat.le_of_dvd hn h))

lemma Bs (p j n : ℕ) :
    ((n : R2 p) + 1 - j)^2 * B p j (n+1) = -((n : R2 p)+1)^2 * B p j n := by
  unfold B
  rw [pow_succ (-1 : R2 p)]
  linear_combination -(-1 : R2 p)^n *
    (((n : R2 p)+1-j) * (n+1).choose j + ((n : R2 p)+1)*n.choose j) *
    (Eq.symm (hsRow (R := R2 p) n j))

lemma Bc (p j n : ℕ) :
    ((j : R2 p) + 1)^2 * B p (j+1) n = ((n : R2 p)-j)^2 * B p j n := by
  unfold B
  linear_combination (-1 : R2 p)^n *
    (((j : R2 p)+1)*n.choose (j+1) + ((n : R2 p)-j)*n.choose j) *
    (hsCol (R := R2 p) n j)

lemma telescope {p : ℕ} (hp : 0 < p) (j : ℕ) (f : R2 p → R2 p) :
    ∑ n ∈ range p,
      ((((n : R2 p) - j)^2 * f n + (n+1)^2 * f (n+1)) * B p j n) = 0 := by
  let F := fun n : ℕ => ((n : R2 p)-j)^2 * B p j n * f n
  have hs (n : ℕ) :
      (((n : R2 p) - j)^2 * f n + (n+1)^2 * f (n+1)) * B p j n =
        F n - F (n+1) := by
    dsimp only [F]
    rw [Nat.cast_add,Nat.cast_one,Bs]
    ring
  have h0 : F 0 = 0 := by cases j <;> simp [F,B]
  have he : F p = 0 := by
    have e := Bs p j (p-1)
    rw [Nat.sub_add_cancel hp,Nat.cast_sub hp,Nat.cast_one,sub_add_cancel,pp] at e
    simp only [F,e,neg_zero,zero_mul]
  rw [sum_congr rfl (fun n _ => hs n),sum_range_sub',h0,he,sub_zero]

lemma up {p j : ℕ} (hp : p.Prime) (hj : j+1 < p) :
    T p j + 2*((j : R2 p)+1)*S p (j+1) = 0 := by
  have hi : IsUnit ((j : R2 p)+1) := by simpa using unit hp (by omega : 0 < j+1) hj
  apply hi.mul_left_cancel
  rw [mul_zero,T,S,mul_sum,← sum_add_distrib,mul_sum]
  refine Eq.trans ?_ (telescope hp.pos j (fun _ => 1))
  apply sum_congr rfl
  intro n _
  linear_combination 2 * Bc p j n

lemma down {p j : ℕ} (hp : p.Prime) (hj : j+1 < p) :
    2*T p (j+1) = ((j : R2 p)+1)*S p j := by
  have hi : IsUnit ((j : R2 p)+1) := by simpa using unit hp (by omega : 0 < j+1) hj
  apply sub_eq_zero.mp
  apply (hi.pow 2).mul_left_cancel
  rw [mul_zero,T,S,mul_sum,mul_sum,← sum_sub_distrib,mul_sum]
  refine Eq.trans ?_ (telescope hp.pos j (fun x => 2*x - 3*j - 3))
  apply sum_congr rfl
  intro n _
  rw [Nat.cast_add,Nat.cast_one]
  linear_combination 2*(2*(n : R2 p)-j) * Bc p j n

lemma baseST {p : ℕ} (hp : p.Prime) (ho : p ≠ 2) :
    S p 0 = 1 ∧ T p 0 = p := by
  have hu : IsUnit (2 : R2 p) := by
    simpa using unit hp (by decide : 0 < 2) ((hp.odd_iff.mp (hp.odd_of_ne_two ho)))
  have hz : (-1 : R2 p)^p = -1 := (hp.odd_of_ne_two ho).neg_one_pow
  constructor
  · apply hu.mul_left_cancel
    rw [S,mul_sum]
    calc
      _ = ∑ n ∈ range p, ((-1 : R2 p)^n - (-1)^(n+1)) := by
        apply sum_congr rfl
        intro n _
        simp only [B,Nat.choose_zero_right,Nat.cast_one,pow_succ (-1 : R2 p)]
        ring
      _ = _ := by rw [sum_range_sub' (fun n => (-1 : R2 p)^n),hz]; ring
  · rw [T]
    calc
      _ = ∑ n ∈ range p, ((-1 : R2 p)^n * n - (-1)^(n+1) * (↑(n+1 : ℕ))) := by
        apply sum_congr rfl
        intro n _
        simp only [B,Nat.choose_zero_right,Nat.cast_one,Nat.cast_add,Nat.cast_zero,
          pow_succ (-1 : R2 p)]
        ring
      _ = _ := by
        rw [sum_range_sub' (fun n => (-1 : R2 p)^n*n),hz,Nat.cast_zero]
        ring

lemma evenST {p : ℕ} (hp : p.Prime) (ho : p ≠ 2) (k : ℕ) (hk : 2*k < p) :
    (-16 : R2 p)^k * S p (2*k) = k.centralBinom ∧
    (-16 : R2 p)^k * k.centralBinom * T p (2*k) = 16^k * p := by
  induction k with
  | zero => simpa using baseST hp ho
  | succ k ih =>
    obtain ⟨hs,ht⟩ := ih (by omega)
    have u := up (j := 2*k+1) hp (by omega)
    have d := down (j := 2*k) hp (by omega)
    have v := up (j := 2*k) hp (by omega)
    have e := down (j := 2*k+1) hp (by omega)
    have c := hsCentral (R := R2 p) k
    push_cast at u d v e
    rw [show 2*(k+1) = 2*k+1+1 by omega, pow_succ (-16 : R2 p) k, pow_succ (16 : R2 p) k]
    have uu : IsUnit (2 : R2 p) := by
      simpa using unit hp (by decide : 0 < 2) (show 2 < p from hp.odd_iff.mp (hp.odd_of_ne_two ho))
    constructor
    · have uk : IsUnit ((k : R2 p)+1) := by
        simpa using unit hp (by omega : 0 < k+1) (by omega)
      apply uk.mul_left_cancel
      linear_combination (-16 : R2 p)^k * (-4*u + 2*d) +
        2*(2*(k : R2 p)+1)*hs - c
    · apply uu.mul_left_cancel
      linear_combination -16*(-16 : R2 p)^k*(↑(k+1).centralBinom*e +
        2*S p (2*k+1)*c + 2*(↑k.centralBinom)*v) + 32*ht

/- Independent derivation of the weighted binomial evaluation. -/
def W (n k : ℕ) : ℤ := ((n-1+k).choose k : ℤ)^2
def F (n k : ℕ) : ℤ := (2*k + 3*(n : ℤ)) * k^2 * W n k
def L (n : ℕ) : ℤ := ∑ k ∈ range n, W n k
def centralSum (n : ℕ) : ℤ := ∑ k ∈ range n, (21*(k : ℤ)+8)*k.centralBinom^3

lemma wstep {n : ℕ} (hn : 0 < n) (k : ℕ) :
    F n (k+1) - F n k = (n : ℤ)^2*((4*n+2)*W (n+1) k - n*W n k) := by
  have h := Nat.add_one_mul_choose_eq (n-1+k) k
  have g := Nat.choose_mul_succ_eq (n-1+k) k
  rw [show n-1+k+1=n+k by omega] at h g
  rw [Nat.add_sub_cancel] at g
  have hu : ((k : ℤ)+1)^2 * W n (k+1) = ((n : ℤ)+k)^2 * W n k := by
    rw [W,W,← mul_pow,← mul_pow,show n-1+(k+1) = n+k by omega, mul_comm]
    exact_mod_cast (congrArg (fun x : ℕ => x^2) h.symm)
  have hv : (n : ℤ)^2 * W (n+1) k = ((n : ℤ)+k)^2 * W n k := by
    rw [W,W,Nat.add_sub_cancel,← mul_pow,← mul_pow,mul_comm (n : ℤ),
      mul_comm ((n : ℤ)+k)]
    exact_mod_cast (congrArg (fun x : ℕ => x^2) g.symm)
  rw [F,F,Nat.cast_add,Nat.cast_one]
  linear_combination (2*((k : ℤ)+1)+3*n)*hu - (4*(n : ℤ)+2)*hv

lemma wdiag {n : ℕ} (hn : 0 < n) : 4 * W n n = (n.centralBinom : ℤ)^2 := by
  have h := Nat.choose_mul_succ_eq (n-1+n) n
  rw [show n-1+n+1=2*n by omega,show 2*n-n=n by omega] at h
  have he : 2 * (n-1+n).choose n = n.centralBinom := by
    apply Nat.eq_of_mul_eq_mul_left hn
    rw [Nat.centralBinom_eq_two_mul_choose]
    exact (by simpa only [mul_assoc,mul_comm,mul_left_comm] using h)
  rw [W]
  have hi : 2 * ((n-1+n).choose n : ℤ) = n.centralBinom := by exact_mod_cast he
  rw [← hi]
  ring

lemma lstep {n : ℕ} (hn : 0 < n) :
    4*((4*(n : ℤ)+2)*L (n+1) - n*L n) = (21*n+8)*(n.centralBinom : ℤ)^2 := by
  have u := Finset.sum_congr (s₁ := range n) rfl (fun k _ => wstep hn k)
  rw [sum_range_sub,← mul_sum,sum_sub_distrib,← mul_sum,← mul_sum] at u
  have h0 : F n 0 = 0 := by simp [F]
  rw [h0,sub_zero,F] at u
  have hd : W (n+1) n = (n.centralBinom : ℤ)^2 := by
    rw [W,Nat.add_sub_cancel,← two_mul,Nat.centralBinom_eq_two_mul_choose]
  rw [L,L,sum_range_succ,hd]
  apply mul_left_cancel₀ (show (n : ℤ)^2 ≠ 0 by positivity)
  linear_combination -4*u + 5*(n : ℤ)^3*wdiag hn

lemma central_formula (n : ℕ) :
    centralSum n = 4*n*(n.centralBinom : ℤ)*L n := by
  induction n with
  | zero => simp [centralSum]
  | succ n ih =>
    by_cases hn : n = 0
    · subst n
      norm_num [centralSum,L,W,Nat.centralBinom_eq_two_mul_choose,Nat.choose]
    have u := lstep (Nat.pos_of_ne_zero hn)
    have h := hsCentral (R := ℤ) n
    unfold centralSum at *
    rw [sum_range_succ,ih,Nat.cast_succ]
    linear_combination -(n.centralBinom : ℤ)*u - 4*L (n+1)*h

lemma L_mod {p : ℕ} (hp : p.Prime) : (L p : ZMod p) = 1 := by
  unfold L
  rw [Int.cast_sum,sum_eq_single 0]
  · simp [W]
  · intro k hk h0
    have := hp.pos
    have hu : p ∣ (p-1+k).choose k := hp.dvd_choose (mem_range.mp hk) (by omega) (by omega)
    have hz := (CharP.cast_eq_zero_iff (ZMod p) p _).mpr hu
    rw [W,Int.cast_pow,Int.cast_natCast,hz]
    norm_num
  · intro h0
    exact (h0 (mem_range.mpr hp.pos)).elim

lemma lift {p : ℕ} {x y : ℤ} (h : (x : ZMod p) = y) :
    (p : R2 p) * x = (p : R2 p) * y := by
  have h' := (ZMod.intCast_eq_intCast_iff x y p).mp h
  have ht : (p : ℤ) * x ≡ (p : ℤ) * y [ZMOD ↑(p^2 : ℕ)] := by
    rw [Nat.cast_pow,pow_two]
    exact h'.mul_left'
  have he := (ZMod.intCast_eq_intCast_iff _ _ _).mpr ht
  push_cast at he
  exact he

lemma central_mod {p : ℕ} (hp : p.Prime) : (centralSum p : R2 p) = 8 * p := by
  let _ : Fact (Nat.Prime p) := ⟨hp⟩
  have u : (p.centralBinom : ZMod p) = 2 := by
    have h := (ZMod.natCast_eq_natCast_iff _ _ _).mpr
      (Choose.choose_mul_mul_modEq_choose_nat (p := p) (a := 2) (b := 1))
    simpa [Nat.centralBinom_eq_two_mul_choose,mul_comm] using h
  have h : ((4 * (p.centralBinom : ℤ) * L p : ℤ) : ZMod p) = ((8 : ℤ) : ZMod p) := by
    push_cast
    rw [u,L_mod hp]
    ring
  have h' := lift h
  rw [central_formula]
  push_cast at h' ⊢
  linear_combination h'

def shortSum (p : ℕ) : ℤ := ∑ k ∈ range p, (16 : ℤ)^k * k.centralBinom

lemma halfBinom {p : ℕ} (hp : p.Prime) (ho : p ≠ 2) (k : ℕ) (hk : k < p) :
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

lemma short_pow {p : ℕ} (hp : p.Prime) (ho : p ≠ 2) :
    (shortSum p : ZMod p) = (-63 : ZMod p)^(p/2) := by
  have ht : p/2+1 ≤ p := by have := hp.two_le; omega
  unfold shortSum
  rw [Int.cast_sum]
  calc
    _ = ∑ k ∈ range p, (-64 : ZMod p)^k * (1 : ZMod p)^(p/2-k) *
          (↑((p/2).choose k) : ZMod p) := by
      apply sum_congr rfl
      intro k hk
      rw [Int.cast_mul,Int.cast_pow,Int.cast_natCast,halfBinom hp ho k (mem_range.mp hk),
        one_pow,mul_one,← mul_assoc,← mul_pow]
      norm_num
    _ = ((-64 : ZMod p) + 1)^(p/2) := by
      rw [add_pow]
      symm
      refine sum_subset (range_mono ht) ?_
      intro k _ hk
      rw [Nat.choose_eq_zero_of_lt (by have := mt mem_range.mpr hk; omega : p/2 < k),
        Nat.cast_zero,mul_zero]
    _ = _ := by norm_num

lemma seven {p : ℕ} (hp : p.Prime) (ho : p ≠ 2) (ht : p ≠ 3) :
    letI : Fact (Nat.Prime 7) := ⟨by decide⟩
    (-63 : ZMod p)^(p/2) = (legendreSym 7 p : ZMod p) := by
  let _ : Fact p.Prime := ⟨hp⟩
  let _ : Fact (Nat.Prime 7) := ⟨by decide⟩
  have h3 : ((3 : ℤ) : ZMod p) ≠ 0 := by
    have hn : 3 < p := by
      have := hp.two_le
      omega
    have h' : ((3 : ℕ) : ZMod p) ≠ 0 := by
      intro he
      exact hn.not_ge (Nat.le_of_dvd (by decide : 0 < 3)
        ((CharP.cast_eq_zero_iff (ZMod p) p _).mp he))
    simpa using h'
  have h := legendreSym.quadratic_reciprocity' ho (by decide : (7 : ℕ) ≠ 2)
  rw [h,Int.cast_mul,legendreSym.eq_pow p]
  have hv : ((3 : ℤ)^2 : ℤ) = 9 := by decide
  have hx : ((9 : ℤ) : ZMod p)^(p/2) = 1 := by
    rw [← legendreSym.eq_pow p,← hv,legendreSym.sq_one' p h3,Int.cast_one]
  rw [Int.cast_pow,Int.cast_neg,Int.cast_one,mul_comm (p/2) (7/2),pow_mul]
  rw [show (-63 : ZMod p) = (-1)^((7:ℕ)/2) * ((↑(7:ℕ) : ℤ) : ZMod p) *
      ((9 : ℤ) : ZMod p) by norm_num, mul_pow,hx, mul_one,mul_pow]

lemma short_mod {p : ℕ} (hp : p.Prime) (ho : p ≠ 2) :
    letI : Fact (Nat.Prime 7) := ⟨by decide⟩
    21 * (p : R2 p) * shortSum p = 21 * (p : R2 p) * legendreSym 7 p := by
  let _ : Fact (Nat.Prime 7) := ⟨by decide⟩
  by_cases h : p = 3
  · subst p
    have hz : 21 * (↑(3 : ℕ) : R2 3) = 0 := by decide
    rw [hz,zero_mul,zero_mul]
  have hx := lift ((short_pow hp ho).trans (seven hp ho h))
  rw [mul_assoc,mul_assoc,hx]

def a (n : ℕ) : ℤ :=
  ∑ k ∈ range (n + 1), (n.choose k : ℤ) ^ 2 * ((n-k).choose k : ℤ) ^ 2 * (-16 : ℤ) ^ k

def ans (p : ℕ) : ℤ := ∑ n ∈ range p, (42*(n : ℤ)+37)*(-1)^n * a n

lemma split_choose (n k : ℕ) :
    (n.choose k : ℤ) ^ 2 * ((n-k).choose k : ℤ)^2 =
    (n.choose (2*k) : ℤ)^2 * (k.centralBinom : ℤ)^2 := by
  have h := Nat.choose_mul (n := n) (show k ≤ 2*k by omega)
  rw [show 2*k-k=k by omega] at h
  rw [← mul_pow,← mul_pow,Nat.centralBinom_eq_two_mul_choose]
  norm_cast
  rw [h]

lemma split_a {p n : ℕ} (hn : n < p) :
    a n = ∑ k ∈ range p,
      (n.choose (2*k) : ℤ)^2 * (k.centralBinom : ℤ)^2 * (-16 : ℤ)^k := by
  unfold a
  simp_rw [split_choose]
  refine sum_subset (range_mono hn) ?_
  intro k _ hk
  have ht := mt mem_range.mpr hk
  rw [Nat.choose_eq_zero_of_lt (by omega : n < 2*k)]
  norm_num

lemma col_eval {p : ℕ} (hp : p.Prime) (ho : p ≠ 2) {k : ℕ} (hk : k < p) :
    (-16 : R2 p)^k * (k.centralBinom : R2 p)^2 *
      (21*T p (2*k) + 2*(21*k+8)*S p (2*k)) =
    2*(21*k+8)*(k.centralBinom : R2 p)^3 + 21*(p : R2 p)*16^k*k.centralBinom := by
  by_cases h : 2*k < p
  · obtain ⟨hs,ht⟩ := evenST hp ho k h
    linear_combination 21*(↑k.centralBinom : R2 p)*ht +
      2*(21*(k : R2 p)+8)*(↑k.centralBinom : R2 p)^2*hs
  · have hdiv : p ∣ k.centralBinom := hp.dvd_choose hk (by omega) (by omega)
    obtain ⟨b,hb⟩ := hdiv
    rw [hb,Nat.cast_mul]
    linear_combination ((-16 : R2 p)^k*b^2*(21*T p (2*k)+2*(21*k+8)*S p (2*k)) -
      2*(21*k+8)*p*b^3 - 21*16^k*b) * pp p

lemma combine {p : ℕ} (hp : p.Prime) (ho : p ≠ 2) :
    (ans p : R2 p) = 2*(centralSum p : R2 p) + 21*(p : R2 p)*shortSum p := by
  unfold ans
  rw [Int.cast_sum]
  calc
    _ = ∑ n ∈ range p, ∑ k ∈ range p,
        ((-16 : R2 p)^k * (k.centralBinom : R2 p)^2) * ((42*n+37)*B p (2*k) n) := by
      apply sum_congr rfl
      intro n hn
      rw [split_a (mem_range.mp hn)]
      push_cast
      rw [mul_sum]
      apply sum_congr rfl
      intro k _
      unfold B
      ring
    _ = ∑ k ∈ range p, (-16 : R2 p)^k * (k.centralBinom : R2 p)^2 *
        (21*T p (2*k) + 2*(21*k+8)*S p (2*k)) := by
      rw [sum_comm]
      apply sum_congr rfl
      intro k _
      rw [← mul_sum]
      apply congrArg (fun x : R2 p => (-16 : R2 p)^k * (k.centralBinom : R2 p)^2 * x)
      rw [T,S,mul_sum,mul_sum,← sum_add_distrib]
      apply sum_congr rfl
      intro n _
      push_cast
      ring
    _ = _ := by
      rw [sum_congr rfl (fun _ hk => col_eval hp ho (mem_range.mp hk)),sum_add_distrib,
        centralSum,shortSum]
      push_cast
      rw [mul_sum,mul_sum]
      congr 1
      · apply sum_congr rfl
        intro k _
        ring
      · apply sum_congr rfl
        intro k _
        ring

lemma final (p : ℕ) (hp : p.Prime) :
    letI : Fact (Nat.Prime 7) := ⟨by decide⟩
    ans p ≡ (p : ℤ) * (21 * legendreSym 7 p + 16) [ZMOD (p : ℤ)^2] := by
  let _ : Fact (Nat.Prime 7) := ⟨by decide⟩
  by_cases h : p = 2
  · subst p
    have he : legendreSym 7 (↑(2:ℕ)) = 1 :=
      (legendreSym.eq_one_iff' 7 (by decide : ((2:ℕ) : ZMod 7) ≠ 0)).mpr
        ⟨3,by decide⟩
    rw [he]
    decide
  rw [← Nat.cast_pow, ← ZMod.intCast_eq_intCast_iff]
  rw [combine hp h,central_mod hp,short_mod hp h]
  push_cast
  ring

end SignedColumn

theorem Conjectures.Oeis.A179537Goal4 : (by
  classical
  exact
    let a (n : ℕ) : ℤ :=
      ∑ k ∈ Finset.range (n + 1), (n.choose k : ℤ) ^ 2 * ((n - k).choose k : ℤ) ^ 2 * (-16 : ℤ) ^ k
    ∀ p : ℕ, p.Prime → p ≠ 7 →
      letI : Fact (Nat.Prime 7) := ⟨by decide⟩
      (∑ k ∈ Finset.range p, ((42 * (k : ℤ) + 37) * (-1 : ℤ) ^ k * a k)) ≡
          (p : ℤ) * (21 * legendreSym 7 p + 16) [ZMOD (p : ℤ) ^ 2]) := by
  exact fun p hp _ => SignedColumn.final p hp
