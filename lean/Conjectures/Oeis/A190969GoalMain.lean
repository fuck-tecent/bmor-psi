import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import Mathlib.Data.Nat.Choose.Central
import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
/-!
Zhi-Wei Sun's conjecture, OEIS A190969, https://arxiv.org/abs/1211.1588.
For central binomial sums compare Zhi-Hong Sun, arXiv:1012.3898.
Previous formal work: wiseguy325 and miraleung,
https://github.com/google-deepmind/formal-conjectures/pull/8760 and
https://github.com/google-deepmind/formal-conjectures/pull/8868.

This independent proof shares the middle-coefficient calculation from
our A179537 formalization. It works uniformly, even at the ramified
prime 7: we average the two half-binomial rows in the square modulus,
then square a quadratic transformation to eliminate the error term.
The final step reads off a coordinate; no discriminant is inverted.
-/
namespace LucasCubic
open Finset
open Polynomial hiding map_add map_mul map_pow map_sum map_neg map_sub map_one map_natCast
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

section
variable {R : Type} [CommRing R]

def H (n : ℕ) (u v : R) : R :=
  ∑ k ∈ range (n+1), (n.choose k : R)^2 * u^k * v^(n-k)

def J (n : ℕ) (u v : R) : R :=
  ∑ k ∈ range (n+1), (n.choose k : R) * (n+k).choose k * u^k * v^(n-k)

lemma hsym (n : ℕ) (u v : R) : H n u v = H n v u := by
  unfold H
  rw [← sum_range_reflect (fun k => (n.choose k : R)^2 * u^k * v^(n-k))]
  apply sum_congr rfl
  intro k hk
  have hk' : k ≤ n := Nat.le_of_lt_succ (mem_range.mp hk)
  rw [Nat.add_sub_cancel,Nat.choose_symm hk',Nat.sub_sub_self hk']
  ring

lemma hscale (n : ℕ) (u v t : R) : H n (t*u) (t*v) = t^n * H n u v := by
  rw [H,H,mul_sum]
  apply sum_congr rfl
  intro k hk
  have hk' : k ≤ n := Nat.le_of_lt_succ (mem_range.mp hk)
  have e : t^n = t^k * t^(n-k) := (pow_mul_pow_sub _ hk').symm
  rw [e,mul_pow,mul_pow]
  ring

noncomputable def lin (a b : R) : R[X] := C a * X + C b

lemma lin_coeff (n k : ℕ) (a b : R) (hk : k ≤ n) :
    ((lin a b)^n).coeff k = (n.choose k : R) * a^k * b^(n-k) := by
  rw [lin,add_pow,finsetSum_coeff,sum_eq_single k]
  · rw [mul_pow,← Polynomial.C_pow,← Polynomial.C_pow,coeff_mul_natCast,
      coeff_mul_C,coeff_C_mul_X_pow,ite_eq_left rfl]
    ring
  · intro j _ hj
    rw [mul_pow,← Polynomial.C_pow,← Polynomial.C_pow,coeff_mul_natCast,
      coeff_mul_C,coeff_C_mul_X_pow,ite_eq_right hj.symm,zero_mul,zero_mul]
  · exact fun h => (h (mem_range.mpr (Nat.lt_succ_of_le hk))).elim

lemma mid (n : ℕ) (a b c d : R) :
    ((lin a b)^n * (lin c d)^n).coeff n = H n (a*d) (b*c) := by
  rw [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => ((lin a b)^n).coeff i * ((lin c d)^n).coeff j),H]
  apply sum_congr rfl
  intro k hk
  have hk' : k ≤ n := Nat.le_of_lt_succ (mem_range.mp hk)
  rw [lin_coeff _ _ _ _ hk',lin_coeff _ _ _ _ (Nat.sub_le n k),
    Nat.choose_symm hk',Nat.sub_sub_self hk',mul_pow,mul_pow]
  ring

lemma midJ (n : ℕ) (u v : R) : H n (u+v) u = J n u v := by
  have h := mid n (u+v) u 1 1
  rw [mul_one,mul_one] at h
  rw [← h, show lin (u+v) u = C u * (X + 1) + C v * X by
        rw [lin,map_add]; ring,
      show lin (1 : R) 1 = X+1 by simp [lin]]
  rw [add_pow _ _ n, sum_mul, finsetSum_coeff,J]
  apply sum_congr rfl
  intro k hk
  have hk' : k ≤ n := Nat.le_of_lt_succ (mem_range.mp hk)
  have he :
      (C u * (X+1))^k * (C v * X)^(n-k) * (n.choose k : R[X]) * (X+1)^n =
      C ((n.choose k : R)*u^k*v^(n-k)) * (X^(n-k) * (X+1)^(n+k)) := by
    rw [map_mul,map_mul,C_eq_natCast,Polynomial.C_pow,Polynomial.C_pow,
      pow_add,mul_pow,mul_pow]
    ring
  rw [he,coeff_C_mul,coeff_X_pow_mul',ite_eq_left (Nat.sub_le n k),
    Nat.sub_sub_self hk',coeff_X_add_one_pow]
  ring

lemma Jneg (n : ℕ) (t : R) : J n (-t) 1 = (-1)^n * J n (-(1-t)) 1 := by
  rw [← midJ,← midJ,hsym,← hscale]
  congr 1 <;> ring

noncomputable def diag (n : ℕ) (q : R[X][X]) : R := (q.coeff n).coeff n

lemma diag_sum {ι : Type} (s : Finset ι) (g : ι → R[X][X]) (n : ℕ) :
    diag n (∑ i ∈ s, g i) = ∑ i ∈ s, diag n (g i) := by
  unfold diag
  rw [finsetSum_coeff,finsetSum_coeff]

lemma diag_one (n k : ℕ) (g : R[X]) :
    diag n (C X ^ k * g.map C) = if n = k then g.coeff n else 0 := by
  rw [diag,← Polynomial.C_pow,coeff_C_mul,coeff_map,mul_comm,coeff_C_mul_X_pow]

noncomputable def stepY (A B : R[X]) := C (X : R[X]) * A.map C + B.map C

lemma diag_swap (n : ℕ) (A B E F : R[X]) :
    diag n (stepY A B ^ n * stepY E F ^ n) = (H n (A*F) (B*E)).coeff n := by
  rw [stepY,stepY,add_pow,add_pow,sum_mul_sum,diag_sum,H,finsetSum_coeff]
  apply sum_congr rfl
  intro i hi
  have hi' : i ≤ n := Nat.le_of_lt_succ (mem_range.mp hi)
  let M (j : ℕ) := A^i * B^(n-i) * (n.choose i : R[X]) *
      (E^j * F^(n-j) * (n.choose j : R[X]))
  have he (j : ℕ) :
      ((C X * A.map C)^i * (B.map C)^(n-i) * (n.choose i : R[X][X])) *
      ((C X * E.map C)^j * (F.map C)^(n-j) * (n.choose j : R[X][X])) =
      C X^(i+j) * (M j).map C := by
    simp only [M,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_natCast,pow_add,mul_pow]
    ring
  rw [diag_sum,sum_eq_single (n-i)]
  · rw [he, Nat.add_sub_of_le hi',diag_one,ite_eq_left rfl]
    apply congrArg (fun g : R[X] => g.coeff n)
    dsimp only [M]
    rw [Nat.choose_symm hi',Nat.sub_sub_self hi',mul_pow,mul_pow]
    ring
  · intro j _ hj
    rw [he,diag_one,ite_eq_right (by omega)]
  · intro h
    exact (h (mem_range.mpr (by omega))).elim

lemma hmap (n : ℕ) (a b : R) :
    H n (C a) (C b) = C (H n a b) := by
  simp only [H,map_sum,map_mul,map_pow,C_eq_natCast]

lemma diag_left (n : ℕ) (t : R) :
    let f := lin 1 (-t)
    let g := lin (-1) (t+1)
    diag n (stepY (C (t+1) * f) (C t * g) ^ n * stepY f g ^ n) =
      (J n t 1)^2 := by
  dsimp only
  rw [diag_swap]
  let f := lin 1 (-t)
  let g := lin (-1) (t+1)
  have h : H n (C (t+1) * f * g) (C t * g * f) = (f*g)^n * C (J n t 1) := by
    rw [show C (t+1)*f*g=f*g*C (t+1) by ring,
        show C t*g*f=f*g*C t by ring,hscale,hmap,midJ]
  change (H n (C (t+1)*f*g) (C t*g*f)).coeff n = _
  rw [h,coeff_mul_C,mul_pow]
  dsimp only [f,g]
  rw [mid,one_mul,neg_mul_neg,mul_one,midJ,sq]

lemma diag_right (n : ℕ) (t : R) :
    let f := lin 1 (-t)
    let g := lin (-1) (t+1)
    diag n (stepY (C (t+1) * f) (C t * g) ^ n * stepY f g ^ n) =
      (J n (-C (t*(t+1)) * (X-1)^2) X).coeff n := by
  let a : R[X] := C (t+1) * X - C t
  let b : R[X] := -C (t*(t+1)) * (X-1)
  let c : R[X] := X-1
  let d : R[X] := C (t+1) - C t * X
  let f := lin 1 (-t)
  let g := lin (-1) (t+1)
  have e1 : stepY (C (t+1) * f) (C t * g) = lin a b := by
    simp only [stepY, a,b,f,g,lin,Polynomial.map_mul,Polynomial.map_add,
      Polynomial.map_X,Polynomial.map_C,Polynomial.map_one,Polynomial.map_neg,map_add,map_mul,map_neg,
      map_sub,map_one]
    ring
  have e2 : stepY f g = lin c d := by
    simp only [stepY,c,d,f,g,lin,Polynomial.map_mul,Polynomial.map_add,
      Polynomial.map_X,Polynomial.map_C,Polynomial.map_one,Polynomial.map_neg,map_add,map_mul,map_neg,
      map_sub,map_one]
    ring
  have ha : a*d = b*c + X := by
    dsimp only [a,b,c,d]
    rw [map_mul,map_add,map_one]
    ring
  have hb : b*c = -C (t*(t+1)) * (X-1)^2 := by dsimp only [b,c]; ring
  change diag n (stepY (C (t+1) * f) (C t * g) ^ n * stepY f g ^ n) = _
  rw [e1,e2,diag,mid,ha,hb,midJ]

lemma square_J (n : ℕ) (t : R) :
    (J n t 1)^2 = ∑ k ∈ range (n+1),
      (n.choose k : R) * (n+k).choose k * k.centralBinom * (t*(t+1))^k := by
  rw [← diag_left,diag_right,J,finsetSum_coeff]
  apply sum_congr rfl
  intro k hk
  have hk' : k ≤ n := Nat.le_of_lt_succ (mem_range.mp hk)
  have hv : ((-C (t*(t+1)) * (X-1)^2)^k).coeff k =
      (t*(t+1))^k * k.centralBinom := by
    rw [show -C (t*(t+1)) = C (-(t*(t+1))) by rw [map_neg],
      show X - (1 : R[X]) = X + C (-1) by simp [sub_eq_add_neg],
      mul_pow,← Polynomial.C_pow,← pow_mul,coeff_C_mul,coeff_X_add_C_pow,
      show 2*k-k=k by omega,Nat.centralBinom_eq_two_mul_choose,neg_pow]
    rw [show (-1 : R)^k * (t*(t+1))^k * ((-1)^k * ((2*k).choose k : R)) =
      ((-1)*(-1))^k * (t*(t+1))^k * ((2*k).choose k : R) by rw [mul_pow (-1 : R)];ring]
    simp
  rw [coeff_mul_X_pow',ite_eq_left (Nat.sub_le n k),Nat.sub_sub_self hk',
    mul_assoc,coeff_natCast_mul,coeff_natCast_mul,hv]
  ring

end
lemma pp (p : ℕ) : (p : R2 p)^2 = 0 := by
  rw [← Nat.cast_pow]
  exact ZMod.natCast_self _

lemma unit {p n : ℕ} (hp : p.Prime) (hn : 0 < n) (hlt : n < p) :
    IsUnit (n : R2 p) :=
  (ZMod.isUnit_natCast_iff_not_dvd_pow hp (by decide : 0 < 2)).mpr
    (fun h => hlt.not_ge (Nat.le_of_dvd hn h))

lemma product_mod {p : ℕ} (hp : p.Prime) (ho : p ≠ 2) (k : ℕ) (hk : k < p) :
    (-16 : R2 p)^k * ((p/2).choose k) * (p/2+k).choose k = (k.centralBinom : R2 p)^2 := by
  let m := p/2
  have hpm : 2*m+1 = p := by
    have := hp.eq_two_or_odd.resolve_left ho
    dsimp only [m]
    omega
  have he (i : ℕ) :
      (-16:R2 p) * ((m:R2 p)-i)*(m+i+1) = (2*(2*(i:R2 p)+1))^2 := by
    have hz := pp p
    have h0 : (2*(m:R2 p) + 1)^2 = 0 := by
      have hl := congrArg (fun n : ℕ => (n : R2 p)) hpm
      push_cast at hl
      rw [hl,hz]
    linear_combination -4*h0
  change (-16 : R2 p)^k * (m.choose k) * (m+k).choose k = _
  induction k with
  | zero => simp
  | succ k ih =>
    have h1 := hsCol (R := R2 p) m k
    have h2 := congrArg (fun n : ℕ => (n : R2 p)) (Nat.add_one_mul_choose_eq (m+k) k)
    push_cast at h2
    have hu : IsUnit ((k : R2 p)+1) := by
      simpa using unit hp (by omega : 0 < k+1) hk
    apply (hu.pow 2).mul_left_cancel
    rw [← Nat.add_assoc,← mul_pow ((k:R2 p)+1),hsCentral]
    have hu' := ih (by omega)
    calc
      _ = (-16:R2 p)^k * (-16) * (((k:R2 p)+1) * m.choose (k+1)) *
            ((↑((m+k+1).choose (k+1)) : R2 p)*((k:R2 p)+1)) := by
          rw [pow_succ (-16:R2 p)]
          ring
      _ = (-16:R2 p)*((m:R2 p)-k)*(m+k+1) *
            ((-16:R2 p)^k * m.choose k * (m+k).choose k) := by
          rw [h1,← h2]
          ring
      _ = _ := by rw [he,hu',← mul_pow]


lemma two_unit {p : ℕ} (hp : p.Prime) (ho : p ≠ 2) : IsUnit (2 : R2 p) := by
  simpa using unit hp (by decide : 0 < 2) (hp.odd_iff.mp (hp.odd_of_ne_two ho))

section
variable {R : Type} [CommRing R]

lemma averaged {p n : ℕ} (hp : p.Prime) (ho : p ≠ 2) (hn : 2*n+1 = p)
    (φ : R2 p →+* R) (k : ℕ) (hk : k ≤ n) :
    (p : R) ∣ ((n.choose k : R) - (-1)^k * (n+k).choose k) ∧
    (-4:R)^k * ((n.choose k : R) + (-1)^k * (n+k).choose k) = 2 * k.centralBinom := by
  have hh := congrArg (fun j : ℕ => (j : R)) hn
  push_cast at hh
  have hz : (p:R)^2 = 0 := by simpa only [map_pow,map_natCast,map_zero] using congrArg φ (pp p)
  have hu2 : IsUnit (2:R) := by simpa only [map_ofNat] using (two_unit hp ho).map φ
  induction k with
  | zero => simp; ring
  | succ k ih =>
    obtain ⟨⟨y,hy⟩,hs⟩ := ih (by omega)
    have hu : IsUnit ((k:R)+1) := by
      simpa using (unit hp (by omega : 0 < k+1) (by omega)).map φ
    have ha : 2*((k:R)+1) * (n.choose (k+1) : R) =
        ((p:R)-(2*(k:R)+1)) * n.choose k := by
      linear_combination 2 * hsCol (R := R) n k + (n.choose k : R) * hh
    have hb : 2*((k:R)+1) * ((-1:R)^(k+1) * (n+k+1).choose (k+1)) =
        (-(p:R)-(2*(k:R)+1)) * ((-1:R)^k * (n+k).choose k) := by
      have ht := congrArg (fun j : ℕ => (j : R)) (Nat.add_one_mul_choose_eq (n+k) k)
      push_cast at ht
      rw [pow_succ (-1:R)]
      linear_combination 2*(-1:R)^k*ht - (-1:R)^k*((n+k).choose k : R)*hh
    rw [← Nat.add_assoc]
    constructor
    · apply (hu2.mul hu).dvd_mul_left.mp
      refine ⟨(n.choose k : R)+(-1)^k*(n+k).choose k-(2*(k:R)+1)*y, ?_⟩
      linear_combination ha - hb - (2*(k:R)+1)*hy
    · apply hu.mul_left_cancel
      rw [pow_succ (-4:R)]
      linear_combination -2*(-4:R)^k*(ha+hb) + 2*(2*(k:R)+1)*hs -
        2*hsCentral (R := R) k - 2*(-4:R)^k*p*hy - 2*(-4:R)^k*y*hz

lemma jsame {p n : ℕ} (hp : p.Prime) (ho : p ≠ 2) (hn : 2*n+1 = p)
    (φ : R2 p →+* R) (u : R) :
    (p : R) ∣ H n u 1 - J n (-u) 1 := by
  rw [H,J,← sum_sub_distrib]
  refine Finset.dvd_sum ?_
  intro k hk
  obtain ⟨y,hy⟩ := (averaged hp ho hn φ k (Nat.le_of_lt_succ (mem_range.mp hk))).1
  refine ⟨(n.choose k : R)*u^k*y, ?_⟩
  rw [one_pow,neg_pow]
  linear_combination (n.choose k : R)*u^k*hy

lemma landen_avg {p n : ℕ} (hp : p.Prime) (ho : p ≠ 2) (hn : 2*n+1 = p)
    (φ : R2 p →+* R) (d : R) :
    2 * H n ((1+d)^2) ((1-d)^2) =
      4^n * (J n (-(1-d^2)) 1 + H n (1-d^2) 1) := by
  have h := mid n 1 ((1-d)^2) 1 ((1+d)^2)
  rw [one_mul,mul_one] at h
  have e : lin 1 ((1-d)^2) * lin 1 ((1+d)^2) =
      (X + C (1-d^2))^2 + C (4*d^2) * X := by
    simp only [lin,map_pow,map_add,map_sub,map_mul,map_one,map_ofNat]
    ring
  have hj : J n (-(1-d^2)) 1 = H n (-(1-d^2)) (d^2) := by
    rw [← midJ,hsym]
    congr 1
    ring
  have hh : H n (1-d^2) 1 = J n (1-d^2) (d^2) := by
    rw [← midJ,hsym]
    congr 1
    ring
  rw [← h,← mul_pow,e,add_pow,finsetSum_coeff,mul_sum,hj,hh,H,J,← sum_add_distrib,mul_sum]
  apply sum_congr rfl
  intro k hk
  have hk' : k ≤ n := Nat.le_of_lt_succ (mem_range.mp hk)
  have he : ((X+C (1-d^2))^2)^k*(C (4*d^2)*X)^(n-k) =
      C ((4*d^2)^(n-k)) * ((X+C (1-d^2))^(2*k) * X^(n-k)) := by
    rw [Polynomial.C_pow,mul_pow (C (4*d^2)),pow_mul]
    ring
  rw [he,coeff_mul_natCast,coeff_C_mul,coeff_mul_X_pow',ite_eq_left (Nat.sub_le n k),
    Nat.sub_sub_self hk',coeff_X_add_C_pow,show 2*k-k=k by omega,
    ← Nat.centralBinom_eq_two_mul_choose]
  have h4 : (4 : R)^n = 4^k * 4^(n-k) := (pow_mul_pow_sub _ hk').symm
  have hs : (-1:R)^k*(-1)^k = 1 := by rw [← mul_pow,neg_mul_neg,one_mul,one_pow]
  have hp' := (averaged hp ho hn φ k hk').2
  rw [neg_pow] at hp'
  rw [h4,mul_pow,neg_pow]
  linear_combination 4^(n-k)*(d^2)^(n-k)*(1-d^2)^k*(n.choose k : R) *
    (-hp' + (4:R)^k*((n+k).choose k : R)*hs)

lemma balanced_square {p : ℕ} (hp : p.Prime) (ho : p ≠ 2) (φ : R2 p →+* R)
    (c a b : R) (he : 2*(c*a) = b+a) (hh : (p:R) ∣ a-b) :
    (c^2*a)^2 = b^2 := by
  have hu : IsUnit (2:R) := by simpa only [map_ofNat] using (two_unit hp ho).map φ
  have hz : (p:R)^2 = 0 := by simpa only [map_pow,map_natCast,map_zero] using congrArg φ (pp p)
  have hw : (p:R) ∣ (c-1)*a := by
    apply hu.dvd_mul_left.mp
    rw [show 2*((c-1)*a) = -(a-b) by linear_combination he]
    exact dvd_neg.mpr hh
  obtain ⟨y,hy⟩ := hw
  have hf : ((c-1)*a)^2 = 0 := by rw [hy,mul_pow,hz,zero_mul]
  linear_combination (c^2+2*c-1)*hf + (b+(2*c-1)*a)*he

lemma landen_root {p n : ℕ} (hp : p.Prime) (ho : p ≠ 2) (hn : 2*n+1 = p)
    (φ : R2 p →+* R) (d t : R) (hd : d^2 = 3*d-4) (ht : 4*t = (1-d)^2) :
    (J n (-(t^2)) 1)^2 = (J n (-(1-d^2)) 1)^2 := by
  have hu : IsUnit (4:R) := by
    simpa only [map_ofNat,show (2:R)^2 = 4 by norm_num] using ((two_unit hp ho).map φ).pow 2
  have dt : d*t = -1 := by
    apply hu.mul_left_cancel
    linear_combination d*ht + (d+1)*hd
  have da : (1+d)^2 = (1-d)^2 * (1-d^2) := by
    linear_combination (d^2+d)*hd
  have hl := landen_avg hp ho hn φ d
  have hs := hscale n (1-d^2) 1 ((1-d)^2)
  rw [mul_one] at hs
  rw [da,hs,← ht,mul_pow] at hl
  have hq : 2*(t^n*H n (1-d^2) 1) = J n (-(1-d^2)) 1 + H n (1-d^2) 1 := by
    apply (hu.pow n).mul_left_cancel
    linear_combination hl
  have hy : J n (-(t^2)) 1 = (-(t^2))^n*H n (1-d^2) 1 := by
    rw [← midJ,← hscale,mul_one]
    congr 1
    have hx := congrArg (fun z : R => z^2) dt
    linear_combination -hx
  rw [hy,mul_pow,← pow_mul,mul_comm n 2,pow_mul,show (-(t^2))^2=t^4 by ring,
    ← pow_mul,mul_comm 4 n,pow_mul]
  have hf := balanced_square hp ho φ _ _ _ hq (jsame hp ho hn φ (1-d^2))
  linear_combination hf

end

section
variable {R : Type} [CommRing R]

lemma power_factor {p : ℕ} (hp : p.Prime) (ho : p ≠ 2) (φ : R2 p →+* R)
    (d t : R) (hd : d^2 = 3*d-4) (ht : 4*t = (1-d)^2) (k : ℕ) :
    (1+d)^(4*k) * (-16)^k * φ (((-4096 : R2 p)^k)⁻¹) =
      (-(t^2) * (-(t^2)+1))^k := by
  have he : 16*t^2 = 1-d^2 := by
    rw [show 16*t^2 = (4*t)^2 by ring,ht]
    linear_combination (d^2-d)*hd
  have hx : (1+d)^4 * (-16) = -(t^2)*(-(t^2)+1) * φ (-4096) := by
    rw [map_neg,map_ofNat,
      show -(t^2)*(-(t^2)+1) * (-4096) = (-16)*((16*t^2)^2-16*(16*t^2)) by ring,he]
    linear_combination -64*(d+1)*hd
  have hu : IsUnit (-4096 : R2 p) := by
    rw [show (-4096 : R2 p) = -(2^12) by norm_num]
    exact ((two_unit hp ho).pow 12).neg
  rw [pow_mul,← mul_pow,hx,mul_pow,← map_pow,mul_assoc,← map_mul,
    ZMod.mul_inv_of_unit _ (hu.pow k),map_one,mul_one]

lemma clausen_sum {p : ℕ} (hp : p.Prime) (ho : p ≠ 2) (φ : R2 p →+* R)
    (d : R) (hd : d^2 = 3*d-4) :
    (∑ k ∈ range p, (1+d)^(4*k) * (k.centralBinom : R)^3 * φ (((-4096 : R2 p)^k)⁻¹)) =
      (J (p/2) (-(1-d^2)) 1)^2 := by
  have hn : 2*(p/2)+1=p := by
    have := Nat.two_mul_odd_div_two (hp.eq_two_or_odd.resolve_left ho)
    have := hp.pos
    omega
  have hu : IsUnit (4:R) := by
    simpa only [map_ofNat,show (2:R)^2 = 4 by norm_num] using ((two_unit hp ho).map φ).pow 2
  obtain ⟨t,ht⟩ := (hu.dvd : (4:R) ∣ (1-d)^2)
  rw [← landen_root hp ho hn φ d t hd ht.symm,square_J]
  calc
    _ = ∑ k ∈ range p, ((p/2).choose k : R) * (p/2+k).choose k * k.centralBinom *
        (-(t^2)*(-(t^2)+1))^k := by
      apply sum_congr rfl
      intro k hk
      have he : (-16:R)^k * (p/2).choose k * (p/2+k).choose k = (k.centralBinom : R)^2 := by
        simpa only [map_mul,map_pow,map_natCast,map_neg,map_ofNat] using
          congrArg φ (product_mod hp ho k (mem_range.mp hk))
      rw [← power_factor hp ho φ d t hd ht.symm k]
      linear_combination -(1+d)^(4*k) * (k.centralBinom : R) * φ (((-4096:R2 p)^k)⁻¹) * he
    _ = _ := by
      symm
      refine sum_subset (range_mono (by omega : p/2+1 ≤ p)) ?_
      intro k _ hk
      have he := mt mem_range.mpr hk
      rw [Nat.choose_eq_zero_of_lt (by omega : p/2 < k)]
      simp

lemma conjugates {p : ℕ} (hp : p.Prime) (ho : p ≠ 2) (φ : R2 p →+* R)
    (d e : R) (hd : d^2 = 3*d - 4) (he : e^2 = 3*e - 4) (hde : d+e=3) :
    (∑ k ∈ range p, (1+d)^(4*k) * (k.centralBinom : R)^3 * φ (((-4096 : R2 p)^k)⁻¹)) =
    (∑ k ∈ range p, (1+e)^(4*k) * (k.centralBinom : R)^3 * φ (((-4096 : R2 p)^k)⁻¹)) := by
  have ht : (1-e^2) = d^2 := by linear_combination -hd - he - 3*hde
  rw [clausen_sum hp ho φ d hd,clausen_sum hp ho φ e he,ht,Jneg _ (d^2),mul_pow,
    ← pow_mul,mul_comm (p/2) 2,pow_mul]
  simp

end

def lucas (n : ℕ) : ℤ × ℤ :=
  Nat.rec (motive := fun _ => ℤ × ℤ) ((0,1) : ℤ × ℤ) (fun _ v => (v.2,5*v.2-8*v.1)) n

lemma lucas_diff {R : Type} [CommRing R] (d e : R) (hd : d^2 = 3*d - 4)
    (he : e^2 = 3*e - 4) (n : ℕ) :
    (d-e) * ((lucas n).1 : R) = (1+d)^n - (1+e)^n ∧
    (d-e) * ((lucas n).2 : R) = (1+d)^(n+1) - (1+e)^(n+1) := by
  induction n with
  | zero => simp [lucas]
  | succ n ih =>
    refine ⟨ih.2, ?_⟩
    change (d-e) * ((5*(lucas n).2-8*(lucas n).1 : ℤ) : R) = _
    push_cast
    rw [pow_succ (1+d) (n+1),pow_succ (1+e) (n+1)]
    have hs := ih.2
    rw [pow_succ,pow_succ] at hs ⊢
    linear_combination 5*hs - 8*ih.1 - (1+d)^n*hd + (1+e)^n*he

lemma finished (p : ℕ) (hp : p.Prime) (ho : p ≠ 2) :
    (∑ k ∈ range p, ((lucas (4*k)).1 : R2 p) * ((2*k).choose k : R2 p)^3 *
      ((-4096 : R2 p)^k)⁻¹) = 0 := by
  let R := QuadraticAlgebra (R2 p) (-4) 3
  let φ : R2 p →+* R := algebraMap (R2 p) R
  let d : R := QuadraticAlgebra.omega
  let e : R := 3 - d
  have hd : d^2 = 3*d - 4 := by
    rw [sq,show d = QuadraticAlgebra.omega from rfl,
      QuadraticAlgebra.omega_mul_omega_eq_algebraMap]
    simp only [map_neg,map_ofNat]
    ring
  have he : e^2 = 3*e - 4 := by
    dsimp only [e]
    linear_combination hd
  let s : R2 p := ∑ k ∈ range p, ((lucas (4*k)).1 : R2 p) * ((2*k).choose k : R2 p)^3 *
      ((-4096 : R2 p)^k)⁻¹
  have hs : (d-e)*φ s = 0 := by
    refine Eq.trans ?_ (sub_eq_zero.mpr (conjugates hp ho φ d e hd he (by dsimp only [e]; ring)))
    dsimp only [s]
    rw [map_sum,mul_sum,← sum_sub_distrib]
    apply sum_congr rfl
    intro k _
    rw [map_mul,map_mul,map_intCast,map_pow,map_natCast,← Nat.centralBinom_eq_two_mul_choose]
    linear_combination (k.centralBinom : R)^3 * φ (((-4096 : R2 p)^k)⁻¹) *
      (lucas_diff d e hd he (4*k)).1
  have hv := congrArg QuadraticAlgebra.im hs
  change (0-(3-0))*0 + (1-(0-1))*s + 3*(1-(0-1))*0 = 0 at hv
  change s = 0
  apply (two_unit hp ho).mul_left_cancel
  linear_combination hv

end LucasCubic

theorem Conjectures.Oeis.A190969GoalMain : (by
  classical
  exact
    let a := fun n : ℕ => (Nat.rec (motive := fun _ => ℤ × ℤ) ((0,1) : ℤ × ℤ) (fun _ v => (v.2,5*v.2-8*v.1)) n).1
    let sMod (p m : ℕ) : ZMod (p ^ m) :=
      ∑ k ∈ Finset.range p,
        (a (4 * k) : ZMod (p ^ m)) * ((2 * k).choose k : ZMod (p ^ m)) ^ 3 *
          ((-4096 : ZMod (p ^ m)) ^ k)⁻¹
    ∀ p : ℕ, p.Prime → p ≠ 2 → sMod p 2 = 0) := by
  exact LucasCubic.finished
