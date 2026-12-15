import Conjectures.Erdos.Oai14Beal.NumericsPart01
import Conjectures.Erdos.Oai14Beal.CyclicPart01
import Conjectures.Erdos.Oai14Beal.EdwardsPart01
import Conjectures.Erdos.Oai14Beal.EisensteinPart01
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.RingTheory.Int.Basic
import Mathlib.RingTheory.UniqueFactorizationDomain.Multiplicity
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-
Adapted from OpenAI/math d8a83e95f2784780115951f4e26343f0de305676.
https://github.com/openai/math/tree/d8a83e95f2784780115951f4e26343f0de305676/lean
SPDX-License-Identifier: Apache-2.0
See LICENSE and https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach: port to v4.36.0, regroup sources, expand tactics and check certificates.
-/
open OAI.NumberTheory.Beal.Numerics

/- OAI/NumberTheory/Beal/TwoCubes/Sieve.lean -/
section
section
noncomputable section

namespace OAI.NumberTheory.Beal.TwoCubes.Sieve

open Pair

def pool (len : ℕ) (f : ℕ → ℕ) : ℕ :=
  unionBits (len / 32 + 1) fun i =>
    unionBits 32 fun j => f (j.add (Nat.mul 32 i))

structure Modulus where
  p : ℕ
  w : ℕ

namespace Modulus

variable (q : Modulus)

def valid : Bool := 1 ≤ q.p && (q.w^2 + q.w + 1) % q.p == 0

def target (n e t : ℕ) : ℕ :=
  (((q.p - 1) * 3^(e*(n-1))).mul (t.pow n)).mod q.p

def targets (n e : ℕ) : ℕ :=
  pool q.p fun t => Nat.shiftLeft 1 (q.target n e t)

def lhs (n e a b : ℕ) : ℕ :=
  let D := q.p - 1
  let r := 1 + 2*q.w
  let v := b.mul r
  let x := (a.add v).pow n
  let y := (a.add (D.mul v)).pow n
  ((r^e).mul (x.add ((D^e).mul y))).mod q.p

def mask (n e L m : ℕ) : ℕ :=
  let word := pool (min (L+1) q.p) fun k =>
    let bit := q.lhs n e (bif e == 0 then m else k) (bif e == 0 then k else m)
    let read := Nat.land 1 ((q.targets n e).shiftRight bit)
    read.shiftLeft k
  copies q.p (L / q.p + 1) (word &&& low q.p)

end Modulus

def checkRow (n e L : ℕ) (qs : List Modulus) (m : ℕ) : Bool :=
  L < m ||
    sift (fun q => q.mask n e L m) qs (low (L+1) ^^^ (1 <<< m)) == 0

def check (n L : ℕ) (qs : List Modulus) : Bool :=
  (4^n * 2^177 ≤ L^(2*n)) &&
  L < n^9 && L < 16^n && qs.all Modulus.valid &&
  [0,1].all fun e =>
    (List.range 9).all fun i =>
      (List.range 15).all fun d =>
        checkRow n e L qs (3^(e*(n-2)) * (n^i * (d+1)^n))

def params : ℕ → ℕ × List Modulus
  | 5 => (425855, [⟨31, 5⟩, ⟨61, 13⟩, ⟨151, 32⟩, ⟨181, 132⟩, ⟨211, 14⟩, ⟨241, 15⟩,
    ⟨271, 28⟩, ⟨331, 31⟩, ⟨421, 20⟩, ⟨541, 129⟩, ⟨571, 109⟩, ⟨601, 24⟩, ⟨631, 43⟩])
  | 7 => (12792, [⟨43, 6⟩, ⟨127, 19⟩, ⟨211, 14⟩, ⟨337, 208⟩, ⟨379, 51⟩, ⟨421, 20⟩, ⟨463, 21⟩])
  | 11 => (529, [⟨67, 37⟩, ⟨199, 106⟩, ⟨331, 31⟩, ⟨397, 34⟩, ⟨463, 21⟩])
  | 13 => (225, [⟨79, 55⟩, ⟨157, 12⟩, ⟨313, 214⟩, ⟨547, 40⟩, ⟨859, 598⟩])
  | 17 => (74, [⟨103, 56⟩, ⟨307, 17⟩, ⟨409, 53⟩, ⟨613, 65⟩])
  | 19 => (51, [⟨229, 134⟩, ⟨457, 323⟩, ⟨571, 109⟩, ⟨1483, 38⟩, ⟨1597, 222⟩])
  | 23 => (29, [⟨139, 96⟩, ⟨277, 160⟩, ⟨691, 437⟩])
  | 29 => (17, [⟨349, 226⟩, ⟨523, 60⟩, ⟨1567, 1031⟩])
  | 31 => (15, [⟨373, 88⟩, ⟨1117, 120⟩, ⟨1303, 95⟩])
  | 37 => (11, [⟨223, 39⟩, ⟨1777, 1147⟩])
  | 41 => (9, [⟨739, 418⟩, ⟨1231, 126⟩])
  | 43 => (9, [⟨1033, 195⟩, ⟨1291, 944⟩])
  | 47 => (8, [⟨283, 44⟩, ⟨1129, 741⟩])
  | 53 => (7, [⟨3181, 440⟩, ⟨3499, 156⟩])
  | 59 => (6, [⟨709, 481⟩, ⟨1063, 719⟩, ⟨2833, 1532⟩])
  | 61 => (6, [⟨367, 83⟩, ⟨733, 425⟩, ⟨1831, 1158⟩])
  | _ => (0, [])

def checks : Bool :=
  (List.range 64).all fun n =>
    !(decide (5 ≤ n ∧ n.Prime)) || check n (params n).1 (params n).2

set_option maxHeartbeats 100000000 in
theorem verified : checks = true := by decide +kernel

end OAI.NumberTheory.Beal.TwoCubes.Sieve

end
end
end

/- OAI/NumberTheory/Beal/TwoCubes/Data.lean -/
section
section

namespace OAI.NumberTheory.Beal.TwoCubes

open Eisenstein QuadraticAlgebra

structure Solution where
  n : ℕ
  e : ℕ
  α : Eisenstein
  s : ℤ
  prime : n.Prime
  five : 5 ≤ n
  case_e : e = 0 ∨ e = 1
  big : 7 ≤ α.norm
  coprime : IsCoprime α (star α)
  ne : s ≠ 0
  eqn : sqrtm3 ^ e * (α ^ n + (-1) ^ e * star (α ^ n)) =
    -(3 ^ (e * (n-1)) * (s : Eisenstein) ^ n)

namespace Solution

variable (S : Solution)

theorem odd : Odd S.n := S.prime.odd_of_ne_two (by have := S.five; omega)

def X : Eisenstein := S.α ^ S.n
def Z : Eisenstein := (-1) ^ S.e * star S.X
def Y : Eisenstein := S.X + S.Z

theorem equation : sqrtm3 ^ S.e * S.Y =
    -(3 ^ (S.e * (S.n-1)) * (S.s : Eisenstein) ^ S.n) := S.eqn

def A : ℤ := 2 * S.α.re - S.α.im

def B : ℤ := S.α.im

theorem polar : (S.A : Eisenstein) + S.B * sqrtm3 = 2 * S.α := by
  ext <;> simp [A, B, sqrtm3]; ring

theorem polar' : (S.A : Eisenstein) - S.B * sqrtm3 = 2 * star S.α := by
  ext <;> simp [A, B, sqrtm3] <;> ring

theorem circle : S.A ^ 2 + 3 * S.B ^ 2 = 4 * S.α.norm := by
  rw [A, B, norm_def]
  ring

theorem off_diag : S.A ≠ S.B := by
  intro h
  have eq : S.α.re = S.α.im := by unfold A B at h; omega
  have u := (coprime_coord S.coprime).isUnit_of_dvd (dvd_of_eq eq)
  have c := S.circle
  rw [h, B, ← eq] at c
  rcases Int.isUnit_iff.mp u with e|e <;>
    rw [e] at c <;> linarith only [S.big, c]

private theorem negated : ∃ T : Solution, T.A = -S.A := by
  refine ⟨{ S with
    α := -S.α
    s := -S.s
    big := by simpa using S.big
    coprime := by simpa using S.coprime.neg_left.neg_right
    ne := neg_ne_zero.mpr S.ne
    eqn := ?_
  }, ?_⟩
  · rw [S.odd.neg_pow, Int.cast_neg, S.odd.neg_pow, star_neg, mul_neg,
      ← neg_add, mul_neg, mul_neg, S.eqn]
  · simp [A]; ring

private theorem conjugate : ∃ T : Solution, T.A = S.A ∧ T.B = -S.B := by
  refine ⟨{ S with
    α := star S.α
    s := (-1)^S.e * S.s
    big := by simpa using S.big
    coprime := by simpa using S.coprime.symm
    ne := mul_ne_zero (pow_ne_zero _ (by decide)) S.ne
    eqn := ?_
  }, ?_, ?_⟩
  · have h := S.eqn
    rw [← star_pow, star_star]
    rcases S.case_e with e|e
    · simp only [e, pow_zero, one_mul] at h ⊢
      rwa [add_comm]
    · simp only [e, pow_one, neg_one_mul] at h ⊢
      rw [Int.cast_neg, S.odd.neg_pow, mul_neg]
      rw [← sub_eq_add_neg, ← neg_sub, mul_neg, sub_eq_add_neg, h]
  · simp [A]; ring
  · simp [B]

include S in
theorem normalized : ∃ T : Solution, 0 ≤ T.A ∧ 0 ≤ T.B := by
  obtain ⟨U,hu⟩ : ∃ U : Solution, 0 ≤ U.A := by
    obtain ⟨T,ht⟩ := S.negated
    by_cases h : 0 ≤ S.A
    · exact ⟨S,h⟩
    · exact ⟨T,by omega⟩
  obtain ⟨T,a,b⟩ := U.conjugate
  by_cases h : 0 ≤ U.B
  · exact ⟨U,hu,h⟩
  · exact ⟨T,by omega⟩

end Solution

variable {x y z s : ℤ} {n e : ℕ} {α : Eisenstein}

private theorem not_isUnit (d : SplitData x y z n e s α)
    (hn : 5 ≤ n) (hx : x ≠ 0) (hy : y ≠ 0) : α.norm ≠ 1 := by
  intro h
  have norm := d.norm_eq
  rw [h, one_pow, mul_one] at norm
  have le : (x+y)^2 ≤ 4 * 3^e := by rw [← norm]; nlinarith [sq_nonneg (x-y)]
  have eq := d.sum_eq
  have sp : 1 ≤ s := d.s_pos
  rcases (show e = 0 ∨ e = 1 by have := d.e_le; omega) with rfl|rfl
  · simp only [zero_mul, pow_zero, one_mul] at norm le eq
    have small : x+y < 3 := by nlinarith only [le]
    have one : s = 1 := by
      by_contra ne
      have large : (2:ℤ)^5 ≤ s^n := by
        calc
          _ ≤ s^5 := by gcongr; omega
          _ ≤ _ := by gcongr
      linarith only [eq, small, large]
    rw [one, one_pow] at eq
    apply mul_ne_zero hx hy
    linarith only [congrArg (· ^ 2) eq, norm]
  · simp only [pow_one, one_mul] at le eq
    have small : x+y < 4 := by nlinarith only [le]
    have large : (3:ℤ)^4 * 1^n ≤ 3^(n-1) * s^n := by gcongr <;> omega
    rw [one_pow] at large
    linarith only [eq, small, large]

private theorem seven (coord : IsCoprime α.re α.im)
    (three : IsCoprime α.norm 3) (ne : α.norm ≠ 1) : 7 ≤ α.norm := by
  rw [Int.isCoprime_iff_gcd_eq_one] at coord three
  by_contra! h
  rcases α with ⟨a,b⟩
  obtain ⟨al,au,bl,bu⟩ : -2 ≤ a ∧ a ≤ 2 ∧ -2 ≤ b ∧ b ≤ 2 := by
    simp only [norm_def] at h
    refine ⟨?_, ?_, ?_, ?_⟩ <;> nlinarith only [h, sq_nonneg (2*a-b), sq_nonneg (2*b-a)]
  interval_cases a <;> interval_cases b <;> revert h coord three ne <;> decide

theorem exists_solution (hp : n.Prime) (hn : 5 ≤ n)
    (hx : x ≠ 0) (hy : y ≠ 0) (hz : 0 < z)
    (hc : IsCoprime x y) (eq : x^3 + y^3 = z^n) : Nonempty Solution := by
  have nd : ¬3 ∣ n := fun h => by have := (Nat.dvd_prime hp).mp h; omega
  obtain ⟨e,s,α,d,spl⟩ :=
    Eisenstein.split nd (hp.odd_of_ne_two (by omega)) hc hz eq
  refine ⟨⟨n,e,α,s,hp,hn,by have := d.e_le; omega, ?_, d.coprime, d.s_pos.ne', ?_⟩⟩
  · exact seven (coprime_coord d.coprime) d.coprime_three (not_isUnit d hn hx hy)
  · have sum := congrArg (Int.cast (R := Eisenstein)) d.sum_eq
    push_cast at sum
    rw [← sum, mul_add, ← mul_assoc, ← mul_pow, mul_neg_one, ← sqrtm3_star,
      ← star_pow, ← star_mul', ← spl]
    ext <;> simp [sq]; ring

theorem lift_omega {R : Type*} [CommRing R] {w : R} (h : w^2 + w + 1 = 0) :
    ∃ f : Eisenstein →+* R, f ω = w := by
  have eq : w * w = (-1:ℤ) • (1:R) + (-1:ℤ) • w := by
    simp; linear_combination h
  exact ⟨(QuadraticAlgebra.lift ⟨w,eq⟩).toRingHom, by simp⟩

theorem expand {R : Type*} [CommRing R] (f : Eisenstein →+* R) (z : Eisenstein) :
    f z = z.re + z.im * f ω := by
  conv_lhs =>
    rw [show z = (z.re : Eisenstein) + (z.im : Eisenstein) * ω from by ext <;> simp]
  simp

namespace Solution

variable (S : Solution)

theorem prod : S.X * S.Z =
    (((-1) ^ S.e * S.α.norm ^ S.n : ℤ) : Eisenstein) := by
  rw [Z, mul_left_comm, ← cast_norm, X, map_pow]
  push_cast
  rfl

theorem q_pos : 0 < S.α.norm := by have := S.big; omega

theorem cop_XZ : IsCoprime S.X S.Z := by
  have : IsCoprime S.X (star S.X) := by
    rw [X, star_pow]
    exact S.coprime.pow
  rcases S.case_e with e|e
  · simpa [Z, e]
  · simpa [Z, e] using this.neg_right

end Solution
end OAI.NumberTheory.Beal.TwoCubes

end
end

/- OAI/NumberTheory/Beal/TwoCubes/Factor.lean -/
section
namespace OAI.NumberTheory.Beal.TwoCubes

open Eisenstein QuadraticAlgebra

namespace Solution

private lemma factor {R : Type*} [CommRing R] {x y : R} (c : IsCoprime x y) (n : ℕ) :
    ∃ g a b : R, (x - y) * g = x^n - y^n ∧ a * (x - y) + b * g = n := by
  let g := ∑ i ∈ Finset.range n, x ^ i * y ^ (n - 1 - i)
  have z : (n : R) ∈ Ideal.span {x-y, g} := by
    let f := Ideal.Quotient.mk (Ideal.span {x-y, g})
    have e : f x = f y := Ideal.Quotient.eq.mpr (Ideal.subset_span (by simp))
    have u := (c.map f).symm.isUnit_of_dvd (dvd_of_eq e.symm)
    have z : f g = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))
    unfold g at z
    rw [RingHom.map_geom_sum₂, e, geom_sum₂_self, (u.pow _).mul_left_eq_zero] at z
    exact Ideal.Quotient.eq_zero_iff_mem.mp (by rwa [map_natCast])
  obtain ⟨a,b,z⟩ := Ideal.mem_span_pair.mp z
  exact ⟨g,a,b,(Commute.all x y).mul_geom_sum₂ n,z⟩

private lemma shift {x f g a b n : ℤ} (c : IsCoprime x n)
    (id : a*f + b*g = n) (dvd : x ∣ f) : IsCoprime x g := by
  obtain ⟨r,h⟩ := dvd_mul_of_dvd_right dvd a
  rw [← id, h, add_comm] at c
  exact c.of_add_mul_left_right.of_mul_right_right

private lemma extract {D f g s a b : ℤ} {n : ℕ} (pn : Prime (n:ℤ)) (odd : Odd n)
    (dn : D ≠ 0) (c : IsCoprime D n) (ne : s ≠ 0) (dvd : D ∣ f)
    (eq : f*g = D^(n-1) * s^n) (id : a*f + b*g = n) :
    ∃ i : ℕ, ∃ d : ℤ, d ≠ 0 ∧ f = D^(n-1) * ((n:ℤ)^i * d^n) := by
  obtain ⟨k,rfl⟩ : D^(n-1) ∣ f :=
    (shift c id dvd).pow_left.dvd_of_dvd_mul_right ⟨_,eq⟩
  rw [mul_assoc] at eq
  have prod := mul_left_cancel₀ (pow_ne_zero _ dn) eq
  have nk : k ≠ 0 := left_ne_zero_of_mul (prod.symm ▸ pow_ne_zero _ ne)
  obtain ⟨i,l,nd,rfl⟩ := WfDvdMonoid.max_power_factor nk pn.irreducible
  have cp := (pn.coprime_iff_not_dvd.mpr nd).symm
  rw [mul_comm _ l, mul_assoc] at prod
  obtain ⟨d,rfl⟩ := Int.eq_pow_of_mul_eq_pow_odd_left
    (cp.pow_right.mul_right (shift cp id (dvd_mul_of_dvd_right (dvd_mul_left ..) _))) odd prod
  refine ⟨i,d,?_,rfl⟩
  rintro rfl
  exact nk (by rw [zero_pow odd.pos.ne', mul_zero])

private lemma project {r x y : Eisenstein} (c : IsCoprime x y) {n : ℕ}
    (hr : r.re = 1) {f z : ℤ} (ne : z ≠ 0)
    (hf : r * (x-y) = -(f : Eisenstein))
    (eq : r * (x^n - y^n) = -(z : Eisenstein)) :
    ∃ g a b : ℤ, f*g = z ∧ a*f + b*g = n := by
  obtain ⟨g,a,b,fact,id⟩ := factor c n
  rw [← fact, ← mul_assoc, hf, neg_mul, neg_inj] at eq
  have fg : f*g.re = z := by simpa using congrArg re eq
  have nf := left_ne_zero_of_mul (fg.symm ▸ ne)
  have im0 : f*g.im = 0 := by simpa using congrArg im eq
  have rat : g = (g.re : Eisenstein) := by
    ext <;> simp [(mul_eq_zero.mp im0).resolve_left nf]
  have up := congrArg (r * ·) id
  rw [mul_add, mul_left_comm, hf, mul_neg, ← mul_assoc r, rat] at up
  refine ⟨g.re, -a.re, (r*b).re, fg, ?_⟩
  rw [neg_mul]
  simpa [hr] using congrArg re up

theorem sparse (S : Solution) :
    ∃ i d : ℕ, 0 < d ∧
      (if S.e = 0 then S.A.natAbs else S.B.natAbs) =
        3^(S.e * (S.n-2)) * (S.n^i * d^S.n) := by
  let y := -((-1)^S.e * star S.α)
  have cxy : IsCoprime S.α y := by
    rcases S.case_e with e|e
    · simpa [y,e] using S.coprime.neg_right
    · simpa [y,e] using S.coprime
  let m := if S.e = 0 then -S.A else S.B
  have hf : sqrtm3^S.e * (S.α-y) = -((3^S.e * m : ℤ) : Eisenstein) := by
    rcases S.case_e with e|e <;>
      ext <;> simp [e, m, A, B, y, sqrtm3] <;> ring
  have eq : sqrtm3^S.e * (S.α^S.n - y^S.n) =
      -(((3^S.e)^(S.n-1) * S.s^S.n : ℤ) : Eisenstein) := by
    unfold y
    push_cast
    rw [S.odd.neg_pow, mul_pow, pow_right_comm, S.odd.neg_one_pow, ← star_pow, sub_neg_eq_add,
      ← pow_mul]
    exact S.eqn
  have hr : (sqrtm3^S.e).re = 1 := by
    rcases S.case_e with e|e <;> rw [e] <;> decide
  obtain ⟨g,a,b,fact,id⟩ := project cxy hr
    (mul_ne_zero (by positivity) (pow_ne_zero _ S.ne)) hf eq
  have pn : Prime (S.n : ℤ) := Int.prime_iff_natAbs_prime.mpr (by simpa using S.prime)
  have large := S.five
  have nd : ¬(S.n : ℤ) ∣ 3 := by
    exact_mod_cast show ¬ S.n ∣ 3 from fun h => by have := Nat.le_of_dvd (by decide) h; omega
  have dn : (3:ℤ)^S.e ≠ 0 := by positivity
  obtain ⟨i,d,pos,out⟩ :=
    extract pn S.odd dn (pn.coprime_iff_not_dvd.mpr nd).symm.pow_left S.ne
      (dvd_mul_right ..) fact id
  rw [show S.n-1 = S.n-2+1 by omega, pow_succ', mul_assoc, ← pow_mul] at out
  refine ⟨i,d.natAbs,by omega,?_⟩
  have := congrArg Int.natAbs (mul_left_cancel₀ dn out)
  by_cases h : S.e = 0 <;> simpa [m,h,Int.natAbs_mul,Int.natAbs_pow] using this

end Solution
end OAI.NumberTheory.Beal.TwoCubes

end

/- OAI/NumberTheory/Beal/TwoCubes/Finite.lean -/
section
namespace OAI.NumberTheory.Beal.TwoCubes

open Eisenstein QuadraticAlgebra

namespace Sieve

open Pair

private theorem pool_bit {i k len : ℕ} {f : ℕ → ℕ}
    (lt : i < len) (bit : (f i).testBit k) : (pool len f).testBit k := by
  apply unionBit (show i/32 < len/32+1 by omega)
  apply unionBit (show i % 32 < 32 by omega)
  change (f (i % 32 + 32*(i/32))).testBit k = true
  rwa [Nat.mod_add_div]

variable (S : Solution)

private theorem doubled :
    sqrtm3^S.e *
      (((S.A : Eisenstein) + S.B * sqrtm3)^S.n +
        (-1)^S.e * ((S.A : Eisenstein) - S.B * sqrtm3)^S.n) =
      (-1) * 3^(S.e*(S.n-1)) * (2 * S.s)^S.n := by
  rw [S.polar, S.polar', mul_pow, mul_pow, mul_left_comm ((-1)^S.e),
    ← mul_add, ← star_pow, mul_left_comm, S.eqn, mul_pow]
  ring

variable (q : Modulus)

private theorem residue (valid : q.valid) {a b t : ℕ}
    (ha : (a : ZMod q.p) = S.A) (hb : (b : ZMod q.p) = S.B)
    (ht : (t : ZMod q.p) = 2 * S.s) :
    q.lhs S.n S.e a b = q.target S.n S.e t := by
  simp only [Modulus.valid, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at valid
  have root : (q.w : ZMod q.p)^2 + q.w + 1 = 0 := by
    simpa using congrArg (Nat.cast (R := ZMod q.p)) valid.2
  obtain ⟨f,hf⟩ := lift_omega root
  have fr : f sqrtm3 = 1 + 2*q.w := by rw [expand f sqrtm3, hf]; simp [sqrtm3]
  let D := q.p - 1
  let r := 1 + 2*q.w
  have d : (D : ZMod q.p) = -1 := by simp [D, Nat.cast_sub valid.1]
  change (r^S.e * ((a + b*r)^S.n + D^S.e * (a + D*(b*r))^S.n)) % q.p =
    (D * 3^(S.e*(S.n-1)) * t^S.n) % q.p
  rw [← ZMod.val_natCast, ← ZMod.val_natCast]
  apply congrArg ZMod.val
  unfold r
  push_cast
  simpa [d, ha, hb, ht, fr, map_ofNat, sub_eq_add_neg] using congrArg f (doubled S)

private theorem pos (v : q.valid) : 0 < q.p :=
  of_decide_eq_true (Bool.and_eq_true_iff.mp v).1

private theorem target_bit (v : q.valid) {a b : ℕ}
    (ha : (a : ZMod q.p) = S.A) (hb : (b : ZMod q.p) = S.B) :
    (q.targets S.n S.e).testBit (q.lhs S.n S.e a b) := by
  have : NeZero q.p := ⟨(pos q v).ne'⟩
  rw [residue S q v ha hb (ZMod.natCast_zmod_val _)]
  apply pool_bit (ZMod.val_lt _)
  exact show (1 <<< _).testBit _ = true from by
    rw [Nat.one_shiftLeft]
    exact Nat.testBit_two_pow_self

private theorem inserted {n i k : ℕ} (h : n.testBit i) :
    ((1 &&& (n >>> i)) <<< k).testBit k := by
  simpa [Nat.testBit_shiftLeft, Nat.testBit_shiftRight] using h

private theorem copied {p k L w : ℕ} (hp : 0 < p) (le : k ≤ L)
    (bit : w.testBit (k % p)) :
    (copies p (L / p + 1) (w &&& low p)).testBit k := by
  have lt : k < p * (L/p+1) := by
    rw [mul_add, mul_one]
    have := Nat.mod_add_div L p
    have := Nat.mod_lt L hp
    omega
  rw [copies_bit hp _ lt, Nat.testBit_and, bit, testBit_low (Nat.mod_lt k hp)]
  · rfl
  · refine lt_of_le_of_lt Nat.and_le_right ?_
    rw [low_eq]
    exact Nat.sub_lt (by positivity) (by decide)

private def sparseCoord := if S.e = 0 then S.A.natAbs else S.B.natAbs
private def freeCoord := if S.e = 0 then S.B.natAbs else S.A.natAbs

variable (ha : 0 ≤ S.A) (hb : 0 ≤ S.B)
include ha hb

private theorem mask_bit (v : q.valid) {L : ℕ} (le : freeCoord S ≤ L) :
    (q.mask S.n S.e L (sparseCoord S)).testBit (freeCoord S) := by
  have hp := pos q v
  apply copied hp le
  apply pool_bit (show freeCoord S % q.p < min (L+1) q.p from
    lt_min (Nat.lt_succ_of_le ((Nat.mod_le ..).trans le)) (Nat.mod_lt _ hp))
  apply inserted
  apply target_bit S q v
  · have eq : (S.A.natAbs : ZMod q.p) = S.A := by
      rw [← Int.cast_natCast, Int.natAbs_of_nonneg ha]
    rcases S.case_e with e|e <;> simp [e,sparseCoord,freeCoord,eq]
  · have eq : (S.B.natAbs : ZMod q.p) = S.B := by
      rw [← Int.cast_natCast, Int.natAbs_of_nonneg hb]
    rcases S.case_e with e|e <;> simp [e,sparseCoord,freeCoord,eq]

private theorem reject {L : ℕ} (fle : freeCoord S ≤ L) (sle : sparseCoord S ≤ L)
    {qs : List Modulus} (valid : ∀ q ∈ qs, Modulus.valid q)
    (ok : checkRow S.n S.e L qs (sparseCoord S)) : False := by
  have ne : freeCoord S ≠ sparseCoord S := by
    have := S.off_diag
    unfold freeCoord sparseCoord
    split <;> omega
  have init : (low (L+1) ^^^ (1 <<< sparseCoord S)).testBit (freeCoord S) := by
    rw [Nat.testBit_xor, testBit_low (Nat.lt_succ_of_le fle),
      Nat.one_shiftLeft, Nat.testBit_two_pow]
    simp [ne.symm]
  have bit := sift_bit (fun q h => mask_bit S q ha hb (valid q h) fle) init
  simp only [checkRow, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at ok
  rw [ok.resolve_left (not_lt.mpr sle)] at bit
  simp at bit

variable (small : S.α.norm ^ S.n ≤ 2^177)
include small

private theorem bounds {L : ℕ} (large : 4^S.n * 2^177 ≤ L^(2*S.n)) :
    freeCoord S ≤ L ∧ sparseCoord S ≤ L := by
  have pn := S.prime.pos
  have norm : 4*S.α.norm ≤ (L:ℤ)^2 := by
    apply le_of_pow_le_pow_left₀ pn.ne' (by positivity)
    rw [mul_pow, ← pow_mul]
    exact (mul_le_mul_of_nonneg_left small (by positivity)).trans (by exact_mod_cast large)
  have a2 : S.A^2 ≤ 4*S.α.norm := by linarith only [S.circle, sq_nonneg S.B]
  have b2 : S.B^2 ≤ 4*S.α.norm := by
    linarith only [S.circle, sq_nonneg S.A, sq_nonneg S.B]
  have a := le_of_pow_le_pow_left₀ (by decide) (Int.natCast_nonneg L) (a2.trans norm)
  have b := le_of_pow_le_pow_left₀ (by decide) (Int.natCast_nonneg L) (b2.trans norm)
  unfold freeCoord sparseCoord
  split <;> omega

private theorem reject_check {L : ℕ} {qs : List Modulus} (ok : check S.n L qs) :
    False := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_range] at ok
  obtain ⟨⟨⟨⟨large, capi⟩, capd⟩, valid⟩, rows⟩ := ok
  obtain ⟨fle,sle⟩ := bounds S ha hb small large
  obtain ⟨i,d,pos,sparse⟩ := S.sparse
  change sparseCoord S = _ at sparse
  have pn := S.prime.pos
  have le : S.n^i * d^S.n ≤ L := by
    rw [sparse] at sle
    exact le_trans (Nat.le_mul_of_pos_left _ (by positivity)) sle
  have ile : i < 9 := by
    by_contra! ge
    apply capi.not_ge
    calc
      _ ≤ S.n^i := Nat.pow_le_pow_right pn ge
      _ ≤ _ := (Nat.le_mul_of_pos_right _ (pow_pos pos _)).trans le
  have dle : d < 16 := by
    by_contra! ge
    apply capd.not_ge
    calc
      _ ≤ d^S.n := Nat.pow_le_pow_left ge _
      _ ≤ _ := (Nat.le_mul_of_pos_left _ (pow_pos pn _)).trans le
  obtain ⟨d,rfl⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
  apply reject S ha hb fle sle valid
  rw [sparse]
  exact rows S.e (by simpa using S.case_e) i ile d (by omega)

theorem impossible : False := by
  have lt : S.n < 64 := by
    by_contra! ge
    have : (7:ℤ)^64 ≤ 2^177 :=
      (pow_le_pow_right₀ (by decide) ge).trans
        ((pow_le_pow_left₀ (by decide) S.big _).trans small)
    exact (by decide : ¬ (7:ℤ)^64 ≤ 2^177) this
  have ok := (List.all_eq_true.mp verified) S.n (List.mem_range.mpr lt)
  simp only [decide_eq_true (And.intro S.five S.prime), Bool.not_true, Bool.false_or] at ok
  exact reject_check S ha hb small ok

end Sieve
end OAI.NumberTheory.Beal.TwoCubes

end

/- OAI/NumberTheory/Beal/TwoCubes/Height.lean -/
section
noncomputable section

namespace OAI.NumberTheory.Beal.TwoCubes

open Eisenstein QuadraticAlgebra
open Cyclic Cyclic.Fiber Real

variable {K : Type*} [Field K]

private lemma root (f : Eisenstein →+* K) : Shape.hex.Root (f ω) := by
  simp [Shape.Root, Shape.e, ← map_pow, omega_sq]

private lemma switch (f g : Eisenstein →+* K) (ne : g ω ≠ f ω) (z : Eisenstein) :
    g z = f (star z) := by
  have e := ((root f).cases (root g)).resolve_left ne
  rw [expand g z, expand f (star z), e]
  simp [Shape.e]
  ring

private lemma options (f g : Eisenstein →+* K) :
    g = f ∨ ∀ z, g z = f (star z) := by
  by_cases eq : g ω = f ω
  · exact .inl (RingHom.ext fun z => by rw [expand g z, expand f z, eq])
  · exact .inr (switch f g eq)

namespace Solution

variable (S : Solution)

private def num (i : Bool) : Eisenstein := bif i then S.X else S.Z

private lemma star_num (i : Bool) : star (S.num i) = (-1)^S.e * S.num (!i) := by
  rcases S.case_e with e|e <;> cases i <;> simp [num, Z, e]

private lemma star_Y : star S.Y = (-1)^S.e * S.Y := by
  rw [Y, star_add, add_comm, mul_add]
  exact congrArg₂ _ (S.star_num false) (S.star_num true)

private lemma complement (i : Bool) : S.num i - S.Y = -S.num (!i) := by
  cases i <;> simp [num, Y]

private lemma numerator [CharZero K] (f : Eisenstein →+* K) (i : Bool) : f (S.num i) ≠ 0 := by
  have ne : f S.X * f S.Z ≠ 0 := by
    rw [← map_mul, S.prod, map_intCast]
    exact_mod_cast (mul_ne_zero (pow_ne_zero _ (by decide : (-1:ℤ) ≠ 0))
      (pow_ne_zero _ S.q_pos.ne'))
  cases i
  · exact right_ne_zero_of_mul ne
  · exact left_ne_zero_of_mul ne

private lemma family (f : Eisenstein →+* Qbar) :
    four.Family (fun i => f (S.num i)) (fun _ => f S.Y) := by
  refine ⟨S.numerator f, fun i => ?_, fun i => ?_, nofun, ?_⟩
  · suffices f (sqrtm3^S.e) * f S.Y ≠ 0 from right_ne_zero_of_mul this
    rw [← map_mul, S.equation]
    simp [map_ofNat,S.ne]
  · rw [Ne, ← sub_eq_zero, ← map_sub, S.complement, map_neg, neg_eq_zero]
    exact S.numerator f _
  · intro σ i
    rw [map_div₀, ← RingHom.comp_apply, ← RingHom.comp_apply]
    rcases options f (σ.comp f) with eq|sw
    · exact ⟨i,by rw [eq]⟩
    · refine ⟨!i,?_⟩
      rw [sw, sw, S.star_num, S.star_Y, map_mul, map_mul,
        mul_div_mul_left _ _ (by simp)]

private def height : ℝ := S.n * log S.α.norm / 2

private def overhead : ℝ := log (1 + √2)

private lemma arch_bound (f : Eisenstein →+* ℂ) (i : Bool) :
    four.arch (f (S.num i)) (f S.Y) ≤ overhead + S.height / 2 := by
  let x := ‖f S.X‖
  have xp : 0 < x := norm_pos_iff.mpr (S.numerator f true)
  have eq : ‖f S.Z‖ = x := by
    have sw := switch f ((starRingEnd ℂ).comp f) (root f).conj_ne S.X
    simp [Z, ← sw, x]
  have mag : ‖f (S.num i)‖ = x := by cases i; exact eq; rfl
  have prod : x * x = (S.α.norm : ℝ)^S.n := calc
    _ = ‖f S.X‖ * ‖f S.Z‖ := by rw [eq]
    _ = _ := by
      rw [← norm_mul, ← map_mul, S.prod, map_intCast]
      push_cast
      have qp : 0 ≤ (S.α.norm : ℝ) := by exact_mod_cast S.q_pos.le
      simp [abs_of_nonneg qp]
  have hx : S.height = log x := by
    rw [height, ← log_pow, ← prod, log_mul xp.ne' xp.ne']
    ring
  rw [arch, mag, show 2 / four.d = 1/2 from by norm_num [d_four], ← sqrt_eq_rpow,
    ← sqrt_eq_rpow, overhead, hx, ← log_sqrt xp.le, ← log_mul (by positivity) (by positivity)]
  apply log_le_log (by positivity)
  rw [add_mul, one_mul, ← sqrt_mul (by norm_num)]
  gcongr
  rw [Y, map_add, two_mul]
  exact (norm_add_le ..).trans_eq (by rw [eq])

section finite

open Shape

variable {p : ℕ} [Fact p.Prime] {a b : Eisenstein} {x y : ℝ}
  {f : Eisenstein →+* PadicAlgCl p}

private lemma basic (f : Eisenstein →+* PadicAlgCl p) (a : Eisenstein) :
    JBound (f a) 0 (-hex.vd p) := by
  have int (z : ℤ) : JBound (z : PadicAlgCl p) 0 (-hex.vd p) :=
    (JBound.intCast z).mono le_rfl (neg_nonpos.mpr (hex.vd_nonneg p))
  rw [expand f a]
  exact (int a.re).add (by simpa using (int a.im).mul (root f).jet.bound)

private lemma cop (c : IsCoprime a b)
    (ha : VExact p (f a) x) (hb : VExact p (f b) y) : min x y = 0 := by
  obtain ⟨u,v,eq⟩ := c
  have le := ((basic f u).val.mul ha.bound).add_min ((basic f v).val.mul hb.bound)
  rw [zero_add, zero_add, ← map_mul, ← map_mul, ← map_add, eq, map_one] at le
  exact le_antisymm (VExact.one.bound_iff.mp le) (le_min
    (ha.bound_iff.mp (basic f a).val)
    (hb.bound_iff.mp (basic f b).val))

private lemma unit_pays (ha : VExact p (f a) 0) :
    four.Pays (f a) 0 (hex.vd p) := by
  have jet := (basic f a).exact ha
  exact ⟨le_rfl, jet.mono (by linarith only [hex.vd_le p]), by simpa using jet⟩

private lemma pays (jet : JExact (f a) x (x-1)) (ok : x = 0 ∨ 1 ≤ hex.vd p + x/4) :
    four.Pays (f a) x (hex.vd p) := by
  rcases ok with rfl | le
  · exact unit_pays jet.val
  · refine ⟨jet.val.bound_iff.mp (basic f a).val, jet, jet.mono ?_⟩
    rw [d_four]
    gcongr

private lemma pays_split (c : IsCoprime a b) {v : ℝ}
    (prod : JExact (f a * f b) v (v-1)) (big : v = 0 ∨ 5 ≤ v)
    (ha : VExact p (f a) x) (hb : VExact p (f b) y) :
    four.Pays (f a) x (hex.vd p) ∧ (x = 0 ∨ 5 ≤ x) := by
  have min0 := cop c ha hb
  rcases le_total x y with le|le
  · obtain rfl := (min_eq_left le).symm.trans min0
    exact ⟨unit_pays ha, .inl rfl⟩
  obtain rfl := (min_eq_right le).symm.trans min0
  obtain rfl : v = x := by simpa using prod.val.unique (ha.mul hb)
  have jet := prod.div_loss (unit_pays hb).one
  rw [mul_div_cancel_right₀ _ hb.ne, sub_zero] at jet
  refine ⟨pays jet (big.imp_right ?_), big⟩
  intro ge; linarith only [ge, hex.vd_nonneg p]

private lemma order_big {k : ℕ} : (S.n : ℝ) * k = 0 ∨ 5 ≤ (S.n : ℝ) * k := by
  by_cases h : k = 0
  · simp [h]
  · right; exact_mod_cast S.five.trans (Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero h))

omit [Fact p.Prime] in
private lemma paid {k : ℕ}
    (hx : x = (S.e * (S.n-1) : ℕ) * (2 * hex.vd p) +
      (S.n : ℝ) * k - S.e * hex.vd p) :
    x = 0 ∨ 1 ≤ hex.vd p + x/4 := by
  have sn : (4:ℝ) ≤ (S.n-1 : ℕ) := by exact_mod_cast Nat.le_sub_one_of_lt S.five
  by_cases z : S.e = 0 ∨ hex.vd p = 0
  · have eq : x = (S.n : ℝ) * k := by rcases z with e|e <;> simp [hx, e]
    rw [eq]
    exact (S.order_big (k := k)).imp_right fun ge => by
      linarith only [ge, hex.vd_nonneg p]
  push Not at z
  have e := S.case_e.resolve_left z.1
  have vd : hex.vd p = 1/2 := by
    have ne := z.2
    simp only [Shape.vd, wild] at ne ⊢
    split <;> simp_all only [ite_false, zero_div, ne_eq, not_true_eq_false]
  right
  rw [hx, e, vd, one_mul, Nat.cast_one]
  linarith only [sn, show 0 ≤ (S.n : ℝ) * k from by positivity]

private lemma pays_Y (f : Eisenstein →+* PadicAlgCl p) :
    ∃ y, four.Pays (f S.Y) y (hex.vd p) := by
  have rho : JExact (f sqrtm3) (hex.vd p) (hex.vd p - 1) := by
    rw [show f sqrtm3 = hex.det (f ω) by
      rw [show sqrtm3 = ω + (ω + 1) from by decide]
      simp [det, vel, Shape.e]]
    exact (root f).jet_det
  have three := (rho.pow_loss 2).neg
  rw [← map_pow, sqrtm3_sq, map_neg, neg_neg, Nat.cast_ofNat] at three
  have d := rho.pow_loss S.e
  rw [← map_pow] at d
  have sjet := JExact.intCast (p := p) S.ne
  rw [← map_intCast f] at sjet
  have jet := ((three.pow_loss (S.e*(S.n-1))).mul_loss (sjet.pow_loss S.n)).neg.div_loss d
  rw [← map_pow, ← map_pow, ← map_mul, ← map_neg, ← S.equation, map_mul,
    mul_div_cancel_left₀ _ d.val.ne] at jet
  exact ⟨_, pays jet (S.paid rfl)⟩

private lemma finite_bound (f : Eisenstein →+* PadicAlgCl p) (j : ℝ) :
    ∃ u : Bool → ℝ,
      (∀ i, four.Input 5 j (f (S.num i)) (f S.Y) (u i)) ∧
      2 * (j * ((S.n : ℝ) * padicValInt p S.α.norm / 2) - hex.vd p) ≤ ∑ i, u i := by
  choose v hv using fun i => VExact.exists (p := p) (S.numerator f i)
  let w := (S.n : ℝ) * padicValInt p S.α.norm
  have prod : JExact (f S.X * f S.Z) w (w-1) := by
    have pos := (JExact.intCast (p := p) S.q_pos.ne').pow_loss S.n
    rw [← map_mul, S.prod, map_intCast]
    rcases S.case_e with e|e
    · simpa [e] using pos
    · simpa [e] using pos.neg
  have both (i : Bool) :
      four.Pays (f (S.num i)) (v i) (hex.vd p) ∧ (v i = 0 ∨ 5 ≤ v i) := by
    cases i
    · rw [mul_comm] at prod
      exact pays_split S.cop_XZ.symm prod S.order_big (hv false) (hv true)
    · exact pays_split S.cop_XZ prod S.order_big (hv true) (hv false)
  obtain ⟨y,pay⟩ := S.pays_Y f
  refine ⟨fun i => j * v (!i) - hex.vd p, ?_, ?_⟩
  · intro i
    refine .mk (both i).1 pay (cop ?_ (hv i) pay.one.val) ?_ (both (!i)).2
      (hex.vd_nonneg p) le_rfl
    · cases i
      · simpa [num,Y] using S.cop_XZ.symm.add_mul_left_right 1
      · rw [Y, add_comm]; simpa [num] using S.cop_XZ.add_mul_left_right 1
    · rw [← map_sub, S.complement, map_neg]
      exact (both (!i)).1.one.neg
  · have eq := prod.val.unique ((hv true).mul (hv false))
    unfold w at eq
    rw [Fintype.sum_bool, eq, Bool.not_true, Bool.not_false]
    exact le_of_eq (by ring)

end finite

open Shape

private lemma prime_sum (j : ℝ) :
    HasPrimeSum (fun p => j * ((S.n : ℝ) * padicValInt p.val S.α.norm / 2) - hex.vd p.val)
      (j * S.height - log 3 / 2) := by
  have qsum := HasPrimeSum.factorization S.α.norm.natAbs
  have eq : (S.α.norm.natAbs : ℝ) = S.α.norm := by
    rw [← Int.cast_natCast, Int.natAbs_of_nonneg S.q_pos.le]
  rw [eq] at qsum
  refine ((((qsum.const_mul S.n).div_const 2).const_mul j).sub
      (HasPrimeSum.three.div_const 2)).congr ?_
  intro p
  rw [Nat.factorization_def _ p.property]
  rfl

set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
private lemma valid : four.Valid 5 0.56758 := by
  constructor <;> simp [unitGain, Fiber.q, minM, Fiber.s, score, weightLog, same, cap]
  · exact (P.le (P.natCast 4) (P.natCast 5) rfl)
  · exact (P.le (P.sci 56758 true 5) (P.div (P.sub (P.natCast 5) P.one) (P.natCast 6) rfl) rfl)
  · exact (P.le (P.mul (P.natCast 2) (P.sci 56758 true 5)) (P.add (P.div (P.mul (P.natCast 2) (P.sub (P.mul (P.div (P.sqrt (P.natCast 21) ⟨⟨5809104830302066066028452100675,1267650600228229401496703205376⟩,⟨5809104830302066066028452100676,1267650600228229401496703205376⟩⟩ rfl) (P.sqrt (P.natCast 8) ⟨⟨3585457342386312954798844046557,1267650600228229401496703205376⟩,⟨3585457342386312954798844046558,1267650600228229401496703205376⟩⟩ rfl) rfl) (P.sqrt (P.mul (P.div (P.sub (P.natCast 5) P.one) (P.natCast 5) rfl) (P.sub (P.natCast 2) (P.div (P.sub (P.natCast 5) P.one) (P.natCast 5) rfl))) ⟨⟨1242038857076794785621745717070,1267650600228229401496703205376⟩,⟨1242038857076794785621745717071,1267650600228229401496703205376⟩⟩ rfl)) P.one)) (P.sub (P.div (P.natCast 21) (P.natCast 8) rfl) P.one) rfl) (P.div (P.mul (P.natCast 2) (P.sub (P.mul (P.mul (P.exp (P.div (P.neg (P.div (P.log (P.natCast 2) 72 95780971304118053647396689196894323976171195136475135 ⟨⟨818323753292969962226,1180591620717411303424⟩,⟨818323753292969962227,1180591620717411303424⟩⟩ rfl) (P.natCast 2) rfl)) (P.natCast 2) rfl) 72 5986310706507378352962293074805895248510699696029695 rfl) (P.div (P.sqrt (P.natCast 21) ⟨⟨5809104830302066066028452100675,1267650600228229401496703205376⟩,⟨5809104830302066066028452100676,1267650600228229401496703205376⟩⟩ rfl) (P.sqrt (P.natCast 8) ⟨⟨3585457342386312954798844046557,1267650600228229401496703205376⟩,⟨3585457342386312954798844046558,1267650600228229401496703205376⟩⟩ rfl) rfl)) (P.sqrt (P.mul (P.div (P.sub (P.natCast 5) P.one) (P.natCast 5) rfl) (P.sub (P.natCast 2) (P.div (P.sub (P.natCast 5) P.one) (P.natCast 5) rfl))) ⟨⟨1242038857076794785621745717070,1267650600228229401496703205376⟩,⟨1242038857076794785621745717071,1267650600228229401496703205376⟩⟩ rfl)) P.one)) (P.sub (P.div (P.natCast 21) (P.natCast 8) rfl) P.one) rfl)) rfl)

private lemma enough :
    overhead + four.expense 2 + log 3 / 2 ≤ 0.06758 * (177 * log 2 / 2) := by
  simp [overhead, expense, Fiber.s, delta, Shape.e, d_four, budget, Fiber.q, totalLoss]
  exact (P.le (P.add (P.add (P.log (P.add P.one (P.sqrt (P.natCast 2) ⟨⟨1792728671193156477399422023278,1267650600228229401496703205376⟩,⟨1792728671193156477399422023279,1267650600228229401496703205376⟩⟩ rfl)) 72 95780971304118053647396689196894323976171195136475135 ⟨⟨1040542271556920645686,1180591620717411303424⟩,⟨1040542271556920645687,1180591620717411303424⟩⟩ rfl) (P.add (P.add (P.log (P.sqrt (P.natCast 4) ⟨⟨2535301200456458802993406410752,1267650600228229401496703205376⟩,⟨2535301200456458802993406410752,1267650600228229401496703205376⟩⟩ rfl) 72 95780971304118053647396689196894323976171195136475135 ⟨⟨818323753292969962226,1180591620717411303424⟩,⟨818323753292969962227,1180591620717411303424⟩⟩ rfl) (P.max P.zero (P.add (P.log (P.mul (P.natCast 4) (P.natCast 2)) 72 1532495540865888858358347027150309183618739122183602175 ⟨⟨2454971259878909886678,1180591620717411303424⟩,⟨2454971259878909886680,1180591620717411303424⟩⟩ rfl) (P.sub (P.add (P.mul (P.natCast 2) (P.log (P.div (P.natCast 21) (P.natCast 8) rfl) 72 95780971304118053647396689196894323976171195136475135 ⟨⟨1139366419183509991055,1180591620717411303424⟩,⟨1139366419183509991056,1180591620717411303424⟩⟩ rfl)) (P.mul (P.natCast 2) (P.sub (P.mul (P.div (P.div (P.natCast 21) (P.natCast 8) rfl) (P.sub (P.div (P.natCast 21) (P.natCast 8) rfl) P.one) rfl) (P.log (P.div (P.natCast 21) (P.natCast 8) rfl) 72 95780971304118053647396689196894323976171195136475135 ⟨⟨1139366419183509991055,1180591620717411303424⟩,⟨1139366419183509991056,1180591620717411303424⟩⟩ rfl)) (P.log (P.sub (P.div (P.natCast 21) (P.natCast 8) rfl) P.one) 72 23945242826029513411849172299223580994042798784118783 ⟨⟨573186459104688517980,1180591620717411303424⟩,⟨573186459104688517981,1180591620717411303424⟩⟩ rfl)))) (P.sci 483 true 2))))) (P.log (P.natCast 2) 72 95780971304118053647396689196894323976171195136475135 ⟨⟨818323753292969962226,1180591620717411303424⟩,⟨818323753292969962227,1180591620717411303424⟩⟩ rfl))) (P.div (P.log (P.natCast 3) 72 95780971304118053647396689196894323976171195136475135 ⟨⟨1297012462418748136872,1180591620717411303424⟩,⟨1297012462418748136874,1180591620717411303424⟩⟩ rfl) (P.natCast 2) rfl)) (P.mul (P.sci 6758 true 5) (P.div (P.mul (P.natCast 177) (P.log (P.natCast 2) 72 95780971304118053647396689196894323976171195136475135 ⟨⟨818323753292969962226,1180591620717411303424⟩,⟨818323753292969962227,1180591620717411303424⟩⟩ rfl)) (P.natCast 2) rfl)) rfl)

private lemma small_height (global : Global Shape.Local) :
    S.height ≤ 177 * log 2 / 2 := by
  by_contra! ge
  have big : 9 ≤ overhead + S.height / 2 := by
    have : 9 ≤ overhead + (177 * log 2 / 2) / 2 := by unfold overhead; exact (P.le (P.natCast 9) (P.add (P.log (P.add P.one (P.sqrt (P.natCast 2) ⟨⟨1792728671193156477399422023278,1267650600228229401496703205376⟩,⟨1792728671193156477399422023279,1267650600228229401496703205376⟩⟩ rfl)) 72 95780971304118053647396689196894323976171195136475135 ⟨⟨1040542271556920645686,1180591620717411303424⟩,⟨1040542271556920645687,1180591620717411303424⟩⟩ rfl) (P.div (P.div (P.mul (P.natCast 177) (P.log (P.natCast 2) 72 95780971304118053647396689196894323976171195136475135 ⟨⟨818323753292969962226,1180591620717411303424⟩,⟨818323753292969962227,1180591620717411303424⟩⟩ rfl)) (P.natCast 2) rfl) (P.natCast 2) rfl)) rfl)
    linarith only [ge, this]
  obtain ⟨w,hw⟩ := hex.exists_root Qbar
  simp [Root, Shape.e] at hw
  obtain ⟨f,-⟩ := lift_omega hw
  have h := bound global valid (S.family f) (S.prime_sum _) big
    (fun σ i => S.arch_bound (σ.comp f) i)
    (fun p σ => by
      rw [Fintype.card_bool, Nat.cast_ofNat]
      exact S.finite_bound (σ.comp f) _)
  rw [Fintype.card_bool] at h
  linarith only [h, ge, enough]

theorem bound_norm (global : Global Shape.Local) :
    S.α.norm ^ S.n ≤ 2 ^ 177 := by
  have h := S.small_height global
  unfold height at h
  have qp : (0:ℝ) < S.α.norm := by exact_mod_cast S.q_pos
  have le : (S.α.norm : ℝ) ^ S.n ≤ 2 ^ 177 := by
    rw [← log_le_log_iff (by positivity) (by positivity), log_pow, log_pow]
    push_cast
    linarith only [h]
  exact_mod_cast le

end Solution
end OAI.NumberTheory.Beal.TwoCubes

end
end

/- OAI/NumberTheory/Beal/TwoCubes/Main.lean -/
section
namespace OAI.NumberTheory.Beal

open TwoCubes Cyclic

private theorem exclude (global : Global Shape.Local)
    {k : ℕ} (hp : k.Prime) (hk : 5 ≤ k)
    {x y z : ℤ} (hx : x ≠ 0) (hy : y ≠ 0) (hz : 0 < z)
    (hc : IsCoprime x y) (eq : x^3 + y^3 = z^k) : False := by
  obtain ⟨S⟩ := exists_solution hp hk hx hy hz hc eq
  obtain ⟨T,a,b⟩ := S.normalized
  exact Sieve.impossible T a b (T.bound_norm global)

theorem exclude33k (global : Global Shape.Local)
    ⦃k : ℕ⦄ (hp : k.Prime) (hk : 5 ≤ k) : Exclude 3 3 k := by
  intro a b c h
  have odd3 : Odd 3 := by decide
  have a0 : (a:ℤ) ≠ 0 := Int.ofNat_ne_zero.mpr (odd3.pow_pos_iff.mp h.a_pos).ne'
  have b0 : (b:ℤ) ≠ 0 := Int.ofNat_ne_zero.mpr (odd3.pow_pos_iff.mp h.b_pos).ne'
  have cp : 0 < (c:ℤ) := Nat.cast_pos.mpr
    ((hp.odd_of_ne_two (by omega)).pow_pos_iff.mp h.c_pos)
  have ab := h.ab
  rw [Nat.coprime_pow_left_iff odd3.pos, Nat.coprime_pow_right_iff odd3.pos] at ab
  rcases h.eqn with e | e | e
  · apply exclude global hp hk a0 (neg_ne_zero.mpr b0) cp ab.isCoprime.neg_right
    rw [odd3.neg_pow, ← sub_eq_add_neg, sub_eq_iff_eq_add']
    exact_mod_cast e
  · apply exclude global hp hk b0 (neg_ne_zero.mpr a0) cp ab.isCoprime.symm.neg_right
    rw [odd3.neg_pow, ← sub_eq_add_neg, sub_eq_iff_eq_add']
    exact_mod_cast e
  · exact exclude global hp hk a0 b0 cp ab.isCoprime (by exact_mod_cast e.symm)

end OAI.NumberTheory.Beal

end
