import Mathlib
import Conjectures.Goldbach.Ogp14Tight.Bridge

open scoped Classical
open Filter Topology Finset FiniteLevel SieveBalance SieveIndex IdealCount Artin
open OAI.NumberTheory.Transcendence Arith Local
open Artin.DivisionAux
noncomputable section
namespace Tight

lemma logs (e X : ℝ) (he : 0 < e) (hx : 1 ≤ X) :
    1 + Real.log (3*X) ≤ (4+1/e)*X^e := by
  have hx0 := zero_lt_one.trans_le hx
  rw [Real.log_mul (by norm_num) hx0.ne',add_mul,div_mul_eq_mul_div,one_mul]
  linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 3),
    Real.one_le_rpow hx he.le,Real.log_le_rpow_div hx0.le he]

variable {r : ℕ} {W : WeierstrassCurve ℤ} (P : Fin r → (Curve W).Point)
    [(Rational W).IsElliptic]

def orb (n : ℕ) [NeZero n] := Classical.choice (orbit_fields (space P n))
def coeff (n : ℕ) : ℝ := if h : n ≠ 0 then
    letI : NeZero n := ⟨h⟩
    ((orb P n).n:ℝ)/(n:ℝ)^r
  else 0

theorem estimate (e : ℝ) (he : 0 < e) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℝ in atTop, ∀ n : ℕ, 0 < n → (n:ℝ) ≤ 3*X →
      |total (tors P n) X - coeff P n * li X| ≤ C*X^e*X^((1:ℝ)/2)*(n:ℝ)^2 := by
  obtain ⟨K,hk,hd⟩ := discBound r (bad P)
  obtain ⟨C,hc,hu⟩ := count_degree_one Conjectures.Erdos.Ea14DegreeOneCount (e/2) (half_pos he)
  let B := 4 * ((bad P).card + 1 / Real.log 2) + K
  have hk' : 0 < K := by linarith
  have hb : 0 < B := by unfold B; positivity
  refine ⟨(C+1)*B*(4+1/(e/2)),by positivity,?_⟩
  filter_upwards [hu,eventually_ge_atTop (1:ℝ)] with X u hx
  intro n hn hnx
  let : NeZero n := ⟨hn.ne'⟩
  have hx0 := zero_lt_one.trans_le hx
  have hu' (p : Nat.Primes) (hp : p.val ∉ bad P ∪ n.primeFactors) :
      UnramifiedAt p (fun σ => (space P n).ρ σ = 1) := by
    obtain ⟨_,_,R,_⟩ := clean P p (fun h => hp (mem_union_left _ h))
    exact inertiaY P R (fun h => hp (mem_union_right _
      (Nat.mem_primeFactors.mpr ⟨p.property,h,hn.ne'⟩)))
  have hf (p : Nat.Primes) (hp : p.val ∉ bad P ∪ n.primeFactors) :
      (n:ℝ)^r * tors P n p.val = ∑ i, ones (nf ((orb P n).K i)) p.val := by
    rw [trace_eq P p (fun h => hp (mem_union_left _ h)) (fun h => hp (mem_union_right _
      (Nat.mem_primeFactors.mpr ⟨p.property,h,hn.ne'⟩)))]
    exact (orb P n).fixed p (hu' p hp)
  let A := (C+1)*X^(e/2)*X^((1:ℝ)/2)
  have ha : 1 ≤ A := one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (by linarith) (Real.one_le_rpow hx (by positivity)))
    (Real.one_le_rpow hx (by norm_num))
  have hh := fieldSum hn (space P n) (orb P n) (space_size P) (bad P) (tors P n)
    (tors_le P) hf K hk (fun i => hd n hn _ (degreeY P) hu' _ ((orb P n).contains i))
    X A ha (fun F => (u F).trans (by
      have hw := zero_le_one.trans (w1 F)
      unfold A
      gcongr; linarith))
  rw [coeff,dite_eq_left hn.ne']
  have hl := (add_le_add_right (Real.log_le_log (by positivity : 0 < (n:ℝ)) hnx) 1).trans
    (logs (e/2) X (half_pos he) hx)
  refine hh.trans ((mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hl (by positivity : 0 ≤ A*B)) (by positivity : 0 ≤ (n:ℝ)^2)).trans_eq ?_)
  rw [show X^e = X^(e/2)*X^(e/2) by rw [← Real.rpow_add hx0,add_halves]]
  unfold A
  ring

open ArithmeticFunction

def invert (a : ℕ → ℝ) (n : ℕ) :=
  ∑ x ∈ n.divisorsAntidiagonal, (moebius x.1 : ℝ) * a x.2

def zeta2 := ∑' d : ℕ, 1 / (d:ℝ)^2

lemma inv_bound {a b : ℕ → ℝ} {n : ℕ} (hn : 0 < n) {L C : ℝ} (hc : 0 ≤ C)
    (h : ∀ m, 0 < m → m ≤ n → |a m - b m * L| ≤ C * (m:ℝ)^2) :
    |invert a n - invert b n * L| ≤ zeta2 * C * (n:ℝ)^2 := by
  unfold invert
  rw [sum_mul,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs ..).trans ?_
  rw [Nat.sum_divisorsAntidiagonal (fun i d =>
    |(moebius i : ℝ)*a d - (moebius i : ℝ)*b d*L|)]
  have hs : Summable (fun d : ℕ => 1 / (d:ℝ)^2) := Real.summable_one_div_nat_pow.mpr (by decide)
  have hu := hs.sum_le_tsum n.divisors (fun d _ => by positivity)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hu hc) (by positivity : 0 ≤ (n:ℝ)^2))
  rw [sum_mul,sum_mul]
  apply sum_le_sum
  intro i hi
  have hd := Nat.dvd_of_mem_divisors hi
  have hi0 := Nat.pos_of_mem_divisors hi
  have hm := Nat.div_pos (Nat.le_of_dvd hn hd) hi0
  have hi' : 0 < (i:ℝ) := by exact_mod_cast hi0
  rw [mul_assoc,← mul_sub,abs_mul]
  have hμ : |(moebius i : ℝ)| ≤ 1 := by exact_mod_cast (abs_moebius_le_one (n := i))
  refine (mul_le_of_le_one_left (abs_nonneg _) hμ).trans ((h _ hm (Nat.div_le_self ..)).trans_eq ?_)
  rw [Nat.cast_div hd hi'.ne']
  field_simp

lemma exact_estimate (e : ℝ) (he : 0 < e) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℝ in atTop, ∀ n : ℕ, 0 < n → (n:ℝ) ≤ 3*X →
      |total (fun p => mass P p n) X - invert (coeff P) n * li X| ≤
        C*X^e*X^((1:ℝ)/2)*(n:ℝ)^2 := by
  obtain ⟨C,hc,hu⟩ := estimate P e he
  have hz : 0 ≤ zeta2 := tsum_nonneg fun _ => by positivity
  refine ⟨(zeta2+1)*C,by positivity,?_⟩
  filter_upwards [hu,eventually_ge_atTop (1:ℝ)] with X h hx
  intro n hn hnx
  have hx0 := zero_lt_one.trans_le hx
  have hsum : ∀ m > 0, ∑ i ∈ Nat.divisors m, total (fun p => mass P p i) X =
      total (tors P m) X := by
    intro m _
    unfold total tors
    rw [sum_comm]
  rw [← sum_eq_iff_sum_mul_moebius_eq.mp hsum n hn]
  have ht := inv_bound (a := fun d => total (tors P d) X) (b := coeff P) (L := li X)
    hn (C := C*X^e*X^((1:ℝ)/2)) (by positivity)
    (fun m hm hmn => h m hm ((Nat.cast_le.mpr hmn).trans hnx))
  refine ht.trans ?_
  rw [← mul_assoc,← mul_assoc]
  gcongr
  linarith
