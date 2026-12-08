import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic

/-!
CLEAN-ROOM PROOF COMPONENT FOR ERDOS PROBLEM 374 (STEPANOV BOUND AND GALLAGHER LARGER SIEVE).

ATTRIBUTION (CC BY 4.0):
MATHEMATICAL FRAMEWORK ADAPTED FROM FEDIR YUDIN,
SQUARE PRODUCTS OF FACTORIALS AND A CONJECTURE OF ERDOS AND GRAHAM,
ARXIV:2610.01899V1 (SUBMITTED 1 OCT 2026),
LICENSED UNDER CREATIVE COMMONS ATTRIBUTION 4.0 INTERNATIONAL (CC BY 4.0),
HTTPS://CREATIVECOMMONS.ORG/LICENSES/BY/4.0/ .
THE CHARACTER-SUM ESTIMATE IS REPLACED HERE BY AN ELEMENTARY MOD-Q STEPANOV
POLYNOMIAL METHOD USING ORDINARY DERIVATIVES AND PIGEONHOLE COUNTING.
-/

namespace Conjectures.Erdos.P374Aux

open Polynomial Finset
open scoped BigOperators

private lemma nat_prod_primes_dvd {Q : Finset ℕ} {d : ℕ}
    (hQ : ∀ q ∈ Q, q.Prime) (hd : ∀ q ∈ Q, q ∣ d) : Q.prod id ∣ d := by
  classical
  induction Q using Finset.induction_on with
  | empty => simp
  | insert q s hqs ih =>
    rw [Finset.prod_insert hqs, id_eq]
    have hqp := hQ q (Finset.mem_insert_self q s)
    have hcop : Nat.Coprime q (s.prod id) := by
      refine Nat.Coprime.prod_right fun r hr => ?_
      have hrp := hQ r (Finset.mem_insert_of_mem hr)
      exact (Nat.coprime_primes hqp hrp).2 (fun h => hqs (h ▸ hr))
    exact hcop.mul_dvd_of_dvd_of_dvd (hd q (Finset.mem_insert_self q s))
      (ih (fun r hr => hQ r (Finset.mem_insert_of_mem hr))
          (fun r hr => hd r (Finset.mem_insert_of_mem hr)))

private lemma prime_dvd_factorial_le {p n : ℕ} (hp : p.Prime) : p ∣ n.factorial → p ≤ n := by
  induction n with
  | zero => intro h; have := Nat.le_of_dvd one_pos h; linarith [hp.two_le]
  | succ k ih =>
    intro h
    rw [Nat.factorial_succ] at h
    rcases hp.dvd_mul.mp h with h1 | h2
    · exact Nat.le_of_dvd (Nat.succ_pos k) h1
    · exact (ih h2).trans (Nat.le_succ k)

private lemma finset_sum_coeff' {ι R : Type*} [Semiring R] (s : Finset ι) (g : ι → R[X]) (m : ℕ) :
    (∑ i ∈ s, g i).coeff m = ∑ i ∈ s, (g i).coeff m := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Polynomial.coeff_add, ih]

section Gallagher

/-- Gallagher larger sieve inequality proved via Cauchy-Schwarz on residue classes. -/
theorem gallagher_larger_sieve (S P : Finset ℕ) {X : ℝ} (hX : 1 ≤ X)
    (hS : ∀ x ∈ S, ∀ y ∈ S, (Int.natAbs ((x : ℤ) - (y : ℤ)) : ℝ) ≤ X)
    (hP : ∀ q ∈ P, q.Prime)
    (ρ : ℕ → ℝ) (hρ_pos : ∀ q ∈ P, 0 < ρ q)
    (hρ_bound : ∀ q ∈ P, ((S.image (fun m : ℕ => (m : ZMod q))).card : ℝ) ≤ ρ q) :
    (S.card : ℝ) * ((∑ q ∈ P, Real.log (q : ℝ) / ρ q) - Real.log X) ≤
      ∑ q ∈ P, Real.log (q : ℝ) := by
  classical
  have hlogq_nn : ∀ q ∈ P, 0 ≤ Real.log (q : ℝ) := fun q hq =>
    Real.log_nonneg (by exact_mod_cast (hP q hq).one_lt.le)
  by_cases hSempty : S.card = 0
  · simp only [hSempty, Nat.cast_zero, zero_mul]
    exact Finset.sum_nonneg hlogq_nn
  have hSpos_nat : 0 < S.card := Nat.pos_of_ne_zero hSempty
  have hSpos : (0 : ℝ) < (S.card : ℝ) := by exact_mod_cast hSpos_nat
  let pairCnt (q : ℕ) : ℝ :=
    ∑ x ∈ S, ∑ y ∈ S, if (x : ZMod q) = (y : ZMod q) then (1 : ℝ) else 0
  let T : ℝ := ∑ q ∈ P, Real.log (q : ℝ) * pairCnt q
  have hlower : (S.card : ℝ) ^ 2 * ∑ q ∈ P, Real.log (q : ℝ) / ρ q ≤ T := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro q hq
    let Rq := S.image (fun m : ℕ => (m : ZMod q))
    let cnt (r : ZMod q) : ℝ := ((S.filter (fun m : ℕ => (m : ZMod q) = r)).card : ℝ)
    have hdisj : Set.PairwiseDisjoint (Rq : Set (ZMod q))
        (fun r => S.filter (fun m : ℕ => (m : ZMod q) = r)) := by
      intro r₁ _ r₂ _ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro m hm₁ hm₂
      exact hne ((Finset.mem_filter.mp hm₁).2.symm.trans (Finset.mem_filter.mp hm₂).2)
    have hpart : S = Rq.biUnion (fun r => S.filter (fun m : ℕ => (m : ZMod q) = r)) := by
      ext m
      simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_image, Rq]
      exact ⟨fun hm => ⟨(m : ZMod q), ⟨m, hm, rfl⟩, hm, rfl⟩, fun ⟨_, _, hm, _⟩ => hm⟩
    have hsum_cnt : ∑ r ∈ Rq, cnt r = (S.card : ℝ) := by
      have hnat : ∑ r ∈ Rq, (S.filter (fun m : ℕ => (m : ZMod q) = r)).card = S.card := by
        rw [← Finset.card_biUnion hdisj, ← hpart]
      dsimp only [cnt]
      exact_mod_cast hnat
    have hpair_eq : pairCnt q = ∑ r ∈ Rq, cnt r ^ 2 := by
      have hnat : (∑ x ∈ S, ∑ y ∈ S, if (x : ZMod q) = (y : ZMod q) then (1 : ℕ) else 0) =
          ∑ r ∈ Rq, (S.filter (fun m : ℕ => (m : ZMod q) = r)).card ^ 2 := by
        have h1 : ∀ x ∈ S, (∑ y ∈ S, if (x : ZMod q) = (y : ZMod q) then (1 : ℕ) else 0) =
            (S.filter (fun y : ℕ => (y : ZMod q) = (x : ZMod q))).card := by
          intro x _
          rw [Finset.card_filter]
          apply Finset.sum_congr rfl
          intro y _
          simp only [eq_comm]
        rw [Finset.sum_congr rfl h1]
        rw [Finset.sum_congr hpart (fun _ _ => rfl), Finset.sum_biUnion hdisj]
        apply Finset.sum_congr rfl
        intro r _
        calc ∑ x ∈ S.filter (fun m : ℕ => (m : ZMod q) = r),
                (S.filter (fun y : ℕ => (y : ZMod q) = (x : ZMod q))).card
            = ∑ _x ∈ S.filter (fun m : ℕ => (m : ZMod q) = r),
                (S.filter (fun y : ℕ => (y : ZMod q) = r)).card := by
              apply Finset.sum_congr rfl
              intro x hx
              rw [(Finset.mem_filter.mp hx).2]
          _ = (S.filter (fun m : ℕ => (m : ZMod q) = r)).card ^ 2 := by
              rw [Finset.sum_const, smul_eq_mul, sq]
      have hcast : ((∑ x ∈ S, ∑ y ∈ S, if (x : ZMod q) = (y : ZMod q) then (1 : ℕ) else 0 : ℕ) : ℝ) =
          ∑ r ∈ Rq, cnt r ^ 2 := by
        rw [hnat]
        push_cast [cnt]
        rfl
      rw [← hcast]
      dsimp only [pairCnt]
      push_cast
      apply Finset.sum_congr rfl
      intro x _
      apply Finset.sum_congr rfl
      intro y _
      split_ifs <;> simp
    have hcs : (S.card : ℝ) ^ 2 ≤ (Rq.card : ℝ) * pairCnt q := by
      rw [← hsum_cnt, hpair_eq]
      exact sq_sum_le_card_mul_sum_sq
    have hpair_nn : 0 ≤ pairCnt q := by
      rw [hpair_eq]
      exact Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hcs2 : (S.card : ℝ) ^ 2 ≤ ρ q * pairCnt q :=
      hcs.trans (mul_le_mul_of_nonneg_right (hρ_bound q hq) hpair_nn)
    have hdiv : (S.card : ℝ) ^ 2 / ρ q ≤ pairCnt q :=
      (div_le_iff₀ (hρ_pos q hq)).2 (by linarith)
    calc (S.card : ℝ) ^ 2 * (Real.log (q : ℝ) / ρ q)
        = Real.log (q : ℝ) * ((S.card : ℝ) ^ 2 / ρ q) := by ring
      _ ≤ Real.log (q : ℝ) * pairCnt q :=
          mul_le_mul_of_nonneg_left hdiv (hlogq_nn q hq)
  have hupper : T ≤ (S.card : ℝ) * (∑ q ∈ P, Real.log (q : ℝ)) + (S.card : ℝ) ^ 2 * Real.log X := by
    have hswap : T = ∑ x ∈ S, ∑ y ∈ S,
        ∑ q ∈ P, if (x : ZMod q) = (y : ZMod q) then Real.log (q : ℝ) else 0 := by
      dsimp only [T, pairCnt]
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro x _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro y _
      apply Finset.sum_congr rfl
      intro q _
      split_ifs <;> ring
    rw [hswap]
    have hinner : ∀ x ∈ S, ∀ y ∈ S,
        (∑ q ∈ P, if (x : ZMod q) = (y : ZMod q) then Real.log (q : ℝ) else 0) ≤
          (if x = y then ∑ q ∈ P, Real.log (q : ℝ) else Real.log X) := by
      intro x hx y hy
      by_cases hxy : x = y
      · simp only [hxy, ↓reduceIte, le_rfl]
      · simp only [hxy, ↓reduceIte]
        rw [← Finset.sum_filter]
        let Q := P.filter (fun q => (x : ZMod q) = (y : ZMod q))
        let d : ℕ := Int.natAbs ((x : ℤ) - (y : ℤ))
        have hd_pos : 0 < d := by
          dsimp only [d]
          exact Int.natAbs_pos.mpr (sub_ne_zero.mpr (by exact_mod_cast hxy))
        have hdvd_each : ∀ q ∈ Q, q ∣ d := by
          intro q hq
          have hmem := Finset.mem_filter.mp hq
          have hsub0 : (((x : ℤ) - (y : ℤ) : ℤ) : ZMod q) = 0 := by
            push_cast
            exact sub_eq_zero.mpr hmem.2
          have hzdvd : (q : ℤ) ∣ ((x : ℤ) - (y : ℤ)) :=
            (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hsub0
          exact Int.natCast_dvd.mp hzdvd
        have hprod_dvd : Q.prod id ∣ d :=
          nat_prod_primes_dvd (fun q hq => hP q (Finset.mem_filter.mp hq).1) hdvd_each
        have hprod_le : ((Q.prod id : ℕ) : ℝ) ≤ (d : ℝ) := by
          exact_mod_cast Nat.le_of_dvd hd_pos hprod_dvd
        have hprod_pos : ∀ q ∈ Q, (q : ℝ) ≠ 0 := fun q hq => by
          exact_mod_cast (hP q (Finset.mem_filter.mp hq).1).ne_zero
        have hsum_log : ∑ q ∈ Q, Real.log (q : ℝ) = Real.log ((Q.prod id : ℕ) : ℝ) := by
          rw [Nat.cast_prod, Real.log_prod (fun q hq => by simpa only [id_eq] using hprod_pos q hq)]
          simp only [id_eq]
        rw [hsum_log]
        have hqp : (0 : ℝ) < ((Q.prod id : ℕ) : ℝ) := by
          exact_mod_cast Finset.prod_pos (fun q hq => (hP q (Finset.mem_filter.mp hq).1).pos)
        exact (Real.log_le_log hqp hprod_le).trans
          (Real.log_le_log (by exact_mod_cast hd_pos) (hS x hx y hy))
    have hlogX_nn : 0 ≤ Real.log X := Real.log_nonneg hX
    calc ∑ x ∈ S, ∑ y ∈ S, ∑ q ∈ P,
            (if (x : ZMod q) = (y : ZMod q) then Real.log (q : ℝ) else 0)
        ≤ ∑ x ∈ S, ∑ y ∈ S, (if x = y then ∑ q ∈ P, Real.log (q : ℝ) else Real.log X) :=
          Finset.sum_le_sum fun x hx => Finset.sum_le_sum fun y hy => hinner x hx y hy
      _ ≤ ∑ x ∈ S, ((∑ q ∈ P, Real.log (q : ℝ)) + (S.card : ℝ) * Real.log X) := by
          apply Finset.sum_le_sum
          intro x hx
          have hsplit : (∑ y ∈ S, if x = y then ∑ q ∈ P, Real.log (q : ℝ) else Real.log X) ≤
              (∑ y ∈ S, if x = y then ∑ q ∈ P, Real.log (q : ℝ) else 0) +
              (∑ _y ∈ S, Real.log X) := by
            rw [← Finset.sum_add_distrib]
            apply Finset.sum_le_sum
            intro y _
            split_ifs <;> linarith
          calc _ ≤ _ := hsplit
            _ = (∑ q ∈ P, Real.log (q : ℝ)) + (S.card : ℝ) * Real.log X := by
                simp only [Finset.sum_ite_eq, hx, ↓reduceIte, Finset.sum_const, nsmul_eq_mul]
      _ = (S.card : ℝ) * (∑ q ∈ P, Real.log (q : ℝ)) + (S.card : ℝ) ^ 2 * Real.log X := by
          rw [Finset.sum_const, nsmul_eq_mul]
          ring
  have hcomb : (S.card : ℝ) * ((S.card : ℝ) * ((∑ q ∈ P, Real.log (q : ℝ) / ρ q) - Real.log X)) ≤
      (S.card : ℝ) * (∑ q ∈ P, Real.log (q : ℝ)) := by
    linarith [hlower, hupper]
  exact le_of_mul_le_mul_left hcomb hSpos

end Gallagher

section Stepanov

/-- Strict coefficient-cutoff degree predicate avoiding zero-polynomial edge cases. -/
private def DegLt {R : Type*} [Semiring R] (p : R[X]) (n : ℕ) : Prop :=
  ∀ m, n ≤ m → p.coeff m = 0

private lemma degLt_mono {R : Type*} [Semiring R] {p : R[X]} {n₁ n₂ : ℕ}
    (hp : DegLt p n₁) (h : n₁ ≤ n₂) : DegLt p n₂ :=
  fun m hm => hp m (h.trans hm)

private lemma degLt_add {R : Type*} [Semiring R] {p q : R[X]} {n : ℕ}
    (hp : DegLt p n) (hq : DegLt q n) : DegLt (p + q) n := by
  intro m hm
  rw [Polynomial.coeff_add, hp m hm, hq m hm, add_zero]

private lemma degLt_sum {ι R : Type*} [Semiring R] (s : Finset ι) (g : ι → R[X]) (n : ℕ)
    (hg : ∀ i ∈ s, DegLt (g i) n) : DegLt (∑ i ∈ s, g i) n := by
  intro m hm
  rw [finset_sum_coeff']
  exact Finset.sum_eq_zero fun i hi => hg i hi m hm

private lemma degLt_C_mul {R : Type*} [Semiring R] (c : R) {p : R[X]} {n : ℕ}
    (hp : DegLt p n) : DegLt (C c * p) n := by
  intro m hm
  rw [Polynomial.coeff_C_mul, hp m hm, mul_zero]

private lemma degLt_mul {R : Type*} [Semiring R] {p q : R[X]} {n m : ℕ}
    (hp : DegLt p n) (hq : DegLt q m) (hn : 1 ≤ n) (hm : 1 ≤ m) :
    DegLt (p * q) (n + m - 1) := by
  intro r hr
  rw [Polynomial.coeff_mul]
  apply Finset.sum_eq_zero
  intro ab hab
  have hsum : ab.1 + ab.2 = r := Finset.mem_antidiagonal.mp hab
  by_cases h1 : n ≤ ab.1
  · rw [hp ab.1 h1, zero_mul]
  · have h2 : m ≤ ab.2 := by omega
    rw [hq ab.2 h2, mul_zero]

private lemma degLt_X_pow {R : Type*} [Semiring R] (k : ℕ) :
    DegLt ((X : R[X]) ^ k) (k + 1) := by
  intro m hm
  rw [Polynomial.coeff_X_pow]
  split_ifs <;> [omega; rfl]

private lemma degLt_natDegree_succ {R : Type*} [Semiring R] (p : R[X]) :
    DegLt p (p.natDegree + 1) :=
  fun m hm => Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)

private lemma degLt_pow {R : Type*} [Semiring R] {p : R[X]} {d : ℕ}
    (hp : DegLt p (d + 1)) : ∀ k : ℕ, DegLt (p ^ k) (k * d + 1)
  | 0 => by
    intro m hm
    rw [pow_zero, Polynomial.coeff_one]
    split_ifs <;> [omega; rfl]
  | k + 1 => by
    rw [pow_succ]
    have h := degLt_mul (degLt_pow hp k) hp (by omega) (by omega)
    exact degLt_mono h (by rw [add_mul, one_mul]; omega)

private lemma degLt_derivative {R : Type*} [Semiring R] {p : R[X]} {n : ℕ}
    (hp : DegLt p n) : DegLt (derivative p) (n - 1) := by
  intro m hm
  rw [Polynomial.coeff_derivative]
  cases n with
  | zero =>
    rw [hp (m + 1) (Nat.zero_le _), zero_mul]
  | succ n' =>
    rw [hp (m + 1) (by omega), zero_mul]

private lemma degLt_iterate_derivative {R : Type*} [Semiring R] :
    ∀ (k : ℕ) {p : R[X]} {n : ℕ}, DegLt p n → DegLt (derivative^[k] p) (n - k)
  | 0, p, n, hp => by simpa using hp
  | k + 1, p, n, hp => by
    rw [Function.iterate_succ_apply']
    have h := degLt_derivative (degLt_iterate_derivative k hp)
    exact degLt_mono h (by omega)

private lemma natDegree_le_of_degLt {R : Type*} [Semiring R] {p : R[X]} {n : ℕ}
    (hp : DegLt p n) (hn : 1 ≤ n) : p.natDegree ≤ n - 1 := by
  apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
  intro m hm
  exact hp m (by omega)

/-- Product-rule identity `f * D(f^k * g) = k * f' * (f^k * g) + f^(k+1) * D(g)`. -/
private lemma mul_derivative_pow_mul {R : Type*} [CommRing R] (f g : R[X]) :
    ∀ k : ℕ, f * derivative (f ^ k * g) =
      (k : R[X]) * derivative f * (f ^ k * g) + f ^ (k + 1) * derivative g
  | 0 => by
    simp only [pow_zero, one_mul, Nat.cast_zero, zero_mul, zero_add, pow_one]
  | k + 1 => by
    rw [Polynomial.derivative_mul, Polynomial.derivative_pow]
    simp only [Nat.add_sub_cancel, map_add, map_one, Polynomial.C_eq_natCast,
      Nat.cast_add, Nat.cast_one]
    ring

/-- Derivative of `X ^ (i * q)` vanishes in characteristic `q`. -/
private lemma derivative_X_pow_mul_char {q : ℕ} (i : ℕ) :
    derivative ((X : (ZMod q)[X]) ^ (i * q)) = 0 := by
  rw [Polynomial.derivative_X_pow, Nat.cast_mul, ZMod.natCast_self, mul_zero, map_zero, zero_mul]

/-- Auxiliary recurrence for the `f^e` block under repeated differentiation. -/
private noncomputable def wRec {q : ℕ} (f : (ZMod q)[X]) (e : ℕ) (v : (ZMod q)[X]) : ℕ → (ZMod q)[X]
  | 0 => v
  | k + 1 => f * derivative (wRec f e v k) +
      C ((e : ZMod q) - (k : ZMod q)) * derivative f * wRec f e v k

private lemma wRec_sub {q : ℕ} (f : (ZMod q)[X]) (e : ℕ) (v₁ v₂ : (ZMod q)[X]) :
    ∀ k : ℕ, wRec f e (v₁ - v₂) k = wRec f e v₁ k - wRec f e v₂ k
  | 0 => rfl
  | k + 1 => by
    simp only [wRec, wRec_sub f e v₁ v₂ k, map_sub]
    ring

private lemma wRec_degLt {q : ℕ} (f : (ZMod q)[X]) (e K : ℕ) (hd : 1 ≤ f.natDegree)
    (hK : 1 ≤ K) {v : (ZMod q)[X]} (hv : DegLt v K) :
    ∀ k : ℕ, DegLt (wRec f e v k) (K + k * (f.natDegree - 1))
  | 0 => by
    rw [zero_mul, add_zero]
    exact hv
  | k + 1 => by
    have ih := wRec_degLt f e K hd hK hv k
    have hpos : 1 ≤ K + k * (f.natDegree - 1) := by omega
    have h1' : DegLt (f * derivative (wRec f e v k)) (K + (k + 1) * (f.natDegree - 1)) := by
      by_cases hpos1 : 1 ≤ K + k * (f.natDegree - 1) - 1
      · have h1 := degLt_mul (degLt_natDegree_succ f) (degLt_derivative ih) (by omega) hpos1
        apply degLt_mono h1
        rw [add_mul, one_mul]; omega
      · have hd0 : derivative (wRec f e v k) = 0 := by
          ext m; exact degLt_derivative ih m (by omega)
        rw [hd0, mul_zero]; exact fun _ _ => Polynomial.coeff_zero _
    have hdf : DegLt (derivative f) f.natDegree := by
      have := degLt_derivative (degLt_natDegree_succ f)
      rwa [Nat.add_sub_cancel] at this
    have h2 := degLt_mul (degLt_C_mul ((e : ZMod q) - (k : ZMod q)) hdf) ih hd hpos
    have h2' : DegLt (C ((e : ZMod q) - (k : ZMod q)) * derivative f * wRec f e v k)
        (K + (k + 1) * (f.natDegree - 1)) := by
      apply degLt_mono h2
      rw [add_mul, one_mul]; omega
    exact degLt_add h1' h2'

/-- Repeated-derivative identity for the Stepanov auxiliary polynomial. -/
private lemma stepanov_deriv_identity {q L : ℕ} (f : (ZMod q)[X]) (e : ℕ)
    (u v : Fin L → (ZMod q)[X]) :
    ∀ k : ℕ,
      f ^ k * derivative^[k]
          ((∑ i : Fin L, u i * X ^ (i.val * q)) +
            f ^ e * ∑ j : Fin L, v j * X ^ (j.val * q)) =
        f ^ k * (∑ i : Fin L, derivative^[k] (u i) * X ^ (i.val * q)) +
          f ^ e * (∑ j : Fin L, wRec f e (v j) k * X ^ (j.val * q))
  | 0 => by simp only [pow_zero, one_mul, Function.iterate_zero, id_eq, wRec]
  | k + 1 => by
    let R := (∑ i : Fin L, u i * X ^ (i.val * q)) +
      f ^ e * ∑ j : Fin L, v j * X ^ (j.val * q)
    let Ak := ∑ i : Fin L, derivative^[k] (u i) * X ^ (i.val * q)
    let Bk := ∑ j : Fin L, wRec f e (v j) k * X ^ (j.val * q)
    have ih : f ^ k * derivative^[k] R = f ^ k * Ak + f ^ e * Bk :=
      stepanov_deriv_identity f e u v k
    have hdiff : f * derivative (f ^ k * derivative^[k] R) =
        f * derivative (f ^ k * Ak + f ^ e * Bk) := congrArg (fun p => f * derivative p) ih
    rw [mul_derivative_pow_mul f (derivative^[k] R) k, ih] at hdiff
    rw [map_add, mul_add f, mul_derivative_pow_mul f Ak k, mul_derivative_pow_mul f Bk e] at hdiff
    have hdAk : derivative Ak = ∑ i : Fin L, derivative^[k + 1] (u i) * X ^ (i.val * q) := by
      dsimp only [Ak]
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [Polynomial.derivative_mul, derivative_X_pow_mul_char, mul_zero, add_zero,
        Function.iterate_succ_apply']
    have hdBk : derivative Bk = ∑ j : Fin L, derivative (wRec f e (v j) k) * X ^ (j.val * q) := by
      dsimp only [Bk]
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [Polynomial.derivative_mul, derivative_X_pow_mul_char, mul_zero, add_zero]
    have hBstep : f * derivative Bk +
        ((e : (ZMod q)[X]) - (k : (ZMod q)[X])) * derivative f * Bk =
        ∑ j : Fin L, wRec f e (v j) (k + 1) * X ^ (j.val * q) := by
      rw [hdBk]
      dsimp only [Bk]
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro j _
      simp only [wRec, map_sub, Polynomial.C_eq_natCast]
      ring
    have hstep : f ^ (k + 1) * derivative (derivative^[k] R) =
        f ^ (k + 1) * derivative Ak +
          f ^ e * (f * derivative Bk +
            ((e : (ZMod q)[X]) - (k : (ZMod q)[X])) * derivative f * Bk) := by
      linear_combination hdiff
    rw [← Function.iterate_succ_apply' derivative k R, hdAk, hBstep] at hstep
    exact hstep

/-- Block-sum coefficient extraction when each block polynomial has `DegLt K` with `K ≤ q`. -/
private lemma coeff_block_sum {R : Type*} [Semiring R] {L K q : ℕ} (hKq : K ≤ q)
    (u : Fin L → R[X]) (hu : ∀ i, DegLt (u i) K) (i : Fin L) {r : ℕ} (hr : r < K) :
    (∑ i' : Fin L, u i' * X ^ (i'.val * q)).coeff (i.val * q + r) = (u i).coeff r := by
  rw [finset_sum_coeff', Finset.sum_eq_single i]
  · rw [add_comm (i.val * q) r, Polynomial.coeff_mul_X_pow]
  · intro i' _ hne
    by_cases hlt : i'.val < i.val
    · have h1 : i'.val * q + q ≤ i.val * q := by
        have := Nat.mul_le_mul_right q hlt; rwa [Nat.succ_mul] at this
      have hge : K ≤ i.val * q + r - i'.val * q := by omega
      rw [show i.val * q + r = (i.val * q + r - i'.val * q) + i'.val * q by omega,
        Polynomial.coeff_mul_X_pow]
      exact hu i' _ hge
    · have hgt : i.val < i'.val :=
        Nat.lt_of_le_of_ne (Nat.le_of_not_lt hlt) (Fin.val_ne_of_ne hne.symm)
      have hbig : i.val * q + r < i'.val * q := by
        have h1 : i.val * q + q ≤ i'.val * q := by
          have := Nat.mul_le_mul_right q hgt; rwa [Nat.succ_mul] at this
        omega
      rw [Polynomial.coeff_mul_X_pow']; split_ifs <;> [omega; rfl]
  · intro hi; exact absurd (Finset.mem_univ i) hi

/-- Any coefficient of a block sum at an index `m` with `m % q ≥ K` vanishes. -/
private lemma coeff_block_sum_eq_zero_of_mod_ge {R : Type*} [Semiring R] {L K q : ℕ}
    (hKq : K ≤ q) (hq : 0 < q) (u : Fin L → R[X]) (hu : ∀ i, DegLt (u i) K)
    {m : ℕ} (hm : K ≤ m % q) :
    (∑ i' : Fin L, u i' * X ^ (i'.val * q)).coeff m = 0 := by
  rw [finset_sum_coeff']
  apply Finset.sum_eq_zero
  intro i' _
  rw [Polynomial.coeff_mul_X_pow']
  split_ifs with hle
  · apply hu i'
    have hdiv : (m / q) * q + m % q = m := by linarith [Nat.div_add_mod m q]
    by_cases hlt : i'.val < m / q
    · have h1 : i'.val * q + q ≤ (m / q) * q := by
        have := Nat.mul_le_mul_right q hlt; rwa [Nat.succ_mul] at this
      omega
    · have h2 : i'.val = m / q := by
        have h4 : m % q < q := Nat.mod_lt m hq
        by_contra hne
        have hgt : m / q < i'.val := Nat.lt_of_le_of_ne (Nat.le_of_not_lt hlt) (Ne.symm hne)
        have h5 : (m / q) * q + q ≤ i'.val * q := by
          have := Nat.mul_le_mul_right q hgt; rwa [Nat.succ_mul] at this
        omega
      rw [h2]
      omega
  · rfl

/-- Repeated derivative commutes with translation `X + C x`. -/
private lemma iterate_derivative_comp_X_add_C {R : Type*} [CommRing R] (p : R[X]) (x : R) :
    ∀ k : ℕ, derivative^[k] (p.comp (X + C x)) = (derivative^[k] p).comp (X + C x)
  | 0 => rfl
  | k + 1 => by
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      iterate_derivative_comp_X_add_C p x k, Polynomial.derivative_comp]
    simp only [map_add, Polynomial.derivative_X, Polynomial.derivative_C, add_zero, one_mul]

/-- Vanishing of the first `M < q` derivatives at `x` yields `(X - C x) ^ M ∣ R`. -/
private lemma linear_pow_dvd_of_deriv_eval_zero {q M : ℕ} [Fact q.Prime]
    (hMq : M < q) (R : (ZMod q)[X]) (x : ZMod q)
    (hzero : ∀ k < M, (derivative^[k] R).eval x = 0) :
    (X - C x) ^ M ∣ R := by
  let Q := R.comp (X + C x)
  have hQcoeff : ∀ k < M, Q.coeff k = 0 := by
    intro k hk
    have hev : (derivative^[k] Q).eval 0 = 0 := by
      dsimp only [Q]
      rw [iterate_derivative_comp_X_add_C, Polynomial.eval_comp]
      simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C, zero_add]
      exact hzero k hk
    rw [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_iterate_derivative, zero_add,
      Nat.descFactorial_self, nsmul_eq_mul] at hev
    have hfac_ne : ((k.factorial : ℕ) : ZMod q) ≠ 0 := by
      intro hz
      have hdvd : q ∣ k.factorial := (ZMod.natCast_eq_zero_iff _ _).mp hz
      have hle : q ≤ k := prime_dvd_factorial_le (Fact.out : q.Prime) hdvd
      omega
    exact (mul_eq_zero.mp hev).resolve_left hfac_ne
  have hXdvd : (X : (ZMod q)[X]) ^ M ∣ Q := Polynomial.X_pow_dvd_iff.mpr hQcoeff
  rcases hXdvd with ⟨S, hS⟩
  refine ⟨S.comp (X - C x), ?_⟩
  have hcomp := congrArg (fun p : (ZMod q)[X] => p.comp (X - C x)) hS
  have hQback : Q.comp (X - C x) = R := by
    dsimp only [Q]
    rw [Polynomial.comp_assoc]
    simp only [Polynomial.add_comp, Polynomial.X_comp, Polynomial.C_comp, sub_add_cancel,
      Polynomial.comp_X]
  rw [hQback, Polynomial.mul_comp, Polynomial.pow_comp, Polynomial.X_comp] at hcomp
  exact hcomp

/-- Distinct monic linear polynomials over a field are pairwise coprime. -/
private lemma isCoprime_X_sub_C {F : Type*} [Field F] {x y : F} (hxy : x ≠ y) :
    IsCoprime (X - C x) (X - C y) := by
  have hne : y - x ≠ 0 := sub_ne_zero.mpr hxy.symm
  refine ⟨C (y - x)⁻¹, -C (y - x)⁻¹, ?_⟩
  have h1 : C (y - x)⁻¹ * (X - C x) + (-C (y - x)⁻¹) * (X - C y) =
      C ((y - x)⁻¹ * (y - x)) := by
    rw [map_mul, map_sub]
    ring
  rw [h1, inv_mul_cancel₀ hne, map_one]

/-- Degree of a nonconstant linear polynomial `C a * X + 1`. -/
private lemma natDegree_C_mul_X_add_one {F : Type*} [Field F] {a : F} (ha : a ≠ 0) :
    (C a * (X : F[X]) + 1).natDegree = 1 := by
  have hdeg1 : (C a * (X : F[X])).natDegree = 1 := by
    rw [Polynomial.natDegree_C_mul ha, Polynomial.natDegree_X]
  have hdeg0 : (1 : F[X]).natDegree < (C a * (X : F[X])).natDegree := by
    rw [hdeg1, Polynomial.natDegree_one]; omega
  rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt hdeg0, hdeg1]

/-- Elementary Stepanov bound for odd-degree polynomials over `ZMod q`. -/
theorem stepanov_odd_qr_bound {q : ℕ} [Fact q.Prime] (hq2 : q ≠ 2)
    (f : (ZMod q)[X]) (hodd : Odd f.natDegree) (hq : 500 * f.natDegree ^ 2 ≤ q) :
    100 * (Finset.univ.filter (fun x : ZMod q => f.eval x ^ ((q - 1) / 2) = 1)).card ≤ 65 * q := by
  classical
  have hqprime : q.Prime := Fact.out
  rcases hodd with ⟨d', hd'⟩
  set d : ℕ := f.natDegree with hd_def
  have hd_pos : 1 ≤ d := by omega
  have hq_odd : q % 2 = 1 := by
    rcases hqprime.eq_two_or_odd with rfl | h
    · exact absurd rfl hq2
    · exact h
  set e : ℕ := (q - 1) / 2 with he_def
  have hqe : q = 2 * e + 1 := by omega
  have he_pos : 1 ≤ e := by nlinarith
  have hd'_le_e : d' ≤ e := by nlinarith
  set M : ℕ := q / (15 * d) with hM_def
  have hM_ge_d : 33 * d ≤ M := by
    rw [hM_def, Nat.le_div_iff_mul_le (by omega)]
    nlinarith
  have hM_ge : 33 ≤ M := by nlinarith
  have hMd_le : 15 * M * d ≤ q := by
    have := Nat.div_mul_le_self q (15 * d)
    nlinarith
  have hMq : M < q := by nlinarith
  set L : ℕ := (3 * M + 4) / 5 with hL_def
  have hL_lo : 3 * M ≤ 5 * L := by omega
  have hL_hi : 5 * L ≤ 3 * M + 4 := by omega
  have hL_pos : 1 ≤ L := by omega
  set K : ℕ := 6 * M * d with hK_def
  have hK_pos : 1 ≤ K := by nlinarith
  have hK_5q : 5 * K ≤ 2 * q := by nlinarith
  have hK_le_rem : K ≤ e - d' := by
    have h5d : 5 * d ≤ q := by nlinarith only [hq, hd_pos]
    omega
  have hK_lt_q : K < q := by omega
  have hM_lt_K : M < K := by nlinarith
  let N (k : Fin M) : ℕ := K + L + k.val * (d - 1)
  let uPoly (z : (Fin L → Fin K → ZMod q) × (Fin L → Fin K → ZMod q)) (i : Fin L) :
      (ZMod q)[X] :=
    ∑ c : Fin K, C (z.1 i c) * X ^ c.val
  let vPoly (z : (Fin L → Fin K → ZMod q) × (Fin L → Fin K → ZMod q)) (j : Fin L) :
      (ZMod q)[X] :=
    ∑ c : Fin K, C (z.2 j c) * X ^ c.val
  let Pk (z : (Fin L → Fin K → ZMod q) × (Fin L → Fin K → ZMod q)) (k : ℕ) : (ZMod q)[X] :=
    f ^ k * (∑ i : Fin L, derivative^[k] (uPoly z i) * X ^ i.val) +
      ∑ j : Fin L, wRec f e (vPoly z j) k * X ^ j.val
  let T (z : (Fin L → Fin K → ZMod q) × (Fin L → Fin K → ZMod q)) :
      (k : Fin M) → Fin (N k) → ZMod q :=
    fun k c => (Pk z k.val).coeff c.val
  have hsum_eqs : ∑ k : Fin M, N k < 2 * L * K := by
    have hlin : ∑ k : Fin M, N k =
        M * (K + L) + (d - 1) * ∑ k ∈ Finset.range M, k := by
      dsimp only [N]
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        smul_eq_mul]
      congr 1
      rw [← Finset.sum_mul, Fin.sum_univ_eq_sum_range (fun k : ℕ => k) M, mul_comm]
    have htri : 2 * ∑ k ∈ Finset.range M, k ≤ M * M := by
      have h1 : (∑ k ∈ Finset.range M, k) * 2 = M * (M - 1) := Finset.sum_range_id_mul_two M
      have h2 : M * (M - 1) ≤ M * M := Nat.mul_le_mul_left M (Nat.sub_le M 1)
      omega
    have h10_lhs : 10 * ∑ k : Fin M, N k ≤ (65 * d + 1) * M * M + 8 * M := by
      rw [hlin]
      set S := ∑ k ∈ Finset.range M, k
      have h1 : 10 * (M * (K + L)) = 60 * d * M * M + 2 * M * (5 * L) := by rw [hK_def]; ring
      have h2 : 2 * M * (5 * L) ≤ 2 * M * (3 * M + 4) := Nat.mul_le_mul_left _ hL_hi
      have h3 : 10 * ((d - 1) * S) = 5 * (d - 1) * (2 * S) := by ring
      have h4 : 5 * (d - 1) * (2 * S) ≤ 5 * (d - 1) * (M * M) := Nat.mul_le_mul_left _ htri
      have h5 : 5 * (d - 1) * (M * M) + 5 * (M * M) = 5 * d * (M * M) := by
        have hdm : (d - 1) + 1 = d := by omega
        calc 5 * (d - 1) * (M * M) + 5 * (M * M)
            = 5 * ((d - 1) + 1) * (M * M) := by ring
          _ = 5 * d * (M * M) := by rw [hdm]
      nlinarith only [h1, h2, h3, h4, h5]
    have h10_rhs : 72 * d * M * M ≤ 10 * (2 * L * K) := by
      have h1 : 10 * (2 * L * K) = 24 * M * d * (5 * L) := by rw [hK_def]; ring
      have h2 : 24 * M * d * (3 * M) ≤ 24 * M * d * (5 * L) := Nat.mul_le_mul_left _ hL_lo
      nlinarith only [h1, h2]
    have hgap : (65 * d + 1) * M * M + 8 * M < 72 * d * M * M := by
      have h7 : 6 * (M * M) ≤ (7 * d - 1) * (M * M) :=
        Nat.mul_le_mul_right _ (by omega)
      have hM6 : 8 * M < 6 * (M * M) := by nlinarith only [hM_ge]
      have hsum : (65 * d + 1) * M * M + (7 * d - 1) * (M * M) = 72 * d * M * M := by
        have : 65 * d + 1 + (7 * d - 1) = 72 * d := by omega
        calc (65 * d + 1) * M * M + (7 * d - 1) * (M * M)
            = (65 * d + 1 + (7 * d - 1)) * (M * M) := by ring
          _ = 72 * d * M * M := by rw [this]; ring
      omega
    omega
  have hcard_lt :
      Fintype.card ((k : Fin M) → Fin (N k) → ZMod q) <
        Fintype.card ((Fin L → Fin K → ZMod q) × (Fin L → Fin K → ZMod q)) := by
    simp only [Fintype.card_pi, Fintype.card_prod, Fintype.card_fin,
      ZMod.card, Finset.prod_const, Finset.card_univ]
    rw [Finset.prod_pow_eq_pow_sum]
    have hpow_rhs : (q ^ K) ^ L * (q ^ K) ^ L = q ^ (2 * L * K) := by
      rw [← pow_mul, ← pow_add]
      congr 1; ring
    rw [hpow_rhs]
    exact Nat.pow_lt_pow_right hqprime.one_lt hsum_eqs
  obtain ⟨z₁, z₂, hzne, hTeq⟩ := Fintype.exists_ne_map_eq_of_card_lt T hcard_lt
  let z : (Fin L → Fin K → ZMod q) × (Fin L → Fin K → ZMod q) := (z₁.1 - z₂.1, z₁.2 - z₂.2)
  have hz_ne_zero : z.1 ≠ 0 ∨ z.2 ≠ 0 := by
    by_contra h
    push Not at h
    apply hzne
    exact Prod.ext (sub_eq_zero.mp h.1) (sub_eq_zero.mp h.2)
  have hu_sub : ∀ i, uPoly z i = uPoly z₁ i - uPoly z₂ i := fun i => by
    dsimp only [uPoly, z]
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro c _
    simp only [Pi.sub_apply, map_sub, sub_mul]
  have hv_sub : ∀ j, vPoly z j = vPoly z₁ j - vPoly z₂ j := fun j => by
    dsimp only [vPoly, z]
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro c _
    simp only [Pi.sub_apply, map_sub, sub_mul]
  have hiter_sub : ∀ (k : ℕ) (p₁ p₂ : (ZMod q)[X]),
      derivative^[k] (p₁ - p₂) = derivative^[k] p₁ - derivative^[k] p₂ := by
    intro k
    induction k with
    | zero => intro p₁ p₂; rfl
    | succ k ih =>
      intro p₁ p₂
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
        Function.iterate_succ_apply', ih, map_sub]
  have hPk_sub : ∀ k, Pk z k = Pk z₁ k - Pk z₂ k := fun k => by
    dsimp only [Pk]
    simp_rw [hu_sub, hv_sub, hiter_sub, wRec_sub, sub_mul, Finset.sum_sub_distrib]
    ring
  have hu_deg : ∀ i, DegLt (uPoly z i) K := fun i =>
    degLt_sum Finset.univ _ K fun c _ =>
      degLt_mono (degLt_C_mul _ (degLt_X_pow c.val)) c.isLt
  have hv_deg : ∀ j, DegLt (vPoly z j) K := fun j =>
    degLt_sum Finset.univ _ K fun c _ =>
      degLt_mono (degLt_C_mul _ (degLt_X_pow c.val)) c.isLt
  have hu_coeff : ∀ i (c : Fin K), (uPoly z i).coeff c.val = z.1 i c := fun i c => by
    dsimp only [uPoly]
    rw [finset_sum_coeff', Finset.sum_eq_single c]
    · rw [Polynomial.coeff_C_mul_X_pow]; simp
    · intro c' _ hne
      rw [Polynomial.coeff_C_mul_X_pow]; split_ifs with h <;> [exact absurd (Fin.ext h.symm) hne; rfl]
    · intro hc; exact absurd (Finset.mem_univ c) hc
  have hv_coeff : ∀ j (c : Fin K), (vPoly z j).coeff c.val = z.2 j c := fun j c => by
    dsimp only [vPoly]
    rw [finset_sum_coeff', Finset.sum_eq_single c]
    · rw [Polynomial.coeff_C_mul_X_pow]; simp
    · intro c' _ hne
      rw [Polynomial.coeff_C_mul_X_pow]; split_ifs with h <;> [exact absurd (Fin.ext h.symm) hne; rfl]
    · intro hc; exact absurd (Finset.mem_univ c) hc
  have hPk_zero : ∀ k : Fin M, Pk z k.val = 0 := by
    intro k
    have hdeg1 : DegLt (f ^ k.val * ∑ i : Fin L, derivative^[k.val] (uPoly z i) * X ^ i.val)
        (N k) := by
      have hfk : DegLt (f ^ k.val) (k.val * d + 1) := degLt_pow (degLt_natDegree_succ f) k.val
      have hsum : DegLt (∑ i : Fin L, derivative^[k.val] (uPoly z i) * X ^ i.val)
          (K - k.val + L - 1) :=
        degLt_sum Finset.univ _ _ fun i _ => by
          have hd_u := degLt_iterate_derivative k.val (hu_deg i)
          have hmul := degLt_mul hd_u (degLt_X_pow i.val) (by omega) (by omega)
          exact degLt_mono hmul (by omega)
      have hprod := degLt_mul hfk hsum (by omega) (by omega)
      apply degLt_mono hprod
      dsimp only [N]
      have hkd : k.val * d = k.val * (d - 1) + k.val := by
        have hdm : d = (d - 1) + 1 := by omega
        conv_lhs => rw [hdm]
        rw [mul_add, mul_one]
      have hkl : k.val ≤ K := by omega
      omega
    have hdeg2 : DegLt (∑ j : Fin L, wRec f e (vPoly z j) k.val * X ^ j.val) (N k) :=
      degLt_sum Finset.univ _ _ fun j _ => by
        have hw := wRec_degLt f e K hd_pos hK_pos (hv_deg j) k.val
        have hmul := degLt_mul hw (degLt_X_pow j.val) (by omega) (by omega)
        exact degLt_mono hmul (by dsimp only [N]; have := j.isLt; rw [← hd_def]; omega)
    have hdegP : DegLt (Pk z k.val) (N k) := degLt_add hdeg1 hdeg2
    ext m
    by_cases hm : m < N k
    · rw [hPk_sub, Polynomial.coeff_sub]
      have := congrFun (congrFun hTeq k) ⟨m, hm⟩
      exact sub_eq_zero.mpr this
    · exact hdegP m (Nat.le_of_not_lt hm)
  let A : (ZMod q)[X] := ∑ i : Fin L, uPoly z i * X ^ (i.val * q)
  let B : (ZMod q)[X] := ∑ j : Fin L, vPoly z j * X ^ (j.val * q)
  let R : (ZMod q)[X] := A + f ^ e * B
  have hf_ne : f ≠ 0 := by
    intro h0; rw [h0, Polynomial.natDegree_zero] at hd_def; omega
  have hR_ne : R ≠ 0 := by
    by_cases hB : B = 0
    · have hz2_zero : z.2 = 0 := by
        funext j c
        have hc0 : B.coeff (j.val * q + c.val) = 0 := by rw [hB, Polynomial.coeff_zero]
        rw [coeff_block_sum hK_lt_q.le (vPoly z) hv_deg j c.isLt, hv_coeff] at hc0
        exact hc0
      have hz1_ne : z.1 ≠ 0 := hz_ne_zero.resolve_right (not_not.mpr hz2_zero)
      have ⟨i, c, hic⟩ : ∃ i c, z.1 i c ≠ 0 := by
        by_contra hall; push Not at hall
        exact hz1_ne (funext fun i => funext fun c => hall i c)
      intro hR0
      have hA0 : A = 0 := by simpa only [R, hB, mul_zero, add_zero] using hR0
      have hc0 : A.coeff (i.val * q + c.val) = 0 := by rw [hA0, Polynomial.coeff_zero]
      rw [coeff_block_sum hK_lt_q.le (uPoly z) hu_deg i c.isLt, hu_coeff] at hc0
      exact hic hc0
    · have hB_mod : B.natDegree % q < K := by
        by_contra hge
        have hlc := coeff_block_sum_eq_zero_of_mod_ge hK_lt_q.le hqprime.pos
          (vPoly z) hv_deg (Nat.le_of_not_lt hge)
        exact (Polynomial.leadingCoeff_ne_zero.mpr hB)
          (by simpa only [Polynomial.leadingCoeff] using hlc)
      have hfe_ne : f ^ e ≠ 0 := pow_ne_zero e hf_ne
      have hfeB_ne : f ^ e * B ≠ 0 := mul_ne_zero hfe_ne hB
      have hdeg_feB : (f ^ e * B).natDegree = e * d + B.natDegree := by
        rw [Polynomial.natDegree_mul hfe_ne hB, Polynomial.natDegree_pow]
      have hed_id : e * d = d' * q + (e - d') := by
        have h1 : e * (2 * d' + 1) = d' * (2 * e + 1) + (e - d') := by zify [hd'_le_e]; ring
        rw [hd', hqe]; exact h1
      have hmod_feB : (f ^ e * B).natDegree % q = (e - d') + B.natDegree % q := by
        rw [hdeg_feB, hed_id]
        have hdivB := Nat.div_add_mod B.natDegree q
        have hsum_eq : d' * q + (e - d') + B.natDegree =
            ((e - d') + B.natDegree % q) + q * (d' + B.natDegree / q) := by
          linarith
        rw [hsum_eq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt]
        omega
      have hA_coeff0 : A.coeff (f ^ e * B).natDegree = 0 :=
        coeff_block_sum_eq_zero_of_mod_ge hK_lt_q.le hqprime.pos (uPoly z) hu_deg
          (by rw [hmod_feB]; omega)
      intro hR0
      have hcoeff := congrArg (fun p : (ZMod q)[X] => p.coeff (f ^ e * B).natDegree) hR0
      rw [Polynomial.coeff_add, hA_coeff0, zero_add, Polynomial.coeff_zero] at hcoeff
      exact (Polynomial.leadingCoeff_ne_zero.mpr hfeB_ne) hcoeff
  let Splus : Finset (ZMod q) := Finset.univ.filter (fun x : ZMod q => f.eval x ^ e = 1)
  have hdvd_each : ∀ x ∈ Splus, (X - C x) ^ M ∣ R := by
    intro x hx
    have hfx_e : f.eval x ^ e = 1 := (Finset.mem_filter.mp hx).2
    have hfx_ne : f.eval x ≠ 0 := by
      intro h0
      rw [h0, zero_pow (by omega)] at hfx_e
      exact zero_ne_one hfx_e
    apply linear_pow_dvd_of_deriv_eval_zero hMq R x
    intro k hk
    have hid := congrArg (Polynomial.eval x) (stepanov_deriv_identity f e (uPoly z) (vPoly z) k)
    have hxq' : ∀ n : ℕ, (X ^ (n * q) : (ZMod q)[X]).eval x = x ^ n := fun n => by
      rw [Polynomial.eval_pow, Polynomial.eval_X, mul_comm n q, pow_mul, ZMod.pow_card]
    have hev_sum : ∀ (s : Finset (Fin L)) (g : Fin L → (ZMod q)[X]),
        (∑ i ∈ s, g i).eval x = ∑ i ∈ s, (g i).eval x := fun s g => by
      simpa only [Polynomial.coe_evalRingHom] using map_sum (Polynomial.evalRingHom x) g s
    simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_pow,
      hev_sum, hxq', hfx_e, one_mul] at hid
    have hPk_ev : (Pk z k).eval x = 0 := by rw [hPk_zero ⟨k, hk⟩, Polynomial.eval_zero]
    dsimp only [Pk] at hPk_ev
    simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_pow,
      hev_sum, Polynomial.eval_X] at hPk_ev
    rw [hPk_ev] at hid
    exact (mul_eq_zero.mp hid).resolve_left (pow_ne_zero k hfx_ne)
  have hprod_dvd : (∏ x ∈ Splus, (X - C x) ^ M) ∣ R :=
    Finset.prod_dvd_of_coprime
      (fun x _ y _ hxy => (isCoprime_X_sub_C hxy).pow)
      hdvd_each
  have hmonic : ∀ x ∈ Splus, ((X - C x) ^ M).Monic := fun x _ =>
    (Polynomial.monic_X_sub_C x).pow M
  have hdeg_prod : (∏ x ∈ Splus, (X - C x) ^ M).natDegree = Splus.card * M := by
    rw [Polynomial.natDegree_prod_of_monic _ _ hmonic]
    simp only [Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one,
      Finset.sum_const, smul_eq_mul]
  have hdeg_le : Splus.card * M ≤ R.natDegree := by
    rw [← hdeg_prod]
    exact Polynomial.natDegree_le_of_dvd hprod_dvd hR_ne
  have hA_degLt : DegLt A ((L - 1) * q + K) :=
    degLt_sum Finset.univ _ _ fun i _ => by
      have hmul := degLt_mul (hu_deg i) (degLt_X_pow (i.val * q)) hK_pos (by omega)
      apply degLt_mono hmul
      have hi : i.val ≤ L - 1 := by omega
      have : i.val * q ≤ (L - 1) * q := Nat.mul_le_mul_right q hi
      omega
  have hB_degLt : DegLt B ((L - 1) * q + K) :=
    degLt_sum Finset.univ _ _ fun j _ => by
      have hmul := degLt_mul (hv_deg j) (degLt_X_pow (j.val * q)) hK_pos (by omega)
      apply degLt_mono hmul
      have hj : j.val ≤ L - 1 := by omega
      have : j.val * q ≤ (L - 1) * q := Nat.mul_le_mul_right q hj
      omega
  have hR_degLt : DegLt R ((L - 1) * q + e * d + K) := by
    have hfe : DegLt (f ^ e) (e * d + 1) := degLt_pow (degLt_natDegree_succ f) e
    have hfeB := degLt_mul hfe hB_degLt (by omega) (by omega)
    exact degLt_add (degLt_mono hA_degLt (by omega)) (degLt_mono hfeB (by omega))
  have hR_deg : R.natDegree ≤ (L - 1) * q + e * d + K - 1 :=
    natDegree_le_of_degLt hR_degLt (by omega)
  have hmul100 : 100 * (Splus.card * M) ≤ 65 * q * M := by
    have hL1 : 5 * (L - 1) ≤ 3 * M - 1 := by omega
    have h1 : 100 * ((L - 1) * q) + 20 * q ≤ 60 * M * q := by
      have ha : 20 * (5 * (L - 1)) * q ≤ 20 * (3 * M - 1) * q :=
        Nat.mul_le_mul_right q (Nat.mul_le_mul_left 20 hL1)
      have hb : 20 * (3 * M - 1) + 20 = 60 * M := by omega
      nlinarith only [ha, hb]
    have h2 : 100 * (e * d) ≤ 50 * d * q := by
      have : 2 * e ≤ q := by omega
      nlinarith only [this]
    have h3 : 100 * K ≤ 40 * q := by omega
    have h4 : 100 * R.natDegree ≤ 60 * M * q + 50 * d * q + 20 * q := by
      have hdeg' : R.natDegree ≤ (L - 1) * q + e * d + K := by omega
      omega
    have h5 : 10 * d + 4 ≤ M := by omega
    have h6 : 50 * d * q + 20 * q ≤ 5 * M * q := by nlinarith only [h5]
    nlinarith only [hdeg_le, h4, h6]
  have hM_pos : 0 < M := by omega
  have hfinal : (100 * Splus.card) * M ≤ (65 * q) * M := by linarith
  exact Nat.le_of_mul_le_mul_right hfinal hM_pos

/-- Bound on square values of a split squarefree polynomial over `ZMod q` (both odd and even `d`). -/
theorem stepanov_split_isSquare_bound {q : ℕ} [Fact q.Prime] (hq2 : q ≠ 2)
    (c₀ : ZMod q) (hc₀ : c₀ ≠ 0) (roots : Finset (ZMod q))
    (hd : 1 ≤ roots.card) (hq : 500 * roots.card ^ 2 ≤ q) :
    100 * (Finset.univ.filter (fun x : ZMod q =>
      IsSquare (c₀ * roots.prod (fun r => x - r)))).card ≤ 66 * q := by
  classical
  have hqprime : q.Prime := Fact.out
  have hq_odd : q % 2 = 1 := by
    rcases hqprime.eq_two_or_odd with rfl | h
    · exact absurd rfl hq2
    · exact h
  set e : ℕ := (q - 1) / 2 with he_def
  have hqe : 2 * e = q - 1 := by omega
  have he_pos : 1 ≤ e := by have := hqprime.two_le; omega
  let f : (ZMod q)[X] := C c₀ * roots.prod (fun r => X - C r)
  have hf_eval : ∀ x : ZMod q, f.eval x = c₀ * roots.prod (fun r => x - r) := fun x => by
    simp only [f, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X]
  have hf_deg : f.natDegree = roots.card := by
    dsimp only [f]
    rw [Polynomial.natDegree_C_mul hc₀,
      Polynomial.natDegree_prod_of_monic _ _ (fun r _ => Polynomial.monic_X_sub_C r)]
    simp only [Polynomial.natDegree_X_sub_C, Finset.sum_const, smul_eq_mul, mul_one]
  let Splus : Finset (ZMod q) := Finset.univ.filter (fun x : ZMod q => f.eval x ^ e = 1)
  have hSplus_le : 100 * Splus.card ≤ 65 * q := by
    rcases Nat.even_or_odd roots.card with hev | hodd
    · rcases hev with ⟨k, hk⟩
      have hne_roots : roots.Nonempty := Finset.card_pos.mp hd
      rcases hne_roots with ⟨r₁, hr₁⟩
      let roots' := roots.erase r₁
      have hcard' : roots'.card = roots.card - 1 := Finset.card_erase_of_mem hr₁
      have hodd' : Odd roots'.card := ⟨k - 1, by omega⟩
      let g : (ZMod q)[X] := C c₀ * roots'.prod (fun s => C (r₁ - s) * X + 1)
      have hlin_deg : ∀ s ∈ roots', (C (r₁ - s) * (X : (ZMod q)[X]) + 1).natDegree = 1 := by
        intro s hs
        exact natDegree_C_mul_X_add_one (sub_ne_zero.mpr (Finset.ne_of_mem_erase hs).symm)
      have hlin_ne : ∀ s ∈ roots', (C (r₁ - s) * (X : (ZMod q)[X]) + 1) ≠ 0 := by
        intro s hs h0
        have := hlin_deg s hs
        rw [h0, Polynomial.natDegree_zero] at this
        omega
      have hg_deg : g.natDegree = roots'.card := by
        dsimp only [g]
        rw [Polynomial.natDegree_C_mul hc₀, Polynomial.natDegree_prod _ _ hlin_ne]
        calc ∑ s ∈ roots', (C (r₁ - s) * (X : (ZMod q)[X]) + 1).natDegree
            = ∑ _s ∈ roots', 1 := Finset.sum_congr rfl hlin_deg
          _ = roots'.card := by simp
      have hg_odd : Odd g.natDegree := by rw [hg_deg]; exact hodd'
      have hqg : 500 * g.natDegree ^ 2 ≤ q := by
        rw [hg_deg, hcard']
        exact (Nat.mul_le_mul_left 500 (Nat.pow_le_pow_left (Nat.sub_le _ 1) 2)).trans hq
      let Gplus : Finset (ZMod q) := Finset.univ.filter (fun u : ZMod q => g.eval u ^ e = 1)
      have hGplus : 100 * Gplus.card ≤ 65 * q := stepanov_odd_qr_bound hq2 g hg_odd hqg
      have hcard_inj : Splus.card ≤ Gplus.card := by
        apply Finset.card_le_card_of_injOn (fun z : ZMod q => (z - r₁)⁻¹)
        · intro z hz
          have hfev : f.eval z ^ e = 1 := (Finset.mem_filter.mp hz).2
          have hzr₁ : z ≠ r₁ := by
            intro hzeq
            subst z
            have hf0 : f.eval r₁ = 0 := by
              rw [hf_eval, ← Finset.mul_prod_erase roots _ hr₁, sub_self, zero_mul, mul_zero]
            rw [hf0, zero_pow (by omega)] at hfev
            exact zero_ne_one hfev
          have hsub_ne : z - r₁ ≠ 0 := sub_ne_zero.mpr hzr₁
          set u : ZMod q := (z - r₁)⁻¹ with hu_def
          have hrel : f.eval z = (z - r₁) ^ roots.card * g.eval u := by
            rw [hf_eval, ← Finset.mul_prod_erase roots _ hr₁]
            have hterm : ∀ s ∈ roots', z - s = (z - r₁) * ((r₁ - s) * u + 1) := by
              intro s _
              dsimp only [u]
              field_simp [hsub_ne]
              ring
            calc c₀ * ((z - r₁) * roots'.prod (fun s => z - s))
                = c₀ * ((z - r₁) * roots'.prod (fun s => (z - r₁) * ((r₁ - s) * u + 1))) := by
                    congr 2; exact Finset.prod_congr rfl hterm
              _ = c₀ * ((z - r₁) * ((z - r₁) ^ roots'.card *
                    roots'.prod (fun s => (r₁ - s) * u + 1))) := by
                    rw [Finset.prod_mul_distrib, Finset.prod_const]
              _ = (z - r₁) ^ (roots'.card + 1) *
                    (c₀ * roots'.prod (fun s => (r₁ - s) * u + 1)) := by
                    rw [pow_succ']; ring
              _ = (z - r₁) ^ roots.card * g.eval u := by
                    rw [show roots'.card + 1 = roots.card by omega]
                    congr 1
                    simp only [g, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod,
                      Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one]
          have hpow1 : ((z - r₁) ^ roots.card) ^ e = 1 := by
            rw [show roots.card = 2 * k by omega, ← pow_mul,
              show 2 * k * e = (2 * e) * k by ring, hqe, pow_mul,
              ZMod.pow_card_sub_one_eq_one hsub_ne, one_pow]
          rw [hrel, mul_pow, hpow1, one_mul] at hfev
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfev⟩
        · intro z₁ _ z₂ _ heq
          have := congrArg Inv.inv heq
          simp only [inv_inv] at this
          exact sub_left_inj.mp this
      omega
    · rw [← hf_deg] at hodd hq
      exact stepanov_odd_qr_bound hq2 f hodd hq
  have hsub : Finset.univ.filter (fun x : ZMod q =>
      IsSquare (c₀ * roots.prod (fun r => x - r))) ⊆ Splus ∪ roots := by
    intro x hx
    rcases (Finset.mem_filter.mp hx).2 with ⟨y, hy⟩
    by_cases hy0 : y = 0
    · rw [hy0, mul_zero] at hy
      have hprod0 : roots.prod (fun r => x - r) = 0 := (mul_eq_zero.mp hy).resolve_left hc₀
      rcases Finset.prod_eq_zero_iff.mp hprod0 with ⟨r, hr, hxr⟩
      rw [sub_eq_zero.mp hxr]
      exact Finset.mem_union_right _ hr
    · apply Finset.mem_union_left
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _, ?_⟩
      rw [hf_eval, hy, ← sq, ← pow_mul, hqe]
      exact ZMod.pow_card_sub_one_eq_one hy0
  have hcard_le : (Finset.univ.filter (fun x : ZMod q =>
      IsSquare (c₀ * roots.prod (fun r => x - r)))).card ≤ Splus.card + roots.card :=
    (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  have hd_q : 100 * roots.card ≤ q := by nlinarith
  nlinarith

/-- Specialization to the factorial-shift polynomial `a * t * c! * prod_{i != j} (x - i)`. -/
theorem stepanov_nat_shifted_prod_isSquare_bound
    (q a t c ℓ j : ℕ) [NeZero q] (hq_prime : q.Prime) (hq2 : q ≠ 2)
    (ha : 1 ≤ a) (ht : 1 ≤ t) (hℓ : 2 ≤ ℓ) (hj : j < ℓ)
    (haq : a < q) (htq : t < q) (hcq : c < q) (hℓq : ℓ ≤ q)
    (hqd : 500 * (ℓ - 1) ^ 2 ≤ q) :
    [DecidablePred (fun x : ZMod q =>
      IsSquare (((a * t * c.factorial : ℕ) : ZMod q) *
        ((Finset.range ℓ).erase j).prod (fun i => x - (i : ZMod q))))] →
    ((Finset.univ.filter (fun x : ZMod q =>
      IsSquare (((a * t * c.factorial : ℕ) : ZMod q) *
        ((Finset.range ℓ).erase j).prod (fun i => x - (i : ZMod q))))).card : ℝ) ≤
      (66 / 100 : ℝ) * (q : ℝ) := by
  intro inst
  have : Fact q.Prime := ⟨hq_prime⟩
  let c₀ : ZMod q := ((a * t * c.factorial : ℕ) : ZMod q)
  have hc₀ : c₀ ≠ 0 := by
    intro hz
    have hdvd : q ∣ a * t * c.factorial := (ZMod.natCast_eq_zero_iff _ _).mp hz
    rcases hq_prime.dvd_mul.mp hdvd with hat | hfac
    · rcases hq_prime.dvd_mul.mp hat with hda | hdt
      · exact absurd (Nat.le_of_dvd ha hda) (by omega)
      · exact absurd (Nat.le_of_dvd ht hdt) (by omega)
    · exact absurd (prime_dvd_factorial_le hq_prime hfac) (by omega)
  let roots : Finset (ZMod q) := ((Finset.range ℓ).erase j).image (fun i : ℕ => (i : ZMod q))
  have hinj : Set.InjOn (fun i : ℕ => (i : ZMod q)) (((Finset.range ℓ).erase j) : Set ℕ) := by
    intro i₁ hi₁ i₂ hi₂ heq
    have h₁ : i₁ < q := (Finset.mem_range.mp (Finset.mem_of_mem_erase hi₁)).trans_le hℓq
    have h₂ : i₂ < q := (Finset.mem_range.mp (Finset.mem_of_mem_erase hi₂)).trans_le hℓq
    have hmod := congrArg ZMod.val heq
    rw [ZMod.val_natCast_of_lt h₁, ZMod.val_natCast_of_lt h₂] at hmod
    exact hmod
  have hroots_card : roots.card = ℓ - 1 := by
    rw [Finset.card_image_of_injOn hinj, Finset.card_erase_of_mem (Finset.mem_range.mpr hj),
      Finset.card_range]
  have hprod_eq : ∀ x : ZMod q,
      roots.prod (fun r => x - r) =
        ((Finset.range ℓ).erase j).prod (fun i => x - (i : ZMod q)) := fun x =>
    Finset.prod_image hinj
  have hnat := stepanov_split_isSquare_bound hq2 c₀ hc₀ roots
    (by omega) (by rw [hroots_card]; exact hqd)
  have hcard_le : ∀ {inst : DecidablePred (fun x : ZMod q =>
      IsSquare (((a * t * c.factorial : ℕ) : ZMod q) *
        ((Finset.range ℓ).erase j).prod (fun i => x - (i : ZMod q))))},
      (@Finset.filter _ _ inst Finset.univ).card ≤
        (Finset.univ.filter (fun x : ZMod q =>
          IsSquare (c₀ * roots.prod (fun r => x - r)))).card := by
    intro inst
    apply Finset.card_le_card
    intro x hx
    rw [Finset.mem_filter] at hx ⊢
    exact ⟨Finset.mem_univ _, by simpa only [hprod_eq] using hx.2⟩
  have hcard_r : ((@Finset.filter _ _ inst Finset.univ).card : ℝ) ≤
      ((Finset.univ.filter (fun x : ZMod q =>
        IsSquare (c₀ * roots.prod (fun r => x - r)))).card : ℝ) :=
    Nat.cast_le.mpr hcard_le
  have hr : (100 : ℝ) * ((Finset.univ.filter (fun x : ZMod q =>
      IsSquare (c₀ * roots.prod (fun r => x - r)))).card : ℝ) ≤ 66 * (q : ℝ) := by
    exact_mod_cast hnat
  linarith

end Stepanov

end Conjectures.Erdos.P374Aux
