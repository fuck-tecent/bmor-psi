import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.SplitIfs
import Mathlib.NumberTheory.SumPrimeReciprocals
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Cast.Field
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Tactic
import Mathlib.Data.Nat.Squarefree
import Mathlib.Order.Interval.Finset.Nat


open Finset

namespace X08Algebra

theorem powerset_sum (S : Finset ℕ) (x : ℝ) :
    (∑ A ∈ S.powerset, x ^ A.card) = (1 + x) ^ S.card := by
  simpa using (Finset.prod_one_add (s := S) (f := fun _ => x)).symm

theorem subset_sum (P S : Finset ℕ) (hSP : S ⊆ P) (x : ℝ) :
    (∑ A ∈ P.powerset, if A ⊆ S then x ^ A.card else 0) =
      (1 + x) ^ S.card := by
  rw [← powerset_sum S x, ← Finset.sum_filter]
  congr 1
  ext A
  simp only [mem_filter, mem_powerset]
  exact ⟨fun h => h.2, fun h => ⟨h.trans hSP, h⟩⟩

theorem damped_identity (I P : Finset ℕ) (S : ℕ → Finset ℕ)
    (hSP : ∀ i ∈ I, S i ⊆ P) (w : ℕ → ℝ) (x : ℝ) :
    (∑ i ∈ I, w i * (1 + x) ^ (S i).card) =
      ∑ A ∈ P.powerset, x ^ A.card * ∑ i ∈ I, if A ⊆ S i then w i else 0 := by
  simp_rw [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro i hi
  rw [← subset_sum P (S i) (hSP i hi) x, mul_sum]
  apply sum_congr rfl
  intro A hA
  split_ifs <;> ring

theorem law_l1 (I : Finset ℕ) (a b : ℕ → ℝ)
    (ha : ∀ i ∈ I, 0 ≤ a i) (hb : ∀ i ∈ I, 0 ≤ b i)
    (hsa : ∑ i ∈ I, a i = 1) (hsb : ∑ i ∈ I, b i = 1) :
    (∑ i ∈ I, |a i - b i|) ≤ 2 := by
  calc
    _ ≤ ∑ i ∈ I, (a i + b i) := sum_le_sum fun i hi => by
      simpa [abs_of_nonneg (ha i hi), abs_of_nonneg (hb i hi)] using
        abs_sub (a i) (b i)
    _ = 2 := by rw [sum_add_distrib, hsa, hsb]; norm_num

theorem empty_gap_bound (I : Finset ℕ) (S : ℕ → Finset ℕ)
    (w : ℕ → ℝ) (z : ℝ) (hz : 0 ≤ z) (hz1 : z ≤ 1)
    (hw : (∑ i ∈ I, |w i|) ≤ 2) :
    |∑ i ∈ I, if S i = ∅ then w i else 0| ≤
      |∑ i ∈ I, w i * z ^ (S i).card| + 2 * z := by
  have he : |(∑ i ∈ I, if S i = ∅ then w i else 0) -
      ∑ i ∈ I, w i * z ^ (S i).card| ≤ 2 * z := by
    rw [← sum_sub_distrib]
    calc
      _ ≤ ∑ i ∈ I, |(if S i = ∅ then w i else 0) -
          w i * z ^ (S i).card| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ i ∈ I, |w i| * z := by
        apply sum_le_sum
        intro i hi
        by_cases hs : S i = ∅
        · simp [hs, mul_nonneg (abs_nonneg _) hz]
        · simp only [hs, ite_false, zero_sub, abs_neg, abs_mul,
            abs_of_nonneg (pow_nonneg hz _)]
          apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
          simpa using pow_le_pow_of_le_one hz hz1
            (card_pos.mpr (nonempty_iff_ne_empty.mpr hs))
      _ = (∑ i ∈ I, |w i|) * z := (sum_mul ..).symm
      _ ≤ 2 * z := mul_le_mul_of_nonneg_right hw hz
  linarith [abs_sub_abs_le_abs_sub
    (∑ i ∈ I, if S i = ∅ then w i else 0)
    (∑ i ∈ I, w i * z ^ (S i).card)]

theorem parity_split (I : Finset ℕ) (S : ℕ → Finset ℕ) (w : ℕ → ℝ)
    (A : Finset ℕ) :
    (∑ i ∈ I, if A ⊆ S i then w i else 0) =
      (∑ i ∈ I, if A ⊆ S i ∧ (S i).card % 2 = 0 then w i else 0) +
      (∑ i ∈ I, if A ⊆ S i ∧ (S i).card % 2 = 1 then w i else 0) := by
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro i hi
  have h := Nat.mod_lt (S i).card (by decide : 0 < 2)
  by_cases hA : A ⊆ S i <;>
    rcases (show (S i).card % 2 = 0 ∨ (S i).card % 2 = 1 by omega) with h0 | h0 <;>
      simp [hA, h0]

theorem reading_bound (I P : Finset ℕ) (S : ℕ → Finset ℕ)
    (hSP : ∀ i ∈ I, S i ⊆ P) (w : ℕ → ℝ)
    (z D : ℝ) (hz : 0 ≤ z) (hz1 : z ≤ 1)
    (hr : ∀ A ∈ P.powerset, ∀ j < 2,
      |∑ i ∈ I, if A ⊆ S i ∧ (S i).card % 2 = j then w i else 0| ≤ D) :
    |∑ i ∈ I, w i * z ^ (S i).card| ≤
      2 * D * ∑ A ∈ P.powerset.filter (fun A => ∃ i ∈ I, A ⊆ S i),
        (1-z)^A.card := by
  classical
  let Q := P.powerset.filter (fun A => ∃ i ∈ I, A ⊆ S i)
  have hdamp := damped_identity I P S hSP w (-(1-z))
  have hbase : (1 : ℝ) + -(1-z) = z := by ring
  rw [hbase] at hdamp
  rw [hdamp]
  have hs : (∑ A ∈ P.powerset, (-(1-z))^A.card *
      ∑ i ∈ I, if A ⊆ S i then w i else 0) =
      ∑ A ∈ Q, (-(1-z))^A.card *
      ∑ i ∈ I, if A ⊆ S i then w i else 0 := by
    symm
    apply sum_subset (filter_subset ..)
    intro A hA hn
    have hnone : ¬ ∃ i ∈ I, A ⊆ S i := by
      intro he
      exact hn (mem_filter.mpr ⟨hA, he⟩)
    have hzero : (∑ i ∈ I, if A ⊆ S i then w i else 0) = 0 := by
      apply sum_eq_zero
      intro i hi
      exact ite_eq_right (fun h => hnone ⟨i, hi, h⟩)
    rw [hzero, mul_zero]
  rw [hs]
  calc
    _ ≤ ∑ A ∈ Q, |(-(1-z))^A.card *
        ∑ i ∈ I, if A ⊆ S i then w i else 0| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ A ∈ Q, (1-z)^A.card * (2*D) := by
      apply sum_le_sum
      intro A hA
      have hAP : A ∈ P.powerset := (mem_filter.mp hA).1
      rw [abs_mul, abs_pow, abs_neg, abs_of_nonneg (sub_nonneg.mpr hz1)]
      apply mul_le_mul_of_nonneg_left _ (pow_nonneg (sub_nonneg.mpr hz1) _)
      rw [parity_split I S w A]
      exact (abs_add_le _ _).trans (by linarith [hr A hAP 0 (by decide), hr A hAP 1 (by decide)])
    _ = 2 * D * ∑ A ∈ Q, (1-z)^A.card := by rw [← sum_mul, mul_comm]

theorem gap_reading_bound (I P : Finset ℕ) (S : ℕ → Finset ℕ)
    (hSP : ∀ i ∈ I, S i ⊆ P) (w : ℕ → ℝ)
    (z D : ℝ) (hz : 0 ≤ z) (hz1 : z ≤ 1)
    (hw : (∑ i ∈ I, |w i|) ≤ 2)
    (hr : ∀ A ∈ P.powerset, ∀ j < 2,
      |∑ i ∈ I, if A ⊆ S i ∧ (S i).card % 2 = j then w i else 0| ≤ D) :
    |∑ i ∈ I, if S i = ∅ then w i else 0| ≤
      2 * D * ∑ A ∈ P.powerset.filter (fun A => ∃ i ∈ I, A ⊆ S i),
        (1-z)^A.card + 2*z := by
  exact (empty_gap_bound I S w z hz hz1 hw).trans
    (add_le_add (reading_bound I P S hSP w z D hz hz1 hr) le_rfl)


end X08Algebra


open Finset

namespace X08Algebra

theorem product_decay_bound {ι : Type*} (s : Finset ι) (u : ι → ℝ)
    (hu0 : ∀ i ∈ s, 0 ≤ u i) (hu1 : ∀ i ∈ s, u i ≤ 1) :
    (∏ i ∈ s, (1 - u i)) * (1 + ∑ i ∈ s, u i) ≤ 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have h0 : ∀ i ∈ s, 0 ≤ u i := fun i hi => hu0 i (mem_insert_of_mem hi)
    have h1 : ∀ i ∈ s, u i ≤ 1 := fun i hi => hu1 i (mem_insert_of_mem hi)
    have ha0 := hu0 a (mem_insert_self a s)
    have ha1 := hu1 a (mem_insert_self a s)
    have hp : 0 ≤ ∏ i ∈ s, (1 - u i) := prod_nonneg fun i hi => sub_nonneg.mpr (h1 i hi)
    have hs : 0 ≤ ∑ i ∈ s, u i := sum_nonneg h0
    have ih' := ih h0 h1
    rw [prod_insert ha, sum_insert ha]
    have hx : (1 - u a) * (1 + (u a + ∑ i ∈ s, u i)) ≤
        1 + ∑ i ∈ s, u i := by nlinarith [mul_nonneg ha0 hs, sq_nonneg (u a)]
    calc
      _ = (∏ i ∈ s, (1 - u i)) *
          ((1 - u a) * (1 + (u a + ∑ i ∈ s, u i))) := by ring
      _ ≤ (∏ i ∈ s, (1 - u i)) * (1 + ∑ i ∈ s, u i) :=
        mul_le_mul_of_nonneg_left hx hp
      _ ≤ 1 := ih'

theorem prime_reciprocals_unbounded (B : ℝ) :
    ∃ R : Finset ℕ, (∀ p ∈ R, Nat.Prime p) ∧ B < ∑ p ∈ R, (1 / (p : ℝ)) := by
  classical
  have h : ∃ R : Finset Nat.Primes, B < ∑ p ∈ R, (1 / (p : ℝ)) := by
    by_contra hn
    push Not at hn
    exact Nat.Primes.not_summable_one_div
      (summable_of_sum_le (fun p => by positivity) hn)
  obtain ⟨R, hR⟩ := h
  refine ⟨R.image (fun p : Nat.Primes => (p : ℕ)), ?_, ?_⟩
  · intro p hp
    obtain ⟨q, hq, rfl⟩ := mem_image.mp hp
    exact q.property
  · rw [sum_image]
    · exact hR
    · intro a ha b hb hab
      exact Subtype.ext hab

theorem exists_small_prime_product (z ε : ℝ) (hz : 0 < z) (hz1 : z ≤ 1)
    (hε : 0 < ε) :
    ∃ R : Finset ℕ, (∀ p ∈ R, Nat.Prime p) ∧
      (∏ p ∈ R, (1 - z / (p : ℝ))) < ε := by
  obtain ⟨R, hR, hsum⟩ := prime_reciprocals_unbounded (1 / ε / z)
  have hp0 : ∀ p ∈ R, 0 ≤ z / (p : ℝ) := fun p hp =>
    div_nonneg hz.le (Nat.cast_nonneg _)
  have hp1 : ∀ p ∈ R, z / (p : ℝ) ≤ 1 := by
    intro p hp
    have hpp : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (hR p hp).one_lt.le
    exact (div_le_one (lt_of_lt_of_le zero_lt_one hpp)).mpr (hz1.trans hpp)
  have hprod := product_decay_bound R (fun p => z / (p : ℝ)) hp0 hp1
  have hsum' : 1 / ε < ∑ p ∈ R, z / (p : ℝ) := by
    have hh := (div_lt_iff₀ hz).mp hsum
    simpa [div_eq_mul_inv, mul_sum, mul_comm, mul_left_comm, mul_assoc] using hh
  refine ⟨R, hR, ?_⟩
  by_contra hn
  have hεp : ε ≤ ∏ p ∈ R, (1 - z / (p : ℝ)) := le_of_not_gt hn
  have hs0 : 0 ≤ ∑ p ∈ R, z / (p : ℝ) := sum_nonneg hp0
  have hmul := mul_le_mul_of_nonneg_right hεp (show 0 ≤ 1 + ∑ p ∈ R, z / (p : ℝ) by linarith)
  have hi : ε * (1 / ε) = 1 := by field_simp
  nlinarith


end X08Algebra


namespace X08DivisorAverage

open Finset

theorem prime_prod_dvd_iff (R : Finset ℕ) (hR : ∀ p ∈ R, Nat.Prime p) (n : ℕ) :
    (∏ p ∈ R, p) ∣ n ↔ ∀ p ∈ R, p ∣ n := by
  constructor
  · intro h p hp
    exact (dvd_prod_of_mem (fun p : ℕ => p) hp).trans h
  · intro h
    apply R.prod_dvd_of_isRelPrime ?_ h
    intro p hp q hq hpq
    exact Nat.coprime_iff_isRelPrime.mp ((Nat.coprime_primes (hR p hp) (hR q hq)).mpr hpq)

theorem indicator_product (R : Finset ℕ) (hR : ∀ p ∈ R, Nat.Prime p)
    (n : ℕ) (x : ℝ) :
    (∏ p ∈ R, if p ∣ n then x else 0) =
      if (∏ p ∈ R, p) ∣ n then x^R.card else 0 := by
  simp only [prod_ite_zero, prime_prod_dvd_iff R hR n, prod_const]

theorem multiples_weight (L d : ℕ) (hd : d ∣ L) (x : ℝ) :
    (∑ n ∈ Ioc 0 L, if d ∣ n then x else 0) = (L:ℝ)/d*x := by
  rw [← sum_filter, sum_const, nsmul_eq_mul, Nat.Ioc_filter_dvd_card_eq_div,
    Nat.cast_div_charZero hd]

theorem divisor_average (R : Finset ℕ) (hR : ∀ p ∈ R, Nat.Prime p)
    (L : ℕ) (hL : (∏ p ∈ R, p) ∣ L) (x : ℝ) :
    (∑ n ∈ Ioc 0 L, ∏ p ∈ R, (1 + if p ∣ n then x else 0)) =
      (L:ℝ)*∏ p ∈ R, (1+x/(p:ℝ)) := by
  simp_rw [prod_one_add]
  rw [sum_comm, mul_sum]
  apply sum_congr rfl
  intro A hA
  have hAR := mem_powerset.mp hA
  have hprime : ∀ p ∈ A, Nat.Prime p := fun p hp => hR p (hAR hp)
  have hd : (∏ p ∈ A, p) ∣ L :=
    (prod_dvd_prod_of_subset A R (fun p : ℕ => p) hAR).trans hL
  simp_rw [indicator_product A hprime]
  rw [multiples_weight L _ hd, prod_div_distrib, prod_const]
  push_cast
  ring

theorem weighted_prime_count_average (R : Finset ℕ) (hR : ∀ p ∈ R, Nat.Prime p)
    (L : ℕ) (hL : (∏ p ∈ R, p) ∣ L) (z : ℝ) :
    (∑ n ∈ Ioc 0 L, (1-z)^(R.filter (fun p => p ∣ n)).card) =
      (L:ℝ)*∏ p ∈ R, (1-z/(p:ℝ)) := by
  have he (n : ℕ) : (∏ p ∈ R, (1 + if p ∣ n then -z else 0)) =
      (1-z)^(R.filter (fun p => p ∣ n)).card := by
    have ht (p : ℕ) : (1:ℝ) + (if p ∣ n then -z else 0) =
        if p ∣ n then 1-z else 1 := by split_ifs <;> ring
    simp_rw [ht]
    rw [prod_ite]
    simp
  have havg := divisor_average R hR L hL (-z)
  simp_rw [he] at havg
  simpa only [neg_div, sub_eq_add_neg] using havg


end X08DivisorAverage


open Finset

namespace X08Attainable

noncomputable def attainable (P I : Finset ℕ) : Finset (Finset ℕ) := by
  classical
  exact P.powerset.filter fun A => ∃ n ∈ I, A ⊆ P.filter (fun p => p ∣ n)

theorem mem_attainable {P I A : Finset ℕ} :
    A ∈ attainable P I ↔ A ⊆ P ∧ ∃ n ∈ I, A ⊆ P.filter (fun p => p ∣ n) := by
  classical
  simp [attainable]

theorem primeFactors_prod (A : Finset ℕ) (hA : ∀ p ∈ A, Nat.Prime p) :
    (∏ p ∈ A, p).primeFactors = A := Nat.primeFactors_prod hA

theorem squarefree_prod (A : Finset ℕ) (hA : ∀ p ∈ A, Nat.Prime p) :
    Squarefree (∏ p ∈ A, p) := by
  have h := Nat.squarefree_prod_primeFactors (∏ p ∈ A, p)
  rwa [primeFactors_prod A hA] at h

theorem prod_injective (P : Finset ℕ) (hP : ∀ p ∈ P, Nat.Prime p) :
    Set.InjOn (fun A : Finset ℕ => ∏ p ∈ A, p) (P.powerset : Set (Finset ℕ)) := by
  intro A hA B hB heq
  have hAP := mem_powerset.mp hA
  have hBP := mem_powerset.mp hB
  have h := congrArg Nat.primeFactors heq
  simpa only [primeFactors_prod A (fun p hp => hP p (hAP hp)),
    primeFactors_prod B (fun p hp => hP p (hBP hp))] using h

theorem attainable_prod_injective (P I : Finset ℕ) (hP : ∀ p ∈ P, Nat.Prime p) :
    Set.InjOn (fun A : Finset ℕ => ∏ p ∈ A, p) (attainable P I : Set (Finset ℕ)) := by
  intro A hA B hB heq
  exact prod_injective P hP (mem_powerset.mpr (mem_attainable.mp hA).1)
    (mem_powerset.mpr (mem_attainable.mp hB).1) heq

theorem attainable_prod_bounds (P I : Finset ℕ) (L : ℕ)
    (hP : ∀ p ∈ P, Nat.Prime p) (hI : I ⊆ Ioc 0 L)
    {A : Finset ℕ} (hA : A ∈ attainable P I) :
    1 ≤ (∏ p ∈ A, p) ∧ (∏ p ∈ A, p) ≤ L := by
  obtain ⟨hAP, n, hn, hAn⟩ := mem_attainable.mp hA
  have hnL := mem_Ioc.mp (hI hn)
  have hprime : ∀ p ∈ A, Nat.Prime p := fun p hp => hP p (hAP hp)
  have hpos : 0 < ∏ p ∈ A, p := prod_pos fun p hp => (hprime p hp).pos
  have hfac : A ⊆ n.primeFactors := by
    intro p hp
    exact (hprime p hp).mem_primeFactors (mem_filter.mp (hAn hp)).2 hnL.1.ne'
  have hdvd : (∏ p ∈ A, p) ∣ n :=
    (prod_dvd_prod_of_subset A n.primeFactors (fun p : ℕ => p) hfac).trans
      (Nat.prod_primeFactors_dvd n)
  exact ⟨hpos, (Nat.le_of_dvd hnL.1 hdvd).trans hnL.2⟩

theorem prime_divisor_filter_subset (A R : Finset ℕ)
    (hA : ∀ p ∈ A, Nat.Prime p) (hR : ∀ p ∈ R, Nat.Prime p) :
    R.filter (fun p => p ∣ ∏ a ∈ A, a) ⊆ A := by
  intro p hp
  obtain ⟨hpR, hpdvd⟩ := mem_filter.mp hp
  have hpos : 0 < ∏ a ∈ A, a := prod_pos fun a ha => (hA a ha).pos
  have hmem := (hR p hpR).mem_primeFactors hpdvd hpos.ne'
  rwa [primeFactors_prod A hA] at hmem

theorem weight_le (A R : Finset ℕ)
    (hA : ∀ p ∈ A, Nat.Prime p) (hR : ∀ p ∈ R, Nat.Prime p)
    (q : ℝ) (hq : 0 ≤ q) (hq1 : q ≤ 1) :
    q ^ A.card ≤ q ^ (R.filter (fun p => p ∣ ∏ a ∈ A, a)).card := by
  exact pow_le_pow_of_le_one hq hq1
    (card_le_card (prime_divisor_filter_subset A R hA hR))

theorem weighted_sum_le (P I R : Finset ℕ) (L : ℕ)
    (hP : ∀ p ∈ P, Nat.Prime p) (hI : I ⊆ Ioc 0 L)
    (hR : ∀ p ∈ R, Nat.Prime p) (q : ℝ) (hq : 0 ≤ q) (hq1 : q ≤ 1) :
    (∑ A ∈ attainable P I, q ^ A.card) ≤
      ∑ n ∈ Ioc 0 L, q ^ (R.filter (fun p => p ∣ n)).card := by
  classical
  apply sum_le_sum_of_injOn (fun A : Finset ℕ => ∏ p ∈ A, p)
    (attainable_prod_injective P I hP)
  · intro n hn
    obtain ⟨A, hA, rfl⟩ := mem_image.mp hn
    have hb := attainable_prod_bounds P I L hP hI hA
    exact mem_Ioc.mpr hb
  · intro A hA
    exact weight_le A R (fun p hp => hP p ((mem_attainable.mp hA).1 hp))
      hR q hq hq1
  · intro n hn hnot
    exact pow_nonneg hq _

theorem weighted_sum_le_of_pos (P I R : Finset ℕ) (L : ℕ)
    (hP : ∀ p ∈ P, Nat.Prime p) (hI : I ⊆ Ioc 0 L)
    (hR : ∀ p ∈ R, Nat.Prime p) (q : ℝ) (hq : 0 < q) (hq1 : q < 1) :
    (∑ A ∈ attainable P I, q ^ A.card) ≤
      ∑ n ∈ Ioc 0 L, q ^ (R.filter (fun p => p ∣ n)).card :=
  weighted_sum_le P I R L hP hI hR q hq.le hq1.le


end X08Attainable

open Finset

theorem Conjectures.Cuts.Refutee82524846b1c40ebb80daa89 : ¬ (open scoped Classical in
∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∃ T : ℕ, 1 ≤ T ∧ ∀ N : ℕ, T ≤ N →
 let I := (Finset.Ioc N (2*N)).filter Squarefree
 let P := (Finset.Icc 1 N).filter fun p => Nat.Prime p ∧ p^4 ≤ N
 let S := fun n : ℕ => P.filter fun p => p ∣ n
 let law := fun a : ℕ → ℝ => (∀ i ∈ I, 0 ≤ a i) ∧ (∑ i ∈ I, a i) = 1
 let gap := fun (a b : ℕ → ℝ) (F : Finset ℕ → Prop) =>
  |∑ i ∈ I, if F (S i) then a i-b i else 0|
 let ok := fun a b => law a ∧ law b ∧ 1/100 ≤ gap a b (fun s => s = ∅)
 let g := fun a b A j => gap a b (fun s => A ⊆ s ∧ s.card % 2 = j)
 (∀ a b, ok a b → ∃ A ∈ P.powerset, ∃ j < 2, c/(N:ℝ) ≤ g a b A j) ∧
 ∃ a b, ok a b ∧ ∀ A ∈ P.powerset, ∀ j < 2, g a b A j ≤ C/(N:ℝ)) := by
  classical
  rintro ⟨c, C, hc, hC, T, hT, hAll⟩
  obtain ⟨R, hR, hprod⟩ := X08Algebra.exists_small_prime_product
    (1/1000) (1/(1000*C)) (by norm_num) (by norm_num) (by positivity)
  let K := ∏ p ∈ R, p
  have hK : 0 < K := prod_pos fun p hp => (hR p hp).pos
  let N := K * (T+1)
  have hN : 0 < N := Nat.mul_pos hK (by omega)
  have hTN : T ≤ N := by dsimp [N]; nlinarith
  have hNR : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  have hdiv : (∏ p ∈ R, p) ∣ 2*N := by
    refine ⟨2*(T+1), ?_⟩
    dsimp [N, K]
    ring
  let I := (Ioc N (2*N)).filter Squarefree
  let P := (Icc 1 N).filter fun p => Nat.Prime p ∧ p^4 ≤ N
  let S := fun n : ℕ => P.filter fun p => p ∣ n
  obtain ⟨a, b, ⟨ha, hb, hgap⟩, hr⟩ := (hAll N hTN).2
  have hSP : ∀ i ∈ I, S i ⊆ P := fun i _ => filter_subset ..
  have hP : ∀ p ∈ P, Nat.Prime p := fun p hp => (mem_filter.mp hp).2.1
  have hI : I ⊆ Ioc 0 (2*N) := by
    intro n hn
    have hn' := mem_Ioc.mp (mem_filter.mp hn).1
    exact mem_Ioc.mpr ⟨by omega, hn'.2⟩
  have hw := X08Algebra.law_l1 I a b ha.1 hb.1 ha.2 hb.2
  have hr' : ∀ A ∈ P.powerset, ∀ j < 2,
      |∑ i ∈ I, if A ⊆ S i ∧ (S i).card % 2 = j then a i-b i else 0| ≤ C/(N:ℝ) := by
    intro A hA j hj
    convert hr A hA j hj using 1
    congr 2
    funext i
    split_ifs <;> rfl
  have hG := X08Algebra.gap_reading_bound I P S hSP (fun i => a i-b i)
    (1/1000) (C/(N:ℝ)) (by norm_num) (by norm_num) hw hr'
  have hA := X08Attainable.weighted_sum_le P I R (2*N) hP hI hR
    (1-(1/1000:ℝ)) (by norm_num) (by norm_num)
  rw [X08DivisorAverage.weighted_prime_count_average R hR (2*N) hdiv (1/1000)] at hA
  change (∑ A ∈ P.powerset.filter (fun A => ∃ i ∈ I, A ⊆ S i),
      (1-(1/1000:ℝ))^A.card) ≤
    ((2*N : ℕ):ℝ) * ∏ p ∈ R, (1-(1/1000:ℝ)/(p:ℝ)) at hA
  have hD : 0 ≤ 2*(C/(N:ℝ)) := by positivity
  have hbound := mul_le_mul_of_nonneg_left hA hD
  have heq : 2*(C/(N:ℝ)) *
      (((2*N : ℕ):ℝ) * ∏ p ∈ R, (1-(1/1000:ℝ)/(p:ℝ))) =
      4*C*(∏ p ∈ R, (1-(1/1000:ℝ)/(p:ℝ))) := by
    push_cast
    field_simp
    <;> ring
  rw [heq] at hbound
  have hsmall := mul_lt_mul_of_pos_left hprod (show 0 < 4*C by positivity)
  have hcanc : 4*C*(1/(1000*C)) = (4/1000:ℝ) := by field_simp <;> ring
  rw [hcanc] at hsmall
  have hgap' : (1/100:ℝ) ≤ |∑ i ∈ I, if S i = ∅ then a i-b i else 0| := by
    convert hgap using 1
    congr 2
    funext i
    split_ifs <;> rfl
  linarith

