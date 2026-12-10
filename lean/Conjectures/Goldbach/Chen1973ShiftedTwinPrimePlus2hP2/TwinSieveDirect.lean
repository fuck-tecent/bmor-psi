import Mathlib
import Conjectures.Goldbach.ChenProgressionsNThirtieth.Core
import Conjectures.Goldbach.ChenProgressionsNThirtieth.BjsBridge
import Conjectures.Goldbach.ChenProgressionsNThirtieth.ExceptionalModuli
import Conjectures.Goldbach.ChenProgressionsNThirtieth.PrimeBV
import Conjectures.Goldbach.ChenProgressionsNThirtieth.Mertens
import Conjectures.Goldbach.ChenProgressionsNThirtieth.SieveDirectAux
import Conjectures.Goldbach.Chen1973ShiftedTwinPrimePlus2hP2.TwinCore

open scoped BigOperators Classical
open Finset Filter MeasureTheory BuchstabSwitching ChenCore BjsBridge ChenMertens SieveDirect

namespace ChenTwin2h

private lemma cutR_le_of_le_tw {a b : ℕ} (hab : a ≤ b) (hb : b ≤ 9) : cutR a ≤ cutR b := by
  induction b, hab using Nat.le_induction with
  | base => exact le_rfl
  | succ k _ ih => exact (ih (by omega)).trans (cutR_lt_succ (by omega)).le

private lemma find?_range_eq_some_tw {n i : ℕ} {f : ℕ → Bool}
    (hi : i < n) (hfi : f i = true) (hprev : ∀ j < i, f j = false) :
    (List.range n).find? f = some i := by
  induction n with
  | zero => omega
  | succ m ih =>
    rw [List.range_succ, List.find?_append]
    by_cases him : i < m
    · rw [ih him]; rfl
    · have : i = m := by omega
      subst this
      have hnone : (List.range i).find? f = none :=
        List.find?_eq_none.mpr fun j hj => by simp [hprev j (List.mem_range.mp hj)]
      simp [hnone, hfi]

private lemma binOf_eq_iff_tw {N p i : ℕ} (hN : 2 ≤ N) (hi : i < 9) :
    binOf N p = i ↔ (N : ℝ) ^ cutR i ≤ (p : ℝ) ∧ (p : ℝ) < (N : ℝ) ^ cutR (i + 1) := by
  have hN1 : (1 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 1 < N)
  unfold binOf
  constructor
  · intro hbin
    cases hfind : (List.range 9).find? (fun j =>
        decide ((N : ℝ) ^ cutR j ≤ (p : ℝ) ∧ (p : ℝ) < (N : ℝ) ^ cutR (j + 1))) with
    | none => rw [hfind] at hbin; simp at hbin; omega
    | some j =>
      rw [hfind] at hbin; simp at hbin; subst hbin
      have hs := List.find?_some hfind
      exact of_decide_eq_true hs
  · intro hp
    have hfind : (List.range 9).find? (fun j =>
        decide ((N : ℝ) ^ cutR j ≤ (p : ℝ) ∧ (p : ℝ) < (N : ℝ) ^ cutR (j + 1))) = some i :=
      find?_range_eq_some_tw hi (decide_eq_true hp) fun j hj => decide_eq_false fun hjp => by
        have hpow := Real.rpow_le_rpow_of_exponent_le hN1.le
          (cutR_le_of_le_tw (a := j + 1) (b := i) (by omega) (by omega))
        linarith [hp.1, hjp.2]
    rw [hfind]; rfl

private lemma count_occVec_eq_card_filter_tw (N m i : ℕ) :
    (occVec N m).count i = (m.primeFactors.filter (fun p => binOf N p = i)).card := by
  unfold occVec
  rw [(List.mergeSort_perm _ _).count_eq]
  have hcnt : ∀ l : List ℕ, (l.map (binOf N)).count i =
      (l.filter (fun x => decide (binOf N x = i))).length := fun l => by
    induction l with
    | nil => simp
    | cons a t ih =>
      simp only [List.map_cons, List.count_cons, List.filter_cons, ih]
      by_cases h0 : binOf N a = i <;> simp [h0, beq_false_of_ne]
  rw [hcnt, ← List.toFinset_card_of_nodup ((nodup_toList m.primeFactors).filter _)]
  congr 1; ext p; simp

private lemma foldl_mul_range9_tw (f : ℕ → ℕ) :
    (List.range 9).foldl (fun acc i => acc * f i) 1 = ∏ i ∈ range 9, f i := by
  have haux : ∀ n a, (List.range n).foldl (fun acc i => acc * f i) a = a * ∏ i ∈ range n, f i := by
    intro n; induction n with
    | zero => intro a; simp
    | succ k ih => intro a; rw [List.range_succ, List.foldl_append, ih, List.foldl_cons, List.foldl_nil,
        prod_range_succ, mul_assoc]
  simpa using haux 9 1

private lemma nat_mul_descFactorial_pred_tw (n k : ℕ) :
    n * Nat.descFactorial (n - 1) k = Nat.descFactorial n (k + 1) := by
  cases n with
  | zero => simp
  | succ m =>
    simp only [Nat.add_sub_cancel]
    induction k with
    | zero => simp
    | succ r ih =>
      rw [Nat.descFactorial_succ, Nat.descFactorial_succ, show m + 1 - (r + 1) = m - r by omega, ← ih]; ring

private noncomputable def markedTupleIndTw (N : ℕ) : List ℕ → Finset ℕ → ℕ → ℕ
  | [], _, _ => 1
  | i :: rest, used, m =>
      ∑ p ∈ (primeBinCoprime N 1 (cutR i) (cutR (i + 1))).filter (fun p => p ∉ used ∧ p ∣ m),
        markedTupleIndTw N rest (insert p used) m

private lemma markedTupleIndTw_eq_prod_descFactorial {N m : ℕ}
    (hN : 2 ≤ N) (hm0 : m ≠ 0) (hcop : Nat.Coprime m N) :
    ∀ (ids : List ℕ) (used : Finset ℕ), (∀ i ∈ ids, i < 9) →
      markedTupleIndTw N ids used m =
        ∏ i ∈ range 9, Nat.descFactorial
          ((m.primeFactors.filter (fun p => binOf N p = i ∧ p ∉ used)).card) (ids.count i)
  | [], used, _ => by simp [markedTupleIndTw]
  | i₀ :: rest, used, hids => by
    have hi₀ : i₀ < 9 := hids i₀ List.mem_cons_self
    have hrest : ∀ i ∈ rest, i < 9 := fun i hi => hids i (List.mem_cons_of_mem i₀ hi)
    set S₀ := m.primeFactors.filter (fun p => binOf N p = i₀ ∧ p ∉ used)
    have hset : (primeBinCoprime N 1 (cutR i₀) (cutR (i₀ + 1))).filter (fun p => p ∉ used ∧ p ∣ m) = S₀ := by
      ext p
      simp only [S₀, primeBinCoprime, mul_one, mem_filter, mem_primeBin_iff, Nat.mem_primeFactors,
        binOf_eq_iff_tw hN hi₀]
      exact ⟨fun ⟨⟨⟨hpP, hlo, hhi⟩, _⟩, hpnu, hpm⟩ => ⟨⟨hpP, hpm, hm0⟩, ⟨hlo, hhi⟩, hpnu⟩,
        fun ⟨⟨hpP, hpm, _⟩, ⟨hlo, hhi⟩, hpnu⟩ => ⟨⟨⟨hpP, hlo, hhi⟩, fun hdvd => by
          have hg := Nat.dvd_gcd hpm hdvd; rw [hcop.gcd_eq_one] at hg; exact hpP.not_dvd_one hg⟩, hpnu, hpm⟩⟩
    simp only [markedTupleIndTw, hset]
    have hinner : ∀ p ∈ S₀, markedTupleIndTw N rest (insert p used) m =
        Nat.descFactorial (S₀.card - 1) (rest.count i₀) *
          ∏ i ∈ (range 9).erase i₀, Nat.descFactorial
            ((m.primeFactors.filter (fun q => binOf N q = i ∧ q ∉ used)).card) (rest.count i) := by
      intro p hp
      rw [markedTupleIndTw_eq_prod_descFactorial hN hm0 hcop rest (insert p used) hrest,
        ← mul_prod_erase (range 9) _ (mem_range.mpr hi₀)]
      have hpi₀ : binOf N p = i₀ := (mem_filter.mp hp).2.1
      have hcard0 : (m.primeFactors.filter (fun q => binOf N q = i₀ ∧ q ∉ insert p used)).card = S₀.card - 1 := by
        rw [show m.primeFactors.filter (fun q => binOf N q = i₀ ∧ q ∉ insert p used) = S₀.erase p by
          ext q; simp only [S₀, mem_filter, mem_erase, mem_insert, not_or]; tauto, card_erase_of_mem hp]
      rw [hcard0]; congr 1
      refine prod_congr rfl fun i hi => ?_
      have hine : i ≠ i₀ := (mem_erase.mp hi).1
      rw [show m.primeFactors.filter (fun q => binOf N q = i ∧ q ∉ insert p used) =
          m.primeFactors.filter (fun q => binOf N q = i ∧ q ∉ used) by
        ext q; simp only [mem_filter, mem_insert, not_or]
        exact ⟨fun ⟨a, b, _, c⟩ => ⟨a, b, c⟩, fun ⟨a, b, c⟩ => ⟨a, b, fun h => hine (by rw [← b, h, hpi₀]), c⟩⟩]
    rw [sum_congr rfl hinner, sum_const, smul_eq_mul, ← mul_assoc, nat_mul_descFactorial_pred_tw,
      ← mul_prod_erase (range 9) _ (mem_range.mpr hi₀), show (i₀ :: rest).count i₀ = rest.count i₀ + 1 by simp]
    congr 1; exact prod_congr rfl fun i hi => by simp [List.count_cons, beq_false_of_ne (mem_erase.mp hi).1.symm]

private lemma markedTupleIndTw_empty_eq {N m : ℕ} (hN : 2 ≤ N) (hm0 : m ≠ 0) (hcop : Nat.Coprime m N)
    {ids : List ℕ} (hids : ∀ i ∈ ids, i < 9) :
    markedTupleIndTw N ids ∅ m = markWaysList (occVec N m) ids * occFact ids := by
  rw [markedTupleIndTw_eq_prod_descFactorial hN hm0 hcop ids ∅ hids]
  unfold markWaysList occFact
  rw [foldl_mul_range9_tw, foldl_mul_range9_tw, ← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  rw [show m.primeFactors.filter (fun p => binOf N p = i ∧ p ∉ (∅ : Finset ℕ)) =
      m.primeFactors.filter (fun p => binOf N p = i) by ext p; simp,
    ← count_occVec_eq_card_filter_tw, Nat.descFactorial_eq_factorial_mul_choose, mul_comm]

noncomputable def twinIterSieveCount (N h : ℕ) (z : ℝ) : List ℕ → Finset ℕ → ℕ → ℝ
  | [], _, e => sieveCount ((twinShiftedCand N h).filter (fun m => e ∣ m)) (fun _ => (1 : ℝ)) (siftPrimes N 1 z)
  | i :: rest, used, e =>
      ∑ p ∈ (primeBinCoprime N 1 (cutR i) (cutR (i + 1))).filter (fun p => p ∉ used),
        twinIterSieveCount N h z rest (insert p used) (e * p)

private lemma sum_markedTupleIndTw_eq_iter {N h : ℕ} (hN : 2 * h + 4 ≤ N) (hS : SamePrimes2h N h) :
    ∀ (ids : List ℕ) (used : Finset ℕ) (e : ℕ), e ≠ 0 → e.primeFactors = used →
      ∑ m ∈ (twinRoughCand N h).filter (fun m => e ∣ m), (markedTupleIndTw N ids used m : ℝ) =
        twinIterSieveCount N h ((N : ℝ) ^ t0) ids used e
  | [], used, e, _, _ => by
    simp only [markedTupleIndTw, twinIterSieveCount, Nat.cast_one, sum_const, nsmul_eq_mul, mul_one,
      sieveCount_const_one]
    congr 2; ext m; simp only [mem_filter, mem_twinRoughCand_iff_sifted hN hS]; tauto
  | i :: rest, used, e, he0, hepf => by
    simp only [markedTupleIndTw, twinIterSieveCount, Nat.cast_sum]
    set B := (primeBinCoprime N 1 (cutR i) (cutR (i + 1))).filter (fun p => p ∉ used)
    have hinner : ∀ m ∈ (twinRoughCand N h).filter (fun m => e ∣ m),
        (∑ p ∈ (primeBinCoprime N 1 (cutR i) (cutR (i + 1))).filter (fun p => p ∉ used ∧ p ∣ m),
          (markedTupleIndTw N rest (insert p used) m : ℝ)) =
        ∑ p ∈ B, if p ∣ m then (markedTupleIndTw N rest (insert p used) m : ℝ) else 0 := fun m _ => by
      rw [← sum_filter]; refine sum_congr (by ext p; simp only [B, mem_filter]; tauto) fun _ _ => rfl
    rw [sum_congr rfl hinner, sum_comm]
    refine sum_congr rfl fun p hp => ?_
    have hpP : p.Prime := (mem_primeBin_iff.mp (mem_filter.mp (mem_filter.mp hp).1).1).1
    have hcop_ep : Nat.Coprime e p :=
      (hpP.coprime_iff_not_dvd.mpr fun hpe =>
        (mem_filter.mp hp).2 (hepf ▸ Nat.mem_primeFactors.mpr ⟨hpP, hpe, he0⟩)).symm
    have hfilt : ((twinRoughCand N h).filter (fun m => e ∣ m)).filter (fun m => p ∣ m) =
        (twinRoughCand N h).filter (fun m => (e * p) ∣ m) := by
      ext m; simp only [mem_filter]
      exact ⟨fun ⟨⟨hm, hem⟩, hpm⟩ => ⟨hm, hcop_ep.mul_dvd_of_dvd_of_dvd hem hpm⟩,
        fun ⟨hm, h0⟩ => ⟨⟨hm, dvd_trans (dvd_mul_right e p) h0⟩, dvd_trans (dvd_mul_left p e) h0⟩⟩
    rw [← sum_filter, hfilt]
    exact sum_markedTupleIndTw_eq_iter hN hS rest (insert p used) (e * p)
      (Nat.mul_ne_zero he0 hpP.ne_zero)
      (by rw [Nat.primeFactors_mul he0 hpP.ne_zero, hepf, hpP.primeFactors, union_comm, insert_eq])

private lemma foldl_add_eq_map_sum_tw {α : Type*} (l : List α) (f : α → ℤ) :
    ∀ a : ℤ, l.foldl (fun acc x => acc + f x) a = a + (l.map f).sum := by
  induction l with
  | nil => intro a; simp
  | cons x xs ih => intro a; simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih]; ring

lemma twin_sum_weightW_roughCand_eq_table_sum {N h : ℕ} (hN : 2 * h + 4 ≤ N) (hS : SamePrimes2h N h) :
    ∑ m ∈ twinRoughCand N h, weightW (occVec N m) =
      (weightTable.map (fun row => ((row.2.2 : ℝ) / (1000 * (occFact row.1 : ℝ))) *
        twinIterSieveCount N h ((N : ℝ) ^ cutR row.2.1) row.1 ∅ 1)).sum := by
  let rowVal : (List ℕ × ℕ × ℤ) → ℕ → ℝ := fun row m =>
    if row.1 == [] && row.2.1 == 1 && (occVec N m).contains 0 then 0 else (markWaysList (occVec N m) row.1 : ℝ)
  have hrow_pt : ∀ m : ℕ, weightW (occVec N m) =
      (weightTable.map (fun row => ((row.2.2 : ℝ) / 1000) * rowVal row m)).sum := fun m => by
    unfold weightW weightMilli
    rw [foldl_add_eq_map_sum_tw weightTable _ 0, zero_add]
    have hcast : ∀ l : List (List ℕ × ℕ × ℤ),
        (((l.map (fun row => if row.1 == [] && row.2.1 == 1 && (occVec N m).contains 0 then (0 : ℤ)
            else row.2.2 * (markWaysList (occVec N m) row.1 : ℤ))).sum : ℤ) : ℝ) / 1000 =
        (l.map (fun row => ((row.2.2 : ℝ) / 1000) * rowVal row m)).sum := fun l => by
      induction l with
      | nil => simp
      | cons r rs ih =>
        simp only [List.map_cons, List.sum_cons, Int.cast_add, add_div, ih, rowVal]
        congr 1; split_ifs <;> push_cast <;> ring
    exact hcast weightTable
  simp_rw [hrow_pt]
  have hswap : ∀ l : List (List ℕ × ℕ × ℤ),
      ∑ m ∈ twinRoughCand N h, (l.map (fun row => ((row.2.2 : ℝ) / 1000) * rowVal row m)).sum =
      (l.map (fun row => ((row.2.2 : ℝ) / 1000) * ∑ m ∈ twinRoughCand N h, rowVal row m)).sum := fun l => by
    induction l with
    | nil => simp
    | cons r rs ih => simp only [List.map_cons, List.sum_cons, sum_add_distrib, ih, ← mul_sum]
  rw [hswap]
  refine congrArg List.sum (List.map_congr_left fun row hrow => ?_)
  obtain ⟨hq, _, hall8, _, _, _⟩ := validDirectRow_props (List.all_eq_true.mp weightTable_all_valid row hrow)
  have hof_pos : (0 : ℝ) < (occFact row.1 : ℝ) := by exact_mod_cast occFact_pos row.1
  rcases hq with hq0 | ⟨hids_nil, hq1⟩
  · have hraw : ∑ m ∈ twinRoughCand N h, rowVal row m =
        twinIterSieveCount N h ((N : ℝ) ^ cutR row.2.1) row.1 ∅ 1 / (occFact row.1 : ℝ) := by
      rw [eq_div_iff hof_pos.ne', sum_mul, hq0, cutR_zero,
        ← sum_markedTupleIndTw_eq_iter hN hS row.1 ∅ 1 one_ne_zero (by simp),
        show (twinRoughCand N h).filter (fun m => 1 ∣ m) = twinRoughCand N h by ext m; simp]
      refine sum_congr rfl fun m hm => ?_
      have hv : rowVal row m = (markWaysList (occVec N m) row.1 : ℝ) := by dsimp [rowVal]; simp [hq0]
      rw [hv]
      have hmsh := (mem_filter.mp hm).1
      exact_mod_cast (markedTupleIndTw_empty_eq (by omega)
        (by have := (twinShiftedCand_mem_bounds hN hmsh).1; omega)
        (twinShiftedCand_coprime_N hS hmsh) (fun i hi => by have := hall8 i hi; omega)).symm
    rw [hraw]; ring
  · rcases row with ⟨ids, q, w⟩
    dsimp only at hids_nil hq1 ⊢; subst hids_nil; subst hq1
    have hof1 : occFact [] = 1 := by decide
    have hmw1 : ∀ v, markWaysList v [] = 1 := fun v => by unfold markWaysList; rw [foldl_mul_range9_tw]; simp
    rw [hof1, Nat.cast_one, mul_one]; congr 1
    simp only [rowVal, beq_self_eq_true, Bool.true_and, hmw1, Nat.cast_one, twinIterSieveCount,
      sieveCount_const_one, cutR_one]
    rw [show (twinShiftedCand N h).filter (fun m => 1 ∣ m) = twinShiftedCand N h by ext m; simp]
    have hrew : ∑ m ∈ twinRoughCand N h, (if (occVec N m).contains 0 = true then (0 : ℝ) else 1) =
        (((twinRoughCand N h).filter (fun m => ¬ (occVec N m).contains 0)).card : ℝ) := by
      rw [show (((twinRoughCand N h).filter (fun m => ¬ (occVec N m).contains 0)).card : ℝ) =
          ∑ _m ∈ (twinRoughCand N h).filter (fun m => ¬ (occVec N m).contains 0), (1 : ℝ) by simp, sum_filter]
      exact sum_congr rfl fun m _ => by cases (occVec N m).contains 0 <;> simp
    rw [hrew]; congr 2; ext m
    simp only [mem_filter, mem_twinRoughCand_t1_iff_sifted hN hS]

private noncomputable def twinTupleRemSum (N h e j : ℕ) : ℝ :=
  ∑ k ∈ Icc 1 (⌊(N : ℝ) ^ θ⌋₊ / e),
    ((k.divisors.card : ℝ) ^ j) * (maxPrimeAPError (N : ℝ) (e * k) + (2 * (h : ℝ) + 1 + (Nat.log 2 N : ℝ)))

private lemma prod_totient_of_prime_finset_sd_tw {R : Finset ℕ} (hR : ∀ p ∈ R, p.Prime) :
    (∏ p ∈ R, p).totient = ∏ p ∈ R, (p - 1) := by
  induction R using Finset.induction_on with
  | empty => simp
  | insert p s hps ih =>
    have hp := hR p (mem_insert_self p s)
    have hs : ∀ q ∈ s, q.Prime := fun q hq => hR q (mem_insert_of_mem hq)
    have hcop : Nat.Coprime p (∏ q ∈ s, q) :=
      Nat.Coprime.prod_right fun q hq =>
        (Nat.coprime_primes hp (hs q hq)).mpr (fun h0 => hps (h0 ▸ hq))
    rw [prod_insert hps, prod_insert hps, Nat.totient_mul hcop, Nat.totient_prime hp, ih hs]

private lemma gProd_chenG_eq_inv_totient_sd_tw {R : Finset ℕ} (hR : ∀ p ∈ R, p.Prime ∧ 2 < p) :
    gProd chenG (∏ p ∈ R, p) = 1 / (((∏ p ∈ R, p).totient : ℕ) : ℝ) := by
  unfold gProd
  rw [primeFactors_prod_of_prime_sd (fun p hp => (hR p hp).1),
    prod_totient_of_prime_finset_sd_tw (fun p hp => (hR p hp).1), Nat.cast_prod, one_div, ← prod_inv_distrib]
  refine prod_congr rfl fun p hp => by
    have hp2 := (hR p hp).2
    simp only [chenG, hp2, ↓reduceIte, one_div, Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_one]

private lemma neg_mod_coprime {a k : ℕ} (hk : 0 < k) (hcop : Nat.Coprime a k) :
    let c := (k - a % k) % k
    c < k ∧ Nat.Coprime c k ∧ ∀ p : ℕ, k ∣ p + a ↔ p % k = c := by
  intro c
  have hlt : c < k := Nat.mod_lt _ hk
  have hsum_dvd : k ∣ c + a := by
    have h1 : a % k < k := Nat.mod_lt a hk
    by_cases ha0 : a % k = 0
    · have hc0 : c = 0 := by dsimp [c]; rw [ha0, Nat.sub_zero, Nat.mod_self]
      rw [hc0, zero_add]; exact Nat.dvd_of_mod_eq_zero ha0
    · have hc_eq : c = k - a % k := Nat.mod_eq_of_lt (by omega)
      rw [hc_eq]
      have hdiv : a = k * (a / k) + a % k := (Nat.div_add_mod a k).symm
      refine ⟨a / k + 1, ?_⟩
      rw [Nat.mul_add, mul_one]; omega
  have hcop_c : Nat.Coprime c k := by
    by_contra hnot
    have hg0 : Nat.gcd c k ≠ 0 := fun h0 => by have := (Nat.gcd_eq_zero_iff.mp h0).2; omega
    obtain ⟨r, hrP, hrdvd⟩ := Nat.exists_prime_and_dvd hnot
    have hrc : r ∣ c := dvd_trans hrdvd (Nat.gcd_dvd_left c k)
    have hrk : r ∣ k := dvd_trans hrdvd (Nat.gcd_dvd_right c k)
    have hra : r ∣ a := (Nat.dvd_add_right hrc).mp (dvd_trans hrk hsum_dvd)
    exact hrP.not_dvd_one (hcop ▸ Nat.dvd_gcd hra hrk)
  refine ⟨hlt, hcop_c, fun p => ?_⟩
  constructor
  · intro hd
    have h1 : p + a ≡ c + a [MOD k] :=
      (Nat.modEq_zero_iff_dvd.mpr hd).trans (Nat.modEq_zero_iff_dvd.mpr hsum_dvd).symm
    have h2 : p ≡ c [MOD k] := Nat.ModEq.add_right_cancel' a h1
    change p % k = c % k at h2
    rwa [Nat.mod_eq_of_lt hlt] at h2
  · intro hmod
    have h1 : p ≡ c [MOD k] := by change p % k = c % k; rwa [Nat.mod_eq_of_lt hlt]
    exact Nat.modEq_zero_iff_dvd.mp ((h1.add_right a).trans (Nat.modEq_zero_iff_dvd.mpr hsum_dvd))

private lemma twin_sieveDivMass_sub_li2_le {N h e : ℕ} {R : Finset ℕ}
    (hN : 2 * h + 4 ≤ N) (hS : SamePrimes2h N h)
    (he1 : 1 ≤ e) (hNe : Nat.Coprime N e)
    (hR : ∀ p ∈ R, p.Prime ∧ 2 < p ∧ ¬ p ∣ N ∧ ¬ p ∣ e) :
    let m := ∏ p ∈ R, p
    |sieveDivMass ((twinShiftedCand N h).filter (fun n => e ∣ n)) (fun _ => (1 : ℝ)) m -
      gProd chenG m * (li2 (N : ℝ) / (e.totient : ℝ))| ≤
      maxPrimeAPError (N : ℝ) (e * m) + (2 * (h : ℝ) + 1 + (Nat.log 2 N : ℝ)) := by
  intro m
  have hm_pos : 0 < m := prod_pos fun p hp => (hR p hp).1.pos
  have hcop_em : Nat.Coprime e m :=
    Nat.Coprime.prod_right fun p hp => ((hR p hp).1.coprime_iff_not_dvd.mpr (hR p hp).2.2.2).symm
  have hcop_Nm : Nat.Coprime N m :=
    Nat.Coprime.prod_right fun p hp => ((hR p hp).1.coprime_iff_not_dvd.mpr (hR p hp).2.2.1).symm
  have hmain_eq : gProd chenG m * (li2 (N : ℝ) / (e.totient : ℝ)) =
      li2 (N : ℝ) / ((e * m).totient : ℝ) := by
    rw [gProd_chenG_eq_inv_totient_sd_tw (fun p hp => ⟨(hR p hp).1, (hR p hp).2.1⟩),
      Nat.totient_mul hcop_em, Nat.cast_mul]; ring
  rw [hmain_eq, sieveDivMass_const_one]
  set k := e * m
  have hk_pos : 0 < k := Nat.mul_pos (by omega) hm_pos
  have hfilt_em : ((twinShiftedCand N h).filter (fun n => e ∣ n)).filter (fun n => m ∣ n) =
      (twinShiftedCand N h).filter (fun n => k ∣ n) := by
    ext n; simp only [k, mem_filter]
    exact ⟨fun ⟨⟨hn, hen⟩, hmn⟩ => ⟨hn, hcop_em.mul_dvd_of_dvd_of_dvd hen hmn⟩,
      fun ⟨hn, h0⟩ => ⟨⟨hn, dvd_trans (dvd_mul_right e m) h0⟩, dvd_trans (dvd_mul_left m e) h0⟩⟩
  have hcard_cand : ((twinShiftedCand N h).filter (fun n => k ∣ n)).card =
      ((twinCandPrimes N h).filter (fun p => k ∣ p + 2 * h)).card := by
    have himg : (twinShiftedCand N h).filter (fun n => k ∣ n) =
        ((twinCandPrimes N h).filter (fun p => k ∣ p + 2 * h)).image (fun p => p + 2 * h) := by
      ext n; simp only [twinShiftedCand, mem_filter, mem_image]
      exact ⟨by rintro ⟨⟨p, hp, rfl⟩, h0⟩; exact ⟨p, ⟨hp, h0⟩, rfl⟩,
        by rintro ⟨p, ⟨hp, h0⟩, rfl⟩; exact ⟨⟨p, hp, rfl⟩, h0⟩⟩
    rw [himg]
    exact card_image_of_injOn fun p₁ _ p₂ _ heq => by omega
  rw [hfilt_em, hcard_cand]
  have hcop_2hk : Nat.Coprime (2 * h) k := hS.coprime_iff.mp (hNe.mul_right hcop_Nm)
  obtain ⟨hclt, hccop, hmod_iff⟩ := neg_mod_coprime hk_pos hcop_2hk
  set c := (k - (2 * h) % k) % k
  set A := (twinCandPrimes N h).filter (fun p => k ∣ p + 2 * h)
  set B := (Icc 1 (Nat.floor (N : ℝ))).filter (fun p => p.Prime ∧ Nat.mod p k = c)
  have hflN : Nat.floor (N : ℝ) = N := Nat.floor_natCast N
  have hAB : A ⊆ B := fun p hp => by
    rcases mem_filter.mp hp with ⟨hpC, hkp⟩
    rcases mem_filter.mp hpC with ⟨hIcc, hpP, _⟩
    have hI := mem_Icc.mp hIcc
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, by rw [hflN]; omega⟩, hpP, (hmod_iff p).mp hkp⟩
  have hsdiff : B \ A ⊆ Finset.Ioc (N - 2 * h - 1) N ∪ N.primeFactors := fun p hp => by
    rcases mem_sdiff.mp hp with ⟨hpB, hnpA⟩
    rcases mem_filter.mp hpB with ⟨hIcc, hpP, hpc⟩
    rw [hflN] at hIcc; have hI := mem_Icc.mp hIcc
    by_cases hbig : N - 2 * h - 1 < p
    · exact mem_union_left _ (mem_Ioc.mpr ⟨hbig, hI.2⟩)
    · refine mem_union_right _ (Nat.mem_primeFactors.mpr ⟨hpP, ?_, by omega⟩)
      by_contra hpndvd
      exact hnpA (mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨hpP.two_le, by omega⟩, hpP, hpndvd⟩,
        (hmod_iff p).mpr hpc⟩)
  have hcard_diff : B.card - A.card ≤ 2 * h + 1 + Nat.log 2 N := by
    have hsd : (B \ A).card = B.card - A.card := by rw [card_sdiff, inter_eq_left.mpr hAB]
    rw [← hsd]
    have hIoc_card : (Finset.Ioc (N - 2 * h - 1) N).card ≤ 2 * h + 1 := by
      rw [Nat.card_Ioc]; omega
    exact (card_le_card hsdiff).trans ((card_union_le _ _).trans
      (Nat.add_le_add hIoc_card (primeFactors_card_le_log2 (by omega))))
  have hAB_card := card_le_card hAB
  have hdiff_R : |(A.card : ℝ) - (primeAPCount (N : ℝ) k c : ℝ)| ≤ 2 * (h : ℝ) + 1 + (Nat.log 2 N : ℝ) := by
    change |(A.card : ℝ) - (B.card : ℝ)| ≤ 2 * (h : ℝ) + 1 + (Nat.log 2 N : ℝ)
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast hAB_card)), ← Nat.cast_sub hAB_card]
    exact_mod_cast hcard_diff
  have herr_B := PrimeBV.abs_primeAPCount_sub_li2_le_max (X := (N : ℝ)) (x := (N : ℝ))
    (Nat.cast_nonneg N) le_rfl hclt hccop
  have htri := abs_add_le
    ((A.card : ℝ) - (primeAPCount (N : ℝ) k c : ℝ))
    ((primeAPCount (N : ℝ) k c : ℝ) - li2 (N : ℝ) / (k.totient : ℝ))
  rw [sub_add_sub_cancel] at htri
  linarith

private lemma prod_union_injOn_sd_tw {Q P' : Finset ℕ} (hdisj : Disjoint Q P')
    (hprime : ∀ p ∈ Q ∪ P', p.Prime) (W : Finset ℕ → Prop) [DecidablePred W] :
    Set.InjOn (fun ST : Finset ℕ × Finset ℕ => ∏ p ∈ ST.1 ∪ ST.2, p)
      ((Q.powerset ×ˢ P'.powerset.filter W : Finset (Finset ℕ × Finset ℕ)) :
        Set (Finset ℕ × Finset ℕ)) := by
  rintro ⟨S₁, T₁⟩ h₁ ⟨S₂, T₂⟩ h₂ heq
  rcases mem_product.mp h₁ with ⟨hS₁, hT₁⟩; rcases mem_product.mp h₂ with ⟨hS₂, hT₂⟩
  have hS₁Q := mem_powerset.mp hS₁; have hS₂Q := mem_powerset.mp hS₂
  have hT₁P := mem_powerset.mp (mem_filter.mp hT₁).1; have hT₂P := mem_powerset.mp (mem_filter.mp hT₂).1
  have hun : S₁ ∪ T₁ = S₂ ∪ T₂ := by
    rw [← primeFactors_prod_of_prime_sd (fun p hp => hprime p (union_subset_union hS₁Q hT₁P hp)),
      ← primeFactors_prod_of_prime_sd (fun p hp => hprime p (union_subset_union hS₂Q hT₂P hp))]
    exact congrArg Nat.primeFactors heq
  have hS : S₁ = S₂ := by
    ext p; constructor <;> intro hp
    · rcases mem_union.mp (hun ▸ mem_union_left T₁ hp) with h0 | h0
      · exact h0
      · exact absurd (hT₂P h0) (disjoint_left.mp hdisj (hS₁Q hp))
    · rcases mem_union.mp (hun.symm ▸ mem_union_left T₂ hp) with h0 | h0
      · exact h0
      · exact absurd (hT₁P h0) (disjoint_left.mp hdisj (hS₂Q hp))
  have hT : T₁ = T₂ := by
    ext p; constructor <;> intro hp
    · rcases mem_union.mp (hun ▸ mem_union_right S₁ hp) with h0 | h0
      · exact absurd (hT₁P hp) (disjoint_left.mp hdisj (hS₂Q h0))
      · exact h0
    · rcases mem_union.mp (hun.symm ▸ mem_union_right S₂ hp) with h0 | h0
      · exact absurd (hT₂P hp) (disjoint_left.mp hdisj (hS₁Q h0))
      · exact h0
  rw [hS, hT]

private lemma twin_riRem_le_tupleRemSum {N h e : ℕ} {u₀ z D_sieve : ℝ}
    {Q P' : Finset ℕ} (hdisj : Disjoint Q P') (hQP : Q ∪ P' = siftPrimes N 1 z)
    (hQ_sub : Q ⊆ smallPrimeSet u₀) (hN : 2 * h + 4 ≤ N) (hS : SamePrimes2h N h)
    (he1 : 1 ≤ e) (hNe : Nat.Coprime N e) (he_sift : ∀ p ∈ siftPrimes N 1 z, ¬ p ∣ e)
    (hD_eq : D_sieve = (N : ℝ) ^ θ / ((e : ℝ) * prodSmallPrimes u₀))
    (W : Finset ℕ → Prop) [DecidablePred W]
    (hW_bound : ∀ S ∈ Q.powerset, ∀ T ∈ P'.powerset.filter W,
      ((∏ p ∈ S ∪ T, p : ℕ) : ℝ) < (∏ q ∈ Q, (q : ℝ)) * D_sieve) :
    riRemX ((twinShiftedCand N h).filter (fun n => e ∣ n)) (fun _ => (1 : ℝ)) (gProd chenG)
      (li2 (N : ℝ) / (e.totient : ℝ)) Q P' W ≤ twinTupleRemSum N h e 0 := by
  have hprime : ∀ p ∈ Q ∪ P', p.Prime := fun p hp => (mem_filter.mp (hQP ▸ hp)).2.1
  have hQ_le : (∏ q ∈ Q, (q : ℝ)) ≤ prodSmallPrimes u₀ :=
    prod_le_prod_of_subset_of_one_le₀ hQ_sub
      (fun q hq => by exact_mod_cast (mem_filter.mp (hQ_sub hq)).2.1.pos.le)
      (fun q hq _ => by exact_mod_cast (mem_filter.mp hq).2.1.one_le)
  have hepos : (0 : ℝ) < (e : ℝ) := by exact_mod_cast (by omega : 0 < e)
  have hD_nn : 0 ≤ D_sieve := by rw [hD_eq]; have := prodSmallPrimes_pos u₀; positivity
  set dom := Q.powerset ×ˢ P'.powerset.filter W
  set F : ℕ → ℝ := fun m => maxPrimeAPError (N : ℝ) (e * m) + (2 * (h : ℝ) + 1 + (Nat.log 2 N : ℝ))
  have hrew_rhs : twinTupleRemSum N h e 0 = ∑ m ∈ Icc 1 (⌊(N : ℝ) ^ θ⌋₊ / e), F m := by
    unfold twinTupleRemSum; simp [F]
  rw [riRemX, ← sum_product', hrew_rhs]
  have hle_F : ∑ ST ∈ dom, |sieveDivMass ((twinShiftedCand N h).filter (fun n => e ∣ n)) (fun _ => (1 : ℝ))
        (∏ p ∈ ST.1 ∪ ST.2, p) - gProd chenG (∏ p ∈ ST.1 ∪ ST.2, p) * (li2 (N : ℝ) / (e.totient : ℝ))| ≤
      ∑ ST ∈ dom, F (∏ p ∈ ST.1 ∪ ST.2, p) := sum_le_sum fun ST hST => by
    rcases mem_product.mp hST with ⟨hS0, hT0⟩
    exact twin_sieveDivMass_sub_li2_le hN hS he1 hNe fun p hp => by
      have hpS : p ∈ siftPrimes N 1 z :=
        hQP ▸ union_subset_union (mem_powerset.mp hS0) (mem_powerset.mp (mem_filter.mp hT0).1) hp
      rcases mem_filter.mp hpS with ⟨_, hpP, hp2, hpnd⟩
      exact ⟨hpP, hp2, by simpa using hpnd, he_sift p hpS⟩
  have hmaps : ∀ ST ∈ dom, (∏ p ∈ ST.1 ∪ ST.2, p) ∈ Icc 1 (⌊(N : ℝ) ^ θ⌋₊ / e) := fun ST hST => by
    rcases mem_product.mp hST with ⟨hS0, hT0⟩
    have hm_pos : 1 ≤ ∏ p ∈ ST.1 ∪ ST.2, p := prod_pos fun p hp =>
      (hprime p (union_subset_union (mem_powerset.mp hS0) (mem_powerset.mp (mem_filter.mp hT0).1) hp)).pos
    have hm_lt : ((∏ p ∈ ST.1 ∪ ST.2, p : ℕ) : ℝ) < (N : ℝ) ^ θ / (e : ℝ) :=
      calc ((∏ p ∈ ST.1 ∪ ST.2, p : ℕ) : ℝ) < (∏ q ∈ Q, (q : ℝ)) * D_sieve := hW_bound ST.1 hS0 ST.2 hT0
        _ ≤ prodSmallPrimes u₀ * D_sieve := mul_le_mul_of_nonneg_right hQ_le hD_nn
        _ = (N : ℝ) ^ θ / (e : ℝ) := by rw [hD_eq]; field_simp [(prodSmallPrimes_pos u₀).ne', hepos.ne']
    have hem_lt : ((e * ∏ p ∈ ST.1 ∪ ST.2, p : ℕ) : ℝ) < (N : ℝ) ^ θ := by
      rw [Nat.cast_mul, mul_comm]; exact (lt_div_iff₀ hepos).mp hm_lt
    exact mem_Icc.mpr ⟨hm_pos, (Nat.le_div_iff_mul_le (by omega)).mpr
      (by simpa [mul_comm] using Nat.le_floor hem_lt.le)⟩
  refine hle_F.trans ?_
  rw [← sum_image (prod_union_injOn_sd_tw hdisj hprime W)]
  exact sum_le_sum_of_subset_of_nonneg (image_subset_iff.mpr hmaps) fun _ _ _ =>
    (add_nonneg (PrimeBV.maxPrimeAPError_nonneg _ _) (by positivity))

private lemma divisor_regroup_step_tw (M j : ℕ) (A : Finset ℕ) (H : ℕ → ℝ)
    (hA : ∀ p ∈ A, 1 ≤ p) (hH : ∀ n, 0 ≤ H n) :
    ∑ p ∈ A, ∑ k ∈ Icc 1 (M / p), ((k.divisors.card : ℝ) ^ j) * H (p * k) ≤
      ∑ n ∈ Icc 1 M, ((n.divisors.card : ℝ) ^ (j + 1)) * H n := by
  set S := A.sigma (fun p => Icc 1 (M / p))
  have hmaps : ∀ x ∈ S, x.1 * x.2 ∈ Icc 1 M := fun x hx => by
    rcases mem_sigma.mp hx with ⟨hp, hk⟩; rcases mem_Icc.mp hk with ⟨hk1, hkM⟩
    have hp1 := hA x.1 hp
    exact mem_Icc.mpr ⟨Nat.mul_pos hp1 hk1, by simpa [mul_comm] using (Nat.le_div_iff_mul_le hp1).mp hkM⟩
  rw [sum_sigma', ← sum_fiberwise_of_maps_to hmaps]
  refine sum_le_sum fun n hn => ?_
  have hn1 : 1 ≤ n := (mem_Icc.mp hn).1
  have hfib : (S.filter (fun x => x.1 * x.2 = n)).card ≤ n.divisors.card :=
    card_le_card_of_injOn (fun x => x.1)
      (fun x hx => Nat.mem_divisors.mpr ⟨⟨x.2, (mem_filter.mp hx).2.symm⟩, by omega⟩)
      (fun x₁ hx₁ x₂ hx₂ heq => by
        dsimp only at heq
        have hp1 : 0 < x₁.1 := hA x₁.1 (mem_sigma.mp (mem_filter.mp hx₁).1).1
        have hk : x₁.2 = x₂.2 :=
          Nat.eq_of_mul_eq_mul_left hp1 (by rw [(mem_filter.mp hx₁).2, ← (mem_filter.mp hx₂).2, heq])
        cases x₁; cases x₂; dsimp at heq hk; subst heq; subst hk; rfl)
  calc ∑ x ∈ S.filter (fun x => x.1 * x.2 = n), ((x.2.divisors.card : ℝ) ^ j) * H (x.1 * x.2)
      ≤ ∑ _x ∈ S.filter (fun x => x.1 * x.2 = n), ((n.divisors.card : ℝ) ^ j) * H n :=
        sum_le_sum fun x hx => by
          have heq := (mem_filter.mp hx).2; rw [heq]
          have htau : (x.2.divisors.card : ℝ) ≤ (n.divisors.card : ℝ) := by
            exact_mod_cast ExceptionalModuli.divisors_card_le_of_dvd ⟨x.1, by rw [mul_comm, heq]⟩ (by omega)
          exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) htau j) (hH n)
    _ = ((S.filter (fun x => x.1 * x.2 = n)).card : ℝ) * (((n.divisors.card : ℝ) ^ j) * H n) := by
        simp [nsmul_eq_mul]
    _ ≤ (n.divisors.card : ℝ) * (((n.divisors.card : ℝ) ^ j) * H n) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hfib) (mul_nonneg (by positivity) (hH n))
    _ = ((n.divisors.card : ℝ) ^ (j + 1)) * H n := by rw [pow_succ']; ring

private lemma directKernel_le_64_tw {q : ℕ} (isLower : Bool) {r : ℝ} (hr : cutR q ≤ r) :
    0 ≤ directKernel q isLower r ∧ directKernel q isLower r ≤ 64 := by
  have hq : 0 < cutR q := cutR_pos q
  have hq_ge : t0 ≤ cutR q := cutR_ge_t0 q
  have hr_pos : 0 < r := lt_of_lt_of_le hq hr
  have hs1 : 1 ≤ r / cutR q := (one_le_div hq).mpr hr
  have hu : 0 ≤ (if isLower then u_f (r / cutR q) else u_F (r / cutR q)) ∧
      (if isLower then u_f (r / cutR q) else u_F (r / cutR q)) ≤ r / cutR q := by
    cases isLower
    · exact ⟨u_F_nonneg (by linarith), u_F_le_self hs1⟩
    · exact ⟨u_f_nonneg _, u_f_le_self hs1⟩
  unfold directKernel
  refine ⟨div_nonneg (mul_nonneg (by norm_num) hu.1) hr_pos.le, ?_⟩
  calc 4 * (if isLower then u_f (r / cutR q) else u_F (r / cutR q)) / r
      ≤ 4 * (r / cutR q) / r := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hu.2 (by norm_num)) hr_pos.le
    _ = 4 / cutR q := by field_simp [hr_pos.ne', hq.ne']
    _ ≤ 4 / t0 := div_le_div_of_nonneg_left (by norm_num) (by unfold t0; norm_num) hq_ge
    _ ≤ 64 := by unfold t0; norm_num

private lemma directKernel_eq_buchstab_scale_tw {q : ℕ} (isLower : Bool) {r : ℝ} (hr : 0 < r) :
    directKernel q isLower r = (if isLower then buchstabf cBuchstab (r / cutR q) else buchstabF cBuchstab (r / cutR q)) *
      (2 * Real.exp (-Real.eulerMascheroniConstant) / cutR q) := by
  have hq : 0 < cutR q := cutR_pos q
  unfold directKernel
  cases isLower <;> simp only [Bool.false_eq_true, ↓reduceIte]
  · have h0 := buchstabF_cBuchstab_mul_exp_neg_gamma (s := r / cutR q) (div_pos hr hq).ne'
    rw [show buchstabF cBuchstab (r / cutR q) * (2 * Real.exp (-Real.eulerMascheroniConstant) / cutR q) =
      (buchstabF cBuchstab (r / cutR q) * Real.exp (-Real.eulerMascheroniConstant)) * (2 / cutR q) by ring, h0]
    field_simp [hq.ne', hr.ne']; ring
  · have h0 := buchstabf_cBuchstab_mul_exp_neg_gamma (s := r / cutR q) (div_pos hr hq).ne'
    rw [show buchstabf cBuchstab (r / cutR q) * (2 * Real.exp (-Real.eulerMascheroniConstant) / cutR q) =
      (buchstabf cBuchstab (r / cutR q) * Real.exp (-Real.eulerMascheroniConstant)) * (2 / cutR q) by ring, h0]
    field_simp [hq.ne', hr.ne']; ring

private lemma bjs_coeff_err_bounds_tw {K Ks LV sc err δ_LV δ_k : ℝ}
    (hKs_nn : 0 ≤ Ks) (hKs_64 : Ks ≤ 64) (hLV_nn : 0 ≤ LV) (hLV_2 : LV ≤ 2)
    (hLV_err : |LV - 1| ≤ 3 * δ_LV) (h64 : 64 * (3 * δ_LV) ≤ δ_k / 4)
    (hkdiff : |Ks - K| ≤ δ_k / 4) (hsc_64 : sc ≤ 64) (herr_nn : 0 ≤ err) (herr_bd : 130 * err ≤ δ_k / 4) :
    |LV * Ks - K| ≤ δ_k / 2 ∧ err * (LV * sc) ≤ δ_k / 2 := by
  refine ⟨?_, ?_⟩
  · have h1 : |LV * Ks - Ks| ≤ 64 * (3 * δ_LV) := by
      rw [show LV * Ks - Ks = (LV - 1) * Ks by ring, abs_mul, abs_of_nonneg hKs_nn]
      have := abs_nonneg (LV - 1); nlinarith
    have htri := abs_add_le (LV * Ks - Ks) (Ks - K); rw [sub_add_sub_cancel] at htri; linarith
  · have hprod : LV * sc ≤ 128 := by nlinarith
    have := mul_le_mul_of_nonneg_left hprod herr_nn; linarith

private theorem twin_single_tuple_sieve_bound (q : ℕ) (hq : q = 0 ∨ q = 1) (isLower : Bool)
    {δ_k : ℝ} (hδk : 0 < δ_k) :
    ∃ N₀ : ℕ, 4 ≤ N₀ ∧ ∀ N h e : ℕ,
      N₀ ≤ N → 2 * h + 4 ≤ N → SamePrimes2h N h →
      1 ≤ e → Nat.Coprime N e →
      (∀ p ∈ siftPrimes N 1 ((N : ℝ) ^ cutR q), ¬ p ∣ e) →
      cutR q + 1 / 100 ≤ θ - Real.log (e : ℝ) / Real.log (N : ℝ) →
      θ - Real.log (e : ℝ) / Real.log (N : ℝ) ≤ θ →
      let rem := θ - Real.log (e : ℝ) / Real.log (N : ℝ)
      if isLower then
        (directKernel q true rem - δ_k) * mainScale N 1 / (e.totient : ℝ) - twinTupleRemSum N h e 0 ≤
          sieveCount ((twinShiftedCand N h).filter (fun n => e ∣ n)) (fun _ => (1 : ℝ))
            (siftPrimes N 1 ((N : ℝ) ^ cutR q))
      else
        sieveCount ((twinShiftedCand N h).filter (fun n => e ∣ n)) (fun _ => (1 : ℝ))
          (siftPrimes N 1 ((N : ℝ) ^ cutR q)) ≤
          (directKernel q false rem + δ_k) * mainScale N 1 / (e.totient : ℝ) + twinTupleRemSum N h e 0 := by
  set ε : ℝ := min (1 / 74) (δ_k / (520 * (bjsLyapBound + 1)))
  have hε0 : 0 < ε := lt_min (by norm_num) (by have := bjsLyapBound_nonneg; positivity)
  have hε74 : ε ≤ 1 / 74 := min_le_left _ _
  have hε_bjs : 130 * (ε * bjsLyapBound) ≤ δ_k / 4 := by
    have hb := bjsLyapBound_nonneg
    have hmul := mul_le_mul_of_nonneg_left (min_le_right _ _ : ε ≤ δ_k / (520 * (bjsLyapBound + 1)))
      (by positivity : 0 ≤ 130 * bjsLyapBound)
    have hle : 130 * bjsLyapBound * (δ_k / (520 * (bjsLyapBound + 1))) ≤ δ_k / 4 := by
      rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
    linarith
  obtain ⟨u₀, _, hMert⟩ := chen_allLevelsMertensCond hε0
  have hq_pos : 0 < cutR q := cutR_pos q
  have hq_le_θ : 2 * cutR q ≤ θ := by rcases hq with rfl | rfl <;> unfold cutR cutRat cutsNat θ <;> norm_num
  have huc : UniformContinuousOn (directKernel q isLower) (Set.Icc (cutR q) θ) :=
    isCompact_Icc.uniformContinuousOn_of_continuous
      ((directKernel_continuousOn_Ioi q isLower).mono fun x hx => lt_of_lt_of_le hq_pos hx.1)
  obtain ⟨δ_uc, hδuc_pos, hδuc⟩ := Metric.uniformContinuousOn_iff.mp huc (δ_k / 4) (by positivity)
  set δ_LV : ℝ := min (1 / 4) (δ_k / 1024)
  have hδLV : 0 < δ_LV := lt_min (by norm_num) (by positivity)
  obtain ⟨N_li, hNli4, hNli⟩ := li2_ratio_asymp hδLV
  obtain ⟨N_V, hNV⟩ := chen_eulerProd_asymp δ_LV hδLV
  set Δ_lim : ℝ := min (1 / 200) (δ_uc / 2)
  have hΔlim : 0 < Δ_lim := lt_min (by norm_num) (by positivity)
  set N_Q : ℕ := max 4 (Nat.ceil (Real.exp ((Real.log (prodSmallPrimes u₀) + 1) / Δ_lim)))
  refine ⟨max N_li (max N_V N_Q), le_trans hNli4 (le_max_left _ _),
    fun N h e hN h2h hS he1 hNe he_sift hrem_lo hrem_hi => ?_⟩
  dsimp only
  set rem := θ - Real.log (e : ℝ) / Real.log (N : ℝ)
  have hN_li : N_li ≤ N := (le_max_left _ _).trans hN
  have hN_V : N_V ≤ N := ((le_max_left _ _).trans (le_max_right _ _)).trans hN
  have hN_Q : N_Q ≤ N := ((le_max_right _ _).trans (le_max_right _ _)).trans hN
  have hN4 : 4 ≤ N := hNli4.trans hN_li
  have hN1 : (1 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 1 < N)
  have hNpos : (0 : ℝ) < (N : ℝ) := by linarith
  have hlogN : 0 < Real.log (N : ℝ) := Real.log_pos hN1
  have hCQ_pos := prodSmallPrimes_pos u₀
  set Δ_Q : ℝ := Real.log (prodSmallPrimes u₀) / Real.log (N : ℝ)
  have hΔQ_nn : 0 ≤ Δ_Q := div_nonneg (Real.log_nonneg (prodSmallPrimes_ge_one u₀)) hlogN.le
  have hΔQ_lt : Δ_Q < Δ_lim := by
    have hlog_ge : (Real.log (prodSmallPrimes u₀) + 1) / Δ_lim ≤ Real.log (N : ℝ) :=
      (Real.log_exp _).symm.trans_le (Real.log_le_log (Real.exp_pos _)
        ((Nat.le_ceil _).trans (by exact_mod_cast (le_max_right _ _).trans hN_Q)))
    dsimp [Δ_Q]; rw [div_lt_iff₀ hlogN]
    have h0 := mul_le_mul_of_nonneg_left hlog_ge hΔlim.le
    rw [mul_div_cancel₀ _ hΔlim.ne'] at h0; linarith
  have hΔQ_200 : Δ_Q < 1 / 200 := lt_of_lt_of_le hΔQ_lt (min_le_left _ _)
  have hΔQ_uc : Δ_Q < δ_uc := lt_of_lt_of_le hΔQ_lt ((min_le_right _ _).trans (by linarith))
  set z : ℝ := (N : ℝ) ^ cutR q
  have hz1 : 1 < z := Real.one_lt_rpow hN1 hq_pos
  have hz_lo : (N : ℝ) ^ (t0 / 2) ≤ z :=
    Real.rpow_le_rpow_of_exponent_le hN1.le (by have := cutR_ge_t0 q; unfold t0 at *; linarith)
  have hz_hi : z ≤ (N : ℝ) := by simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hN1.le (cutR_le_one q)
  set D_sieve : ℝ := (N : ℝ) ^ θ / ((e : ℝ) * prodSmallPrimes u₀)
  have he_pos : (0 : ℝ) < (e : ℝ) := by exact_mod_cast (by omega : 0 < e)
  have hD_pos : 0 < D_sieve := by dsimp [D_sieve]; positivity
  set rem_s : ℝ := rem - Δ_Q
  have hlogD : Real.log D_sieve = rem_s * Real.log (N : ℝ) := by
    dsimp [D_sieve, rem_s, rem, Δ_Q]
    rw [Real.log_div (Real.rpow_pos_of_pos hNpos θ).ne' (mul_pos he_pos hCQ_pos).ne',
      Real.log_rpow hNpos θ, Real.log_mul he_pos.ne' hCQ_pos.ne']; field_simp [hlogN.ne']; ring
  have hlogz : Real.log z = cutR q * Real.log (N : ℝ) := Real.log_rpow hNpos (cutR q)
  have hs_eq : Real.log D_sieve / Real.log z = rem_s / cutR q := by
    rw [hlogD, hlogz]; field_simp [hlogN.ne', hq_pos.ne']
  have hrems_ge : cutR q ≤ rem_s := by dsimp [rem_s]; linarith
  have hrems_le : rem_s ≤ θ := by dsimp [rem_s]; linarith
  have hDz : z ≤ D_sieve := by
    rw [← Real.log_le_log_iff (by linarith) hD_pos, hlogz, hlogD]
    exact mul_le_mul_of_nonneg_right hrems_ge hlogN.le
  set Q : Finset ℕ := (siftPrimes N 1 z).filter (fun p => (p : ℝ) < u₀)
  set P' : Finset ℕ := (siftPrimes N 1 z).filter (fun p => u₀ ≤ (p : ℝ))
  have hdisj : Disjoint Q P' := disjoint_left.mpr fun p h1 h2 => by linarith [(mem_filter.mp h1).2, (mem_filter.mp h2).2]
  have hQP : Q ∪ P' = siftPrimes N 1 z := by
    ext p; simp only [Q, P', mem_union, mem_filter]
    exact ⟨by rintro (⟨h1, _⟩ | ⟨h2, _⟩) <;> assumption,
      fun h0 => (lt_or_ge (p : ℝ) u₀).elim (fun h1 => Or.inl ⟨h0, h1⟩) (fun h2 => Or.inr ⟨h0, h2⟩)⟩
  have hQ_sub : Q ⊆ smallPrimeSet u₀ := fun p hp => by
    rcases mem_filter.mp hp with ⟨hs, hpu⟩; rcases mem_filter.mp hs with ⟨_, hpP, hp2, _⟩
    exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_ceil.mpr hpu), hpP, hp2⟩
  have hprime : ∀ p ∈ Q ∪ P', p.Prime := fun p hp => (mem_filter.mp (hQP ▸ hp)).2.1
  have hQ_V : 0 ≤ eulerProd chenG Q := prod_nonneg fun p hp => by
    have hp2 : 2 < p := (mem_filter.mp (mem_filter.mp hp).1).2.2.1
    have hp2R : (2 : ℝ) < (p : ℝ) := by exact_mod_cast hp2
    simp only [chenG, hp2, ↓reduceIte]
    have : 1 / ((p : ℝ) - 1) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
    linarith
  have hP'_lt : ∀ p ∈ P', (p : ℝ) < z := fun p hp =>
    Nat.lt_ceil.mp (mem_range.mp (mem_filter.mp (mem_filter.mp hp).1).1)
  have hg : ∀ p ∈ P', 0 ≤ chenG p ∧ chenG p ≤ 1 := fun p hp => by
    have hp2 : 2 < p := (mem_filter.mp (mem_filter.mp hp).1).2.2.1
    have hp2R : (2 : ℝ) < (p : ℝ) := by exact_mod_cast hp2
    simp only [chenG, hp2, ↓reduceIte]
    exact ⟨one_div_nonneg.mpr (by linarith), by rw [div_le_one (by linarith)]; linarith⟩
  set I_e : Finset ℕ := (twinShiftedCand N h).filter (fun n => e ∣ n)
  set X_e : ℝ := li2 (N : ℝ) / (e.totient : ℝ)
  have hX_nn : 0 ≤ X_e := div_nonneg (PrimeBV.li2_nonneg _) (by positivity)
  set L_rat : ℝ := li2 (N : ℝ) / ((N : ℝ) / Real.log (N : ℝ))
  set V_base : ℝ := 2 * singularFactor N 1 * Real.exp (-Real.eulerMascheroniConstant) / Real.log z
  set V_rat : ℝ := eulerProd chenG (siftPrimes N 1 z) / V_base
  have hVbase_pos : 0 < V_base :=
    div_pos (mul_pos (mul_pos (by norm_num) (singularFactor_pos N 1)) (Real.exp_pos _)) (Real.log_pos hz1)
  have hL_err : |L_rat - 1| ≤ δ_LV := hNli N hN_li
  have hV_err : |V_rat - 1| ≤ δ_LV := hNV N 1 z hN_V hS.even le_rfl (by omega) hz_lo hz_hi
  have hLV_err : |L_rat * V_rat - 1| ≤ 3 * δ_LV := by
    have hLb := abs_le.mp hL_err; have hVb := abs_le.mp hV_err
    have h14 : δ_LV ≤ 1 / 4 := min_le_left _ _
    have hVabs : |V_rat| ≤ 5 / 4 := abs_le.mpr ⟨by linarith, by linarith⟩
    have ht1 : |(L_rat - 1) * V_rat| ≤ (5 / 4) * δ_LV := by
      rw [abs_mul]; calc |L_rat - 1| * |V_rat| ≤ δ_LV * (5 / 4) := by gcongr
        _ = (5 / 4) * δ_LV := by ring
    rw [show L_rat * V_rat - 1 = (L_rat - 1) * V_rat + (V_rat - 1) by ring]
    linarith [abs_add_le ((L_rat - 1) * V_rat) (V_rat - 1)]
  have hLV_nn : 0 ≤ L_rat * V_rat := by have := (abs_le.mp hLV_err).1; have : δ_LV ≤ 1 / 4 := min_le_left _ _; linarith
  have hLV_2 : L_rat * V_rat ≤ 2 := by have := (abs_le.mp hLV_err).2; have : δ_LV ≤ 1 / 4 := min_le_left _ _; linarith
  set sc2 : ℝ := 2 * Real.exp (-Real.eulerMascheroniConstant) / cutR q
  have hsc2_64 : sc2 ≤ 64 := by
    have hexp1 : Real.exp (-Real.eulerMascheroniConstant) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by linarith [Real.one_half_lt_eulerMascheroniConstant])
    calc sc2 ≤ 2 * 1 / t0 := div_le_div₀ (by positivity) (by linarith) (by unfold t0; norm_num) (cutR_ge_t0 q)
      _ ≤ 64 := by unfold t0; norm_num
  have hXeV : X_e * eulerProd chenG (Q ∪ P') = (L_rat * V_rat) * sc2 * (mainScale N 1 / (e.totient : ℝ)) := by
    rw [hQP]
    have hL : li2 (N : ℝ) = L_rat * ((N : ℝ) / Real.log (N : ℝ)) := by dsimp [L_rat]; field_simp [hNpos.ne', hlogN.ne']
    have hV : eulerProd chenG (siftPrimes N 1 z) = V_rat * V_base := by dsimp [V_rat]; field_simp [hVbase_pos.ne']
    have hetot : (e.totient : ℝ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr (by omega)).ne'
    dsimp [X_e, sc2]; rw [hL, hV]; dsimp [V_base]; rw [hlogz]
    unfold mainScale; simp only [Nat.totient_one, Nat.cast_one, one_mul]
    field_simp [hetot, hlogN.ne', hq_pos.ne']
  have hscale_nn : 0 ≤ mainScale N 1 / (e.totient : ℝ) := div_nonneg (mainScale_pos (by omega) le_rfl).le (by positivity)
  have hkern_diff : |directKernel q isLower rem_s - directKernel q isLower rem| ≤ δ_k / 4 := by
    have hdist : dist rem_s rem < δ_uc := by
      rw [Real.dist_eq, show rem_s - rem = -Δ_Q by dsimp [rem_s]; ring, abs_neg, abs_of_nonneg hΔQ_nn]; exact hΔQ_uc
    exact (Real.dist_eq _ _ ▸ hδuc rem_s ⟨hrems_ge, hrems_le⟩ rem ⟨by linarith, hrem_hi⟩ hdist).le
  have h64LV : 64 * (3 * δ_LV) ≤ δ_k / 4 := by have : δ_LV ≤ δ_k / 1024 := min_le_right _ _; linarith
  have hh_le := exp_two_mul_h_bjs_le_one (div_nonneg (lt_of_lt_of_le hq_pos hrems_ge).le hq_pos.le)
  cases isLower
  · simp only [Bool.false_eq_true, ↓reduceIte]
    change sieveCount I_e (fun _ => (1 : ℝ)) (siftPrimes N 1 z) ≤
      (directKernel q false rem + δ_k) * mainScale N 1 / (e.totient : ℝ) + twinTupleRemSum N h e 0
    have hub := upper_explicit_with_X (I := I_e) hdisj (fun _ => (1 : ℝ)) chenG hX_nn
      hz1 hDz hε0 hε74 (fun _ _ => zero_le_one) hprime hQ_V hP'_lt hg (hMert N 1 z)
    dsimp only at hub; rw [mul_assoc _ X_e, hXeV, hs_eq, hQP] at hub
    have hrem_bd : riRemX I_e (fun _ => (1 : ℝ)) (gProd chenG) X_e Q P' (DPlus D_sieve) ≤ twinTupleRemSum N h e 0 :=
      twin_riRem_le_tupleRemSum hdisj hQP hQ_sub h2h hS he1 hNe he_sift rfl (DPlus D_sieve)
        fun S hS0 T hT0 => (riRemPlus_modulus_bounds hdisj hprime (lt_of_lt_of_le hz1 hDz) hS0 hT0).2.2
    have hC1_nn : 0 ≤ C1_bjs constDecaySeq ε :=
      tsum_nonneg fun _ => tauBJS_nonneg hε0.le (fun m hm => (validDecaySeq_const.1 m hm).1.le) _
    set err1 : ℝ := ε * C1_bjs constDecaySeq ε * (Real.exp 2 * h_bjs (rem_s / cutR q))
    have herr_nn : 0 ≤ err1 := by dsimp [err1]; have := h_bjs_nonneg (rem_s / cutR q); positivity
    have herr_le : err1 ≤ ε * bjsLyapBound :=
      (mul_le_mul_of_nonneg_left hh_le (by positivity)).trans
        (by rw [mul_one]; exact mul_le_mul_of_nonneg_left (C1_bjs_le_lyapBound hε0 hε74) hε0.le)
    have hce := bjs_coeff_err_bounds_tw (err := err1)
      (directKernel_le_64_tw false hrems_ge).1 (directKernel_le_64_tw false hrems_ge).2
      hLV_nn hLV_2 hLV_err h64LV hkern_diff hsc2_64 herr_nn (by linarith)
    have h1 : buchstabF cBuchstab (rem_s / cutR q) * (L_rat * V_rat * sc2) = L_rat * V_rat * directKernel q false rem_s := by
      rw [directKernel_eq_buchstab_scale_tw false (lt_of_lt_of_le hq_pos hrems_ge)]
      simp only [Bool.false_eq_true, ↓reduceIte]; dsimp [sc2]; ring
    have hcoeff : (buchstabF cBuchstab (rem_s / cutR q) + ε * C1_bjs constDecaySeq ε * Real.exp 2 * h_bjs (rem_s / cutR q)) *
        (L_rat * V_rat * sc2) ≤ directKernel q false rem + δ_k := by
      rw [add_mul, h1, show ε * C1_bjs constDecaySeq ε * Real.exp 2 * h_bjs (rem_s / cutR q) = err1 by dsimp [err1]; ring]
      linarith [(abs_le.mp hce.1).2, hce.2]
    have hmul_sc := mul_le_mul_of_nonneg_right hcoeff hscale_nn
    have hassoc1 : (buchstabF cBuchstab (rem_s / cutR q) + ε * C1_bjs constDecaySeq ε * Real.exp 2 * h_bjs (rem_s / cutR q)) *
        (L_rat * V_rat * sc2 * (mainScale N 1 / (e.totient : ℝ))) =
        ((buchstabF cBuchstab (rem_s / cutR q) + ε * C1_bjs constDecaySeq ε * Real.exp 2 * h_bjs (rem_s / cutR q)) *
          (L_rat * V_rat * sc2)) * (mainScale N 1 / (e.totient : ℝ)) := (mul_assoc _ _ _).symm
    have hassoc2 : (directKernel q false rem + δ_k) * mainScale N 1 / (e.totient : ℝ) =
        (directKernel q false rem + δ_k) * (mainScale N 1 / (e.totient : ℝ)) := mul_div_assoc _ _ _
    rw [hassoc1] at hub; rw [hassoc2]; linarith
  · simp only [↓reduceIte]
    change (directKernel q true rem - δ_k) * mainScale N 1 / (e.totient : ℝ) - twinTupleRemSum N h e 0 ≤
      sieveCount I_e (fun _ => (1 : ℝ)) (siftPrimes N 1 z)
    by_cases hDz2 : z ^ 2 ≤ D_sieve
    · have hlb := lower_explicit_with_X (I := I_e) hdisj (fun _ => (1 : ℝ)) chenG hX_nn
        hz1 hDz2 hε0 hε74 (fun _ _ => zero_le_one) hprime hQ_V hP'_lt hg (hMert N 1 z)
      dsimp only at hlb; rw [mul_assoc _ X_e, hXeV, hs_eq, hQP] at hlb
      have hrem_bd : riRemX I_e (fun _ => (1 : ℝ)) (gProd chenG) X_e Q P' (DMinus D_sieve) ≤ twinTupleRemSum N h e 0 :=
        twin_riRem_le_tupleRemSum hdisj hQP hQ_sub h2h hS he1 hNe he_sift rfl (DMinus D_sieve)
          fun S hS0 T hT0 => (riRemMinus_modulus_bounds hdisj hprime (lt_of_lt_of_le hz1 hDz)
            (fun p hp => lt_of_lt_of_le (hP'_lt p hp) hDz) hS0 hT0).2.2
      have hC2_nn : 0 ≤ C2_bjs constDecaySeq ε :=
        tsum_nonneg fun _ => tauBJS_nonneg hε0.le (fun m hm => (validDecaySeq_const.1 m hm).1.le) _
      set err2 : ℝ := ε * C2_bjs constDecaySeq ε * (Real.exp 2 * h_bjs (rem_s / cutR q))
      have herr_nn : 0 ≤ err2 := by dsimp [err2]; have := h_bjs_nonneg (rem_s / cutR q); positivity
      have herr_le : err2 ≤ ε * bjsLyapBound :=
        (mul_le_mul_of_nonneg_left hh_le (by positivity)).trans
          (by rw [mul_one]; exact mul_le_mul_of_nonneg_left (C2_bjs_le_lyapBound hε0 hε74) hε0.le)
      have hce := bjs_coeff_err_bounds_tw (err := err2)
        (directKernel_le_64_tw true hrems_ge).1 (directKernel_le_64_tw true hrems_ge).2
        hLV_nn hLV_2 hLV_err h64LV hkern_diff hsc2_64 herr_nn (by linarith)
      have h1 : buchstabf cBuchstab (rem_s / cutR q) * (L_rat * V_rat * sc2) = L_rat * V_rat * directKernel q true rem_s := by
        rw [directKernel_eq_buchstab_scale_tw true (lt_of_lt_of_le hq_pos hrems_ge)]
        simp only [↓reduceIte]; dsimp [sc2]; ring
      have hcoeff : directKernel q true rem - δ_k ≤
          (buchstabf cBuchstab (rem_s / cutR q) - ε * C2_bjs constDecaySeq ε * Real.exp 2 * h_bjs (rem_s / cutR q)) *
            (L_rat * V_rat * sc2) := by
        rw [sub_mul, h1, show ε * C2_bjs constDecaySeq ε * Real.exp 2 * h_bjs (rem_s / cutR q) = err2 by dsimp [err2]; ring]
        linarith [(abs_le.mp hce.1).1, hce.2]
      have hmul_sc := mul_le_mul_of_nonneg_right hcoeff hscale_nn
      have hassoc1 : (buchstabf cBuchstab (rem_s / cutR q) - ε * C2_bjs constDecaySeq ε * Real.exp 2 * h_bjs (rem_s / cutR q)) *
          (L_rat * V_rat * sc2 * (mainScale N 1 / (e.totient : ℝ))) =
          ((buchstabf cBuchstab (rem_s / cutR q) - ε * C2_bjs constDecaySeq ε * Real.exp 2 * h_bjs (rem_s / cutR q)) *
            (L_rat * V_rat * sc2)) * (mainScale N 1 / (e.totient : ℝ)) := (mul_assoc _ _ _).symm
      have hassoc2 : (directKernel q true rem - δ_k) * mainScale N 1 / (e.totient : ℝ) =
          (directKernel q true rem - δ_k) * (mainScale N 1 / (e.totient : ℝ)) := mul_div_assoc _ _ _
      rw [hassoc1] at hlb; rw [hassoc2]; linarith
    · have hcnt_nn : 0 ≤ sieveCount I_e (fun _ => (1 : ℝ)) (siftPrimes N 1 z) := sum_nonneg fun _ _ => zero_le_one
      have hrem_nn : 0 ≤ twinTupleRemSum N h e 0 :=
        sum_nonneg fun _ _ => mul_nonneg (by positivity) (add_nonneg (PrimeBV.maxPrimeAPError_nonneg _ _) (by positivity))
      have hrems_lt2 : rem_s < 2 * cutR q := by
        have hl := Real.log_lt_log hD_pos (lt_of_not_ge hDz2)
        rw [hlogD, Real.log_pow, hlogz] at hl
        have hl' : rem_s * Real.log (N : ℝ) < (2 * cutR q) * Real.log (N : ℝ) := by
          push_cast at hl; rw [← mul_assoc] at hl; exact hl
        exact lt_of_mul_lt_mul_right hl' hlogN.le
      have hkern_le : directKernel q true rem ≤ δ_k := by
        by_cases hle2 : rem ≤ 2 * cutR q
        · unfold directKernel
          have hs2 : rem / cutR q ≤ 2 := (div_le_iff₀ hq_pos).mpr hle2
          simp only [↓reduceIte, u_f_le_two hs2, mul_zero, zero_div]; exact hδk.le
        · push Not at hle2
          have hdist : dist rem (2 * cutR q) < δ_uc := by
            rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hle2)]; dsimp [rem_s] at hrems_lt2; linarith
          have h0 : directKernel q true (2 * cutR q) = 0 := by
            unfold directKernel; simp [mul_div_cancel_right₀ _ hq_pos.ne', u_f_le_two le_rfl]
          have hdiff := hδuc rem ⟨by linarith, hrem_hi⟩ (2 * cutR q) ⟨by linarith, hq_le_θ⟩ hdist
          rw [Real.dist_eq, h0, sub_zero] at hdiff; linarith [(abs_le.mp hdiff.le).2]
      have hneg : (directKernel q true rem - δ_k) * mainScale N 1 / (e.totient : ℝ) ≤ 0 := by
        rw [mul_div_assoc]; exact mul_nonpos_of_nonpos_of_nonneg (by linarith) hscale_nn
      linarith

private lemma twin_iter_sieve_bound_step {N h q : ℕ} {δ_k : ℝ} (isLower : Bool)
    (hN : 2 * h + 4 ≤ N) (hq0_or : q = 0 ∨ q = 1)
    (hsingle : ∀ e : ℕ, 1 ≤ e → Nat.Coprime N e →
      (∀ p ∈ siftPrimes N 1 ((N : ℝ) ^ cutR q), ¬ p ∣ e) →
      cutR q + 1 / 100 ≤ θ - Real.log (e : ℝ) / Real.log (N : ℝ) →
      θ - Real.log (e : ℝ) / Real.log (N : ℝ) ≤ θ →
      let rem := θ - Real.log (e : ℝ) / Real.log (N : ℝ)
      if isLower then
        (directKernel q true rem - δ_k) * mainScale N 1 / (e.totient : ℝ) - twinTupleRemSum N h e 0 ≤
          sieveCount ((twinShiftedCand N h).filter (fun n => e ∣ n)) (fun _ => (1 : ℝ))
            (siftPrimes N 1 ((N : ℝ) ^ cutR q))
      else
        sieveCount ((twinShiftedCand N h).filter (fun n => e ∣ n)) (fun _ => (1 : ℝ))
          (siftPrimes N 1 ((N : ℝ) ^ cutR q)) ≤
          (directKernel q false rem + δ_k) * mainScale N 1 / (e.totient : ℝ) + twinTupleRemSum N h e 0) :
    ∀ (ids : List ℕ) (used : Finset ℕ) (e : ℕ),
      (ids = [] ∨ q = 0) → (∀ i ∈ ids, i < 8) →
      1 ≤ e → e.primeFactors = used → Nat.Coprime N e →
      (∀ p ∈ siftPrimes N 1 ((N : ℝ) ^ cutR q), ¬ p ∣ e) →
      cutR q + 1 / 100 ≤ θ - Real.log (e : ℝ) / Real.log (N : ℝ) - (ids.map (fun i => cutR (i + 1))).sum →
      let rem := θ - Real.log (e : ℝ) / Real.log (N : ℝ)
      let boxes := ids.map (fun i => (cutR i, cutR (i + 1)))
      if isLower then
        (mainScale N 1 / (e.totient : ℝ)) *
          (primeIterSum N 1 (directKernel q true) boxes used rem -
            δ_k * primeIterSum N 1 (fun _ => (1 : ℝ)) boxes used rem) - twinTupleRemSum N h e ids.length ≤
          twinIterSieveCount N h ((N : ℝ) ^ cutR q) ids used e
      else
        twinIterSieveCount N h ((N : ℝ) ^ cutR q) ids used e ≤
          (mainScale N 1 / (e.totient : ℝ)) *
            (primeIterSum N 1 (directKernel q false) boxes used rem +
              δ_k * primeIterSum N 1 (fun _ => (1 : ℝ)) boxes used rem) + twinTupleRemSum N h e ids.length
  | [], used, e, _, _, he1, _, hNe, hes, hrem => by
    have hrem_hi : θ - Real.log (e : ℝ) / Real.log (N : ℝ) ≤ θ := by
      have : 0 ≤ Real.log (e : ℝ) / Real.log (N : ℝ) :=
        div_nonneg (Real.log_nonneg (by exact_mod_cast he1))
          (Real.log_pos (by exact_mod_cast (by omega : 1 < N))).le
      linarith
    have hs := hsingle e he1 hNe hes (by simpa using hrem) hrem_hi
    simp only [List.map_nil, primeIterSum, twinIterSieveCount, List.length_nil]
    cases isLower <;> simp only [Bool.false_eq_true, ↓reduceIte] at hs ⊢ <;> linarith [
      show (mainScale N 1 / (e.totient : ℝ)) * (directKernel q true (θ - Real.log (e : ℝ) / Real.log (N : ℝ)) - δ_k * 1) =
        (directKernel q true (θ - Real.log (e : ℝ) / Real.log (N : ℝ)) - δ_k) * mainScale N 1 / (e.totient : ℝ) by ring,
      show (mainScale N 1 / (e.totient : ℝ)) * (directKernel q false (θ - Real.log (e : ℝ) / Real.log (N : ℝ)) + δ_k * 1) =
        (directKernel q false (θ - Real.log (e : ℝ) / Real.log (N : ℝ)) + δ_k) * mainScale N 1 / (e.totient : ℝ) by ring]
  | i :: rest, used, e, hq0_case, hall8, he1, hepf, hNe, hes, hrem => by
    have hq0 : q = 0 := hq0_case.elim (fun h0 => absurd h0 (by simp)) id
    set B := (primeBinCoprime N 1 (cutR i) (cutR (i + 1))).filter (fun p => p ∉ used)
    set boxes' := rest.map (fun j => (cutR j, cutR (j + 1)))
    have hstep_p : ∀ p ∈ B,
        (if isLower then
          (mainScale N 1 / (e.totient : ℝ)) * (1 / ((p : ℝ) - 1)) *
            (primeIterSum N 1 (directKernel q true) boxes' (insert p used)
                (θ - Real.log (e : ℝ) / Real.log (N : ℝ) - Real.log (p : ℝ) / Real.log (N : ℝ)) -
              δ_k * primeIterSum N 1 (fun _ => (1 : ℝ)) boxes' (insert p used)
                (θ - Real.log (e : ℝ) / Real.log (N : ℝ) - Real.log (p : ℝ) / Real.log (N : ℝ))) -
            twinTupleRemSum N h (e * p) rest.length ≤
            twinIterSieveCount N h ((N : ℝ) ^ cutR q) rest (insert p used) (e * p)
        else
          twinIterSieveCount N h ((N : ℝ) ^ cutR q) rest (insert p used) (e * p) ≤
            (mainScale N 1 / (e.totient : ℝ)) * (1 / ((p : ℝ) - 1)) *
              (primeIterSum N 1 (directKernel q false) boxes' (insert p used)
                  (θ - Real.log (e : ℝ) / Real.log (N : ℝ) - Real.log (p : ℝ) / Real.log (N : ℝ)) +
                δ_k * primeIterSum N 1 (fun _ => (1 : ℝ)) boxes' (insert p used)
                  (θ - Real.log (e : ℝ) / Real.log (N : ℝ) - Real.log (p : ℝ) / Real.log (N : ℝ))) +
              twinTupleRemSum N h (e * p) rest.length) := by
      intro p hp
      rcases mem_filter.mp hp with ⟨hpbc, hpnu⟩
      rcases mem_filter.mp hpbc with ⟨hpb, hpndvd⟩
      rcases mem_primeBin_iff.mp hpb with ⟨hpP, hplo, _⟩
      have hlogp := log_div_log_mem_Ico_of_mem_primeBin (by omega) hpb
      have hcop_ep : Nat.Coprime e p := (hpP.coprime_iff_not_dvd.mpr fun hpe =>
        hpnu (hepf ▸ Nat.mem_primeFactors.mpr ⟨hpP, hpe, by omega⟩)).symm
      have hcop_Np : Nat.Coprime N p := (hpP.coprime_iff_not_dvd.mpr (by simpa using hpndvd)).symm
      have hes' : ∀ r ∈ siftPrimes N 1 ((N : ℝ) ^ cutR q), ¬ r ∣ e * p := fun r hr hrep => by
        rcases (mem_filter.mp hr).2.1.dvd_mul.mp hrep with hre | hrp
        · exact hes r hr hre
        · have heq := (Nat.prime_dvd_prime_iff_eq (mem_filter.mp hr).2.1 hpP).mp hrp; subst heq
          have hr_lt : (r : ℝ) < (N : ℝ) ^ cutR q := Nat.lt_ceil.mp (mem_range.mp (mem_filter.mp hr).1)
          have hcut_le : cutR q ≤ cutR i := by rw [hq0, cutR_zero]; exact cutR_ge_t0 i
          have hpow : (N : ℝ) ^ cutR q ≤ (N : ℝ) ^ cutR i :=
            Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 < N) : (1 : ℝ) < N).le hcut_le
          linarith
      have hrem_eq : θ - Real.log ((e * p : ℕ) : ℝ) / Real.log (N : ℝ) =
          θ - Real.log (e : ℝ) / Real.log (N : ℝ) - Real.log (p : ℝ) / Real.log (N : ℝ) := by
        rw [Nat.cast_mul, Real.log_mul (by exact_mod_cast (by omega : e ≠ 0)) (by exact_mod_cast hpP.ne_zero), add_div]
        ring
      have hih := twin_iter_sieve_bound_step isLower hN hq0_or hsingle rest (insert p used) (e * p)
        (Or.inr hq0) (fun j hj => hall8 j (List.mem_cons_of_mem i hj)) (Nat.mul_pos he1 hpP.pos)
        (by rw [Nat.primeFactors_mul (by omega) hpP.ne_zero, hepf, hpP.primeFactors, union_comm, insert_eq])
        (hNe.mul_right hcop_Np) hes'
        (by rw [hrem_eq]; simp only [List.map_cons, List.sum_cons] at hrem; linarith [hlogp.2])
      have hsc_eq : mainScale N 1 / ((e * p).totient : ℝ) =
          (mainScale N 1 / (e.totient : ℝ)) * (1 / ((p : ℝ) - 1)) := by
        rw [Nat.totient_mul hcop_ep, Nat.totient_prime hpP, Nat.cast_mul, Nat.cast_sub hpP.one_le,
          Nat.cast_one, div_mul_eq_div_div, div_eq_mul_one_div]
      dsimp only at hih ⊢; rwa [hrem_eq, hsc_eq] at hih
    have hregroup : ∑ p ∈ B, twinTupleRemSum N h (e * p) rest.length ≤ twinTupleRemSum N h e (i :: rest).length := by
      unfold twinTupleRemSum
      have hrew : ∀ p ∈ B, ∑ k ∈ Icc 1 (⌊(N : ℝ) ^ θ⌋₊ / (e * p)),
            ((k.divisors.card : ℝ) ^ rest.length) * (maxPrimeAPError (N : ℝ) ((e * p) * k) + (2 * (h : ℝ) + 1 + (Nat.log 2 N : ℝ))) =
          ∑ k ∈ Icc 1 ((⌊(N : ℝ) ^ θ⌋₊ / e) / p),
            ((k.divisors.card : ℝ) ^ rest.length) * (maxPrimeAPError (N : ℝ) (e * (p * k)) + (2 * (h : ℝ) + 1 + (Nat.log 2 N : ℝ))) :=
        fun p _ => by rw [Nat.div_div_eq_div_mul]; exact sum_congr rfl fun k _ => by rw [mul_assoc e p k]
      rw [sum_congr rfl hrew, List.length_cons]
      exact divisor_regroup_step_tw (⌊(N : ℝ) ^ θ⌋₊ / e) rest.length B
        (fun n => maxPrimeAPError (N : ℝ) (e * n) + (2 * (h : ℝ) + 1 + (Nat.log 2 N : ℝ)))
        (fun p hp => (mem_primeBin_iff.mp (mem_filter.mp (mem_filter.mp hp).1).1).1.one_le)
        (fun _ => (add_nonneg (PrimeBV.maxPrimeAPError_nonneg _ _) (by positivity)))
    have hlin : ∀ (f g : ℕ → ℝ) (s : ℝ),
        ∑ p ∈ B, (mainScale N 1 / (e.totient : ℝ)) * (1 / ((p : ℝ) - 1)) * (f p + s * g p) =
        (mainScale N 1 / (e.totient : ℝ)) *
          ((∑ p ∈ B, (1 / ((p : ℝ) - 1)) * f p) + s * ∑ p ∈ B, (1 / ((p : ℝ) - 1)) * g p) := fun f g s => by
      rw [mul_add, mul_sum, ← mul_assoc, mul_sum, ← sum_add_distrib]
      exact sum_congr rfl fun _ _ => by ring
    cases isLower
    · simp only [Bool.false_eq_true, ↓reduceIte, twinIterSieveCount, List.map_cons, primeIterSum]
      have hsum := sum_le_sum fun p hp => by
        have h0 := hstep_p p hp; simp only [Bool.false_eq_true, ↓reduceIte] at h0; exact h0
      rw [sum_add_distrib, hlin] at hsum; dsimp only [B, boxes'] at hsum hregroup; linarith
    · simp only [↓reduceIte, twinIterSieveCount, List.map_cons, primeIterSum]
      have hsum := sum_le_sum fun p hp => by
        have h0 := hstep_p p hp; simp only [↓reduceIte] at h0; exact h0
      rw [sum_sub_distrib] at hsum
      have hlin' := hlin
        (fun p => primeIterSum N 1 (directKernel q true) boxes' (insert p used)
          (θ - Real.log (e : ℝ) / Real.log (N : ℝ) - Real.log (p : ℝ) / Real.log (N : ℝ)))
        (fun p => primeIterSum N 1 (fun _ => (1 : ℝ)) boxes' (insert p used)
          (θ - Real.log (e : ℝ) / Real.log (N : ℝ) - Real.log (p : ℝ) / Real.log (N : ℝ))) (-δ_k)
      simp_rw [neg_mul, ← sub_eq_add_neg] at hlin'
      rw [hlin'] at hsum; dsimp only [B, boxes'] at hsum hregroup; linarith

private lemma twin_endpoint_divisor_sum_small (h : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ N₀ : ℕ, 4 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N →
      (2 * (h : ℝ) + 1 + (Nat.log 2 N : ℝ)) * ∑ k ∈ Icc 1 ⌊(N : ℝ) ^ θ⌋₊, ((k.divisors.card : ℝ) ^ 3) ≤
        δ * mainScale N 1 := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set C_fac : ℝ := (2 * (h : ℝ) + 1 + 1 / Real.log 2) * (2 : ℝ) ^ 8
  have hCfac : 0 < C_fac := by dsimp [C_fac]; positivity
  obtain ⟨N₁, hN₁4, hN₁⟩ := exists_nat_log_pow_le_rpow (c := δ / (2 * C_fac))
    (α := 1 - θ) (by positivity) (by unfold θ; norm_num) 11
  refine ⟨N₁, hN₁4, fun N hN => ?_⟩
  have hN4 : 4 ≤ N := hN₁4.trans hN
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hN1 : (1 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 1 < N)
  have hlogN_ge1 : 1 ≤ Real.log (N : ℝ) := (Real.log_exp 1).symm.trans_le
    (Real.log_le_log (Real.exp_pos 1) ((by linarith [Real.exp_one_lt_d9] : Real.exp 1 ≤ 4).trans (by exact_mod_cast hN4)))
  set M : ℕ := ⌊(N : ℝ) ^ θ⌋₊
  have hM1 : 1 ≤ M := Nat.le_floor (by simpa using Real.one_le_rpow hN1.le (by unfold θ; norm_num))
  have hM_le : (M : ℝ) ≤ (N : ℝ) ^ θ := Nat.floor_le (by positivity)
  have hM_leN : (M : ℝ) ≤ (N : ℝ) := hM_le.trans (Real.rpow_le_self_of_one_le hN1.le (by unfold θ; norm_num))
  have htau : ∑ k ∈ Icc 1 M, ((k.divisors.card : ℝ) ^ 3) ≤ (N : ℝ) ^ θ * (2 * Real.log (N : ℝ)) ^ 8 := by
    have h1 : ∑ k ∈ Icc 1 M, ((k.divisors.card : ℝ) ^ 3) ≤ (M : ℝ) * ∑ k ∈ Icc 1 M, ((k.divisors.card : ℝ) ^ 3) / (k : ℝ) := by
      rw [mul_sum]
      exact sum_le_sum fun k hk => by
        have hk1 : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (mem_Icc.mp hk).1
        have hdiv : (1 : ℝ) ≤ (M : ℝ) / (k : ℝ) := (one_le_div hk1).mpr (by exact_mod_cast (mem_Icc.mp hk).2)
        calc ((k.divisors.card : ℝ) ^ 3) = 1 * _ := (one_mul _).symm
          _ ≤ ((M : ℝ) / (k : ℝ)) * _ := mul_le_mul_of_nonneg_right hdiv (by positivity)
          _ = (M : ℝ) * (((k.divisors.card : ℝ) ^ 3) / (k : ℝ)) := by ring
    have hlogM : 1 + Real.log (M : ℝ) ≤ 2 * Real.log (N : ℝ) := by
      linarith [Real.log_le_log (by exact_mod_cast hM1 : (0 : ℝ) < M) hM_leN]
    have hlogM_nn : 0 ≤ 1 + Real.log (M : ℝ) := by linarith [Real.log_nonneg (by exact_mod_cast hM1 : (1 : ℝ) ≤ M)]
    exact (h1.trans (mul_le_mul_of_nonneg_left (ExceptionalModuli.sum_divisors_pow_div_le 3 M hM1) (by positivity))).trans
      (mul_le_mul hM_le (pow_le_pow_left₀ hlogM_nn hlogM 8) (by positivity) (by positivity))
  have hlog2_bd : 2 * (h : ℝ) + 1 + (Nat.log 2 N : ℝ) ≤
      (2 * (h : ℝ) + 1 + 1 / Real.log 2) * Real.log (N : ℝ) := by
    have h0 := nat_log2_le_real_log_div (by omega : 2 ≤ N)
    have h1 : Real.log (N : ℝ) / Real.log 2 = (1 / Real.log 2) * Real.log (N : ℝ) := by ring
    have h2 : (2 * (h : ℝ) + 1) ≤ (2 * (h : ℝ) + 1) * Real.log (N : ℝ) :=
      le_mul_of_one_le_right (by positivity) hlogN_ge1
    linarith
  have hlhs : (2 * (h : ℝ) + 1 + (Nat.log 2 N : ℝ)) * ∑ k ∈ Icc 1 M, ((k.divisors.card : ℝ) ^ 3) ≤
      C_fac * (N : ℝ) ^ θ * (Real.log (N : ℝ)) ^ 9 :=
    (mul_le_mul hlog2_bd htau (sum_nonneg fun _ _ => by positivity) (by positivity)).trans_eq
      (by dsimp [C_fac]; rw [mul_pow]; ring)
  have hms := mainScale_ge_div (N := N) (d := 1) (by omega) le_rfl
  simp only [Nat.cast_one, one_mul] at hms
  have hrhs : C_fac * (N : ℝ) ^ θ * (Real.log (N : ℝ)) ^ 9 ≤
      δ * ((1 / 2 : ℝ) * (N : ℝ) / (Real.log (N : ℝ)) ^ 2) := by
    rw [show δ * ((1 / 2 : ℝ) * (N : ℝ) / (Real.log (N : ℝ)) ^ 2) =
      (δ / 2) * (N : ℝ) / (Real.log (N : ℝ)) ^ 2 by ring,
      le_div_iff₀ (sq_pos_of_pos (by linarith : 0 < Real.log (N : ℝ)))]
    have hmul : C_fac * (Real.log (N : ℝ)) ^ 11 ≤ (δ / 2) * (N : ℝ) ^ (1 - θ) := by
      have h0 := mul_le_mul_of_nonneg_left (hN₁ N hN) hCfac.le
      have hid : C_fac * (δ / (2 * C_fac) * (N : ℝ) ^ (1 - θ)) = (δ / 2) * (N : ℝ) ^ (1 - θ) := by
        field_simp [hCfac.ne']
      linarith
    calc C_fac * (N : ℝ) ^ θ * (Real.log (N : ℝ)) ^ 9 * (Real.log (N : ℝ)) ^ 2
        = (N : ℝ) ^ θ * (C_fac * (Real.log (N : ℝ)) ^ 11) := by ring
      _ ≤ (N : ℝ) ^ θ * ((δ / 2) * (N : ℝ) ^ (1 - θ)) := mul_le_mul_of_nonneg_left hmul (by positivity)
      _ = (δ / 2) * ((N : ℝ) ^ θ * (N : ℝ) ^ (1 - θ)) := by ring
      _ = (δ / 2) * (N : ℝ) := by rw [← Real.rpow_add hNpos, show θ + (1 - θ) = 1 by ring, Real.rpow_one]
  exact hlhs.trans (hrhs.trans (mul_le_mul_of_nonneg_left hms hδ.le))

private lemma primeIterSum_const_one_indep_rem_tw (N : ℕ) :
    ∀ (boxes : List (ℝ × ℝ)) (used : Finset ℕ) (r₁ r₂ : ℝ),
      primeIterSum N 1 (fun _ => (1 : ℝ)) boxes used r₁ = primeIterSum N 1 (fun _ => (1 : ℝ)) boxes used r₂
  | [], _, _, _ => rfl
  | (_, _) :: rest, used, r₁, r₂ =>
      sum_congr rfl fun p _ => by rw [primeIterSum_const_one_indep_rem_tw N rest (insert p used)]

private lemma twin_row_sieve_lower_bound (h : ℕ) (row : List ℕ × ℕ × ℤ)
    (hrow : validDirectRowBool row = true) {δ : ℝ} (hδ : 0 < δ) :
    ∃ N_row : ℕ, 2 * h + 4 ≤ N_row ∧ ∀ N : ℕ,
      N_row ≤ N → SamePrimes2h N h →
      (directRowIntegral row - δ) * mainScale N 1 - directRemError N 1 ≤
        ((row.2.2 : ℝ) / (1000 * (occFact row.1 : ℝ))) *
          twinIterSieveCount N h ((N : ℝ) ^ cutR row.2.1) row.1 ∅ 1 := by
  rcases row with ⟨ids, q, w⟩
  obtain ⟨hq_case, hlen3, hall8, hw_ne0, hw1000, hrem_strict⟩ := validDirectRow_props hrow
  dsimp only at hq_case hlen3 hall8 hw_ne0 hw1000 hrem_strict ⊢
  set isLower : Bool := decide (0 < w)
  set boxes := ids.map (fun i => (cutR i, cutR (i + 1)))
  have hids9 : ∀ i ∈ ids, i < 9 := fun i hi => by have := hall8 i hi; omega
  have hboxes : ∀ ab ∈ boxes, 0 < ab.1 ∧ ab.1 < ab.2 := fun ab hab => by
    rcases List.mem_map.mp hab with ⟨i, hi, rfl⟩; exact ⟨cutR_pos i, cutR_lt_succ (hids9 i hi)⟩
  obtain ⟨N_box, hNbox⟩ := prime_reciprocal_box_integral boxes hboxes 1 zero_lt_one
  set B_row : ℝ := |(boxes.map (fun ab => ∫ x in ab.1..ab.2, (1 : ℝ) / x)).prod| + 2
  have hBrow_pos : 0 < B_row := by dsimp [B_row]; positivity
  set δ_k : ℝ := δ / (3 * B_row)
  have hδk : 0 < δ_k := by dsimp [δ_k]; positivity
  obtain ⟨N_s, hNs4, hNs⟩ := twin_single_tuple_sieve_bound q (hq_case.elim Or.inl (fun h0 => Or.inr h0.2)) isLower hδk
  obtain ⟨N_int, hNint⟩ := prime_directIterSum_tendsto q isLower ids hids9 (by have := cutR_pos q; linarith)
    (δ / 3) (by positivity)
  obtain ⟨N_end, _, hNend⟩ := twin_endpoint_divisor_sum_small h (δ := δ / 3) (by positivity)
  set coeff : ℝ := (w : ℝ) / (1000 * (occFact ids : ℝ))
  have hof_pos : (0 : ℝ) < (occFact ids : ℝ) := by exact_mod_cast occFact_pos ids
  have hof_ge1 : (1 : ℝ) ≤ (occFact ids : ℝ) := by exact_mod_cast occFact_pos ids
  have hcoeff_abs_le1 : |coeff| ≤ 1 := by
    have hden_pos : 0 < 1000 * (occFact ids : ℝ) := by positivity
    dsimp [coeff]; rw [abs_div, abs_of_pos hden_pos, div_le_one hden_pos]; nlinarith
  refine ⟨max (2 * h + 4) (max (max N_box N_s) (max N_int N_end)), le_max_left _ _, fun N hN hS => ?_⟩
  have h2h : 2 * h + 4 ≤ N := (le_max_left _ _).trans hN
  have hN' := (le_max_right _ _).trans hN
  have hN_s : N_s ≤ N := ((le_max_right _ _).trans (le_max_left _ _)).trans hN'
  have hms_pos := mainScale_pos (by omega : 2 ≤ N) le_rfl
  have hbox_le : primeIterSum N 1 (fun _ => (1 : ℝ)) boxes ∅ θ ≤ B_row := by
    rw [primeIterSum_const_one_indep_rem_tw N boxes ∅ θ 0]
    have h1 := (abs_le.mp (hNbox N 1 (((le_max_left _ _).trans (le_max_left _ _)).trans hN') le_rfl (by omega)).2).2
    have h2 := le_abs_self (boxes.map (fun ab => ∫ x in ab.1..ab.2, (1 : ℝ) / x)).prod
    dsimp [B_row]; linarith
  have hint_err : |primeIterSum N 1 (directKernel q isLower) boxes ∅ θ - directIterIntegral q isLower ids θ| ≤ δ / 3 :=
    hNint N 1 (((le_max_left _ _).trans (le_max_right _ _)).trans hN') le_rfl (by omega)
  have hend_bd := hNend N (((le_max_right _ _).trans (le_max_right _ _)).trans hN')
  have hstep := twin_iter_sieve_bound_step isLower h2h (hq_case.elim Or.inl (fun h0 => Or.inr h0.2))
    (fun e he1 hNe hes hlo hhi => hNs N h e hN_s h2h hS he1 hNe hes hlo hhi)
    ids ∅ 1 (hq_case.elim Or.inr (fun h0 => Or.inl h0.1)) hall8 le_rfl (by simp)
    (Nat.coprime_one_right N) (fun p hp hp1 => (mem_filter.mp hp).2.1.not_dvd_one hp1)
    (by simp only [Nat.cast_one, Real.log_one, zero_div, sub_zero]; exact hrem_strict.le)
  have hrem_split : twinTupleRemSum N h 1 ids.length ≤ directRemError N 1 + (δ / 3) * mainScale N 1 := by
    unfold twinTupleRemSum directRemError; simp only [Nat.div_one, one_mul]
    have hdist : ∀ k : ℕ, ((k.divisors.card : ℝ) ^ 3) *
        (maxPrimeAPError (N : ℝ) k + (2 * (h : ℝ) + 1 + (Nat.log 2 N : ℝ))) =
        ((k.divisors.card : ℝ) ^ 3) * maxPrimeAPError (N : ℝ) k +
        (2 * (h : ℝ) + 1 + (Nat.log 2 N : ℝ)) * ((k.divisors.card : ℝ) ^ 3) := fun _ => by ring
    calc ∑ k ∈ Icc 1 ⌊(N : ℝ) ^ θ⌋₊, ((k.divisors.card : ℝ) ^ ids.length) *
            (maxPrimeAPError (N : ℝ) k + (2 * (h : ℝ) + 1 + (Nat.log 2 N : ℝ)))
        ≤ ∑ k ∈ Icc 1 ⌊(N : ℝ) ^ θ⌋₊, ((k.divisors.card : ℝ) ^ 3) *
            (maxPrimeAPError (N : ℝ) k + (2 * (h : ℝ) + 1 + (Nat.log 2 N : ℝ))) := sum_le_sum fun k hk => by
          have hk1 := (mem_Icc.mp hk).1
          have htau1 : (1 : ℝ) ≤ (k.divisors.card : ℝ) := by
            exact_mod_cast one_le_card.mpr ⟨1, Nat.mem_divisors.mpr ⟨one_dvd k, by omega⟩⟩
          exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ htau1 hlen3)
            (add_nonneg (PrimeBV.maxPrimeAPError_nonneg _ _) (by positivity))
      _ = (∑ k ∈ Icc 1 ⌊(N : ℝ) ^ θ⌋₊, ((k.divisors.card : ℝ) ^ 3) * maxPrimeAPError (N : ℝ) k) +
          (2 * (h : ℝ) + 1 + (Nat.log 2 N : ℝ)) * ∑ k ∈ Icc 1 ⌊(N : ℝ) ^ θ⌋₊, ((k.divisors.card : ℝ) ^ 3) := by
          simp_rw [hdist, sum_add_distrib, mul_sum]
      _ ≤ _ := by linarith
  have hδkB : δ_k * primeIterSum N 1 (fun _ => (1 : ℝ)) boxes ∅ θ ≤ δ / 3 := by
    have h1 := mul_le_mul_of_nonneg_left hbox_le hδk.le
    have h2 : δ_k * B_row = δ / 3 := by dsimp [δ_k]; field_simp [hBrow_pos.ne']
    linarith
  change (coeff * directIterIntegral q isLower ids θ - δ) * mainScale N 1 - directRemError N 1 ≤
    coeff * twinIterSieveCount N h ((N : ℝ) ^ cutR q) ids ∅ 1
  simp only [Nat.totient_one, Nat.cast_one, div_one, Real.log_one, zero_div, sub_zero] at hstep
  dsimp only [boxes] at hint_err hδkB
  have hrem_nn := directRemError_nonneg N 1
  by_cases hw_pos : 0 < w
  · have his : isLower = true := decide_eq_true hw_pos
    have hc_pos : 0 < coeff := div_pos (by exact_mod_cast hw_pos) (by positivity)
    have hc_le1 : coeff ≤ 1 := by rwa [abs_of_pos hc_pos] at hcoeff_abs_le1
    simp only [his, ↓reduceIte] at hstep hint_err ⊢
    have hinner : (directIterIntegral q true ids θ - 2 * δ / 3) * mainScale N 1 -
        (directRemError N 1 + (δ / 3) * mainScale N 1) ≤
        twinIterSieveCount N h ((N : ℝ) ^ cutR q) ids ∅ 1 := by
      have hm := mul_le_mul_of_nonneg_left (by linarith [(abs_le.mp hint_err).1] :
        directIterIntegral q true ids θ - 2 * δ / 3 ≤
          primeIterSum N 1 (directKernel q true) (ids.map fun i => (cutR i, cutR (i + 1))) ∅ θ -
            δ_k * primeIterSum N 1 (fun _ => (1 : ℝ)) (ids.map fun i => (cutR i, cutR (i + 1))) ∅ θ) hms_pos.le
      rw [mul_comm (mainScale N 1)] at hm; linarith
    have hmul := mul_le_mul_of_nonneg_left hinner hc_pos.le
    have hc_rem : coeff * directRemError N 1 ≤ directRemError N 1 := mul_le_of_le_one_left hrem_nn hc_le1
    have hc_δ : coeff * (δ * mainScale N 1) ≤ δ * mainScale N 1 :=
      mul_le_of_le_one_left (mul_nonneg hδ.le hms_pos.le) hc_le1
    linarith
  · have hw_neg : w < 0 := lt_of_le_of_ne (not_lt.mp hw_pos) hw_ne0
    have his : isLower = false := decide_eq_false hw_pos
    have hc_neg : coeff < 0 := div_neg_of_neg_of_pos (by exact_mod_cast hw_neg) (by positivity)
    have hneg_le1 : -coeff ≤ 1 := by rwa [abs_of_neg hc_neg] at hcoeff_abs_le1
    simp only [his, Bool.false_eq_true, ↓reduceIte] at hstep hint_err ⊢
    have hinner : twinIterSieveCount N h ((N : ℝ) ^ cutR q) ids ∅ 1 ≤
        (directIterIntegral q false ids θ + 2 * δ / 3) * mainScale N 1 +
          (directRemError N 1 + (δ / 3) * mainScale N 1) := by
      have hm := mul_le_mul_of_nonneg_left (by linarith [(abs_le.mp hint_err).2] :
        primeIterSum N 1 (directKernel q false) (ids.map fun i => (cutR i, cutR (i + 1))) ∅ θ +
            δ_k * primeIterSum N 1 (fun _ => (1 : ℝ)) (ids.map fun i => (cutR i, cutR (i + 1))) ∅ θ ≤
          directIterIntegral q false ids θ + 2 * δ / 3) hms_pos.le
      rw [mul_comm (mainScale N 1)] at hm; linarith
    have hmul := mul_le_mul_of_nonpos_left hinner hc_neg.le
    have hc_rem : (-coeff) * directRemError N 1 ≤ directRemError N 1 := mul_le_of_le_one_left hrem_nn hneg_le1
    have hc_δ : (-coeff) * (δ * mainScale N 1) ≤ δ * mainScale N 1 :=
      mul_le_of_le_one_left (mul_nonneg hδ.le hms_pos.le) hneg_le1
    linarith

theorem twin_direct_sieve_lower_bound (h : ℕ) (η : ℝ) (hη : 0 < η) :
    ∃ N₁ : ℕ, 2 * h + 4 ≤ N₁ ∧ ∀ N : ℕ,
      N₁ ≤ N → SamePrimes2h N h →
      (realDirectIntegral - η) * mainScale N 1 - 35 * directRemError N 1 ≤
        ∑ m ∈ twinRoughCand N h, weightW (occVec N m) := by
  have hlen_wt : weightTable.length = 35 := by decide
  set δ : ℝ := η / 35
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hlist : ∀ l : List (List ℕ × ℕ × ℤ), (∀ row ∈ l, validDirectRowBool row = true) →
      ∃ N_l : ℕ, 2 * h + 4 ≤ N_l ∧ ∀ N : ℕ, N_l ≤ N → SamePrimes2h N h →
        ((l.map directRowIntegral).sum - (l.length : ℝ) * δ) * mainScale N 1 -
          (l.length : ℝ) * directRemError N 1 ≤
        (l.map (fun row => ((row.2.2 : ℝ) / (1000 * (occFact row.1 : ℝ))) *
          twinIterSieveCount N h ((N : ℝ) ^ cutR row.2.1) row.1 ∅ 1)).sum := by
    intro l; induction l with
    | nil => intro _; exact ⟨2 * h + 4, le_rfl, fun _ _ _ => by simp⟩
    | cons r rs ih =>
      intro hv
      obtain ⟨Nr, hNr2h, hNr⟩ := twin_row_sieve_lower_bound h r (hv r List.mem_cons_self) hδ
      obtain ⟨Nrs, hNrs2h, hNrs⟩ := ih fun x hx => hv x (List.mem_cons_of_mem r hx)
      refine ⟨max Nr Nrs, le_trans hNr2h (le_max_left _ _), fun N hN hS => ?_⟩
      have h1 := hNr N ((le_max_left _ _).trans hN) hS
      have h2 := hNrs N ((le_max_right _ _).trans hN) hS
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]; linarith
  obtain ⟨N₁, hN₁2h, hN₁⟩ := hlist weightTable (List.all_eq_true.mp weightTable_all_valid)
  refine ⟨N₁, hN₁2h, fun N hN hS => ?_⟩
  have hmain := hN₁ N hN hS
  rw [hlen_wt, show ((35 : ℕ) : ℝ) * δ = η by dsimp [δ]; ring] at hmain
  rw [twin_sum_weightW_roughCand_eq_table_sum (hN₁2h.trans hN) hS]
  simpa [realDirectIntegral] using hmain

end ChenTwin2h
