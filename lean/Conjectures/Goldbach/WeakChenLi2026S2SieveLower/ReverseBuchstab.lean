import Conjectures.Goldbach.WeakChenLi2026S2SieveLower.ReverseMass

/-!
# Splitting the two ordinary Rosser masses at the largest prime

We use the set weights of PortWangSieveS1BaseCountLowerPremise.SieveLayers
(adapted there from logtrusoul, Dyadic2kLitRiNarrowStripSieve, Apache-2.0)
and the powerset conversion of PortWangSieveS1BaseCountLowerPremise.Prefixes
at goldbach-proofs 535756d182695a46dcc52db63def774131db933d.
Removing the largest prime swaps the parity of each remaining initial segment.
The first upper-sieve test costs a cube.
-/

noncomputable section
namespace Wang2.Reverse

open Finset Dyadic2k.RI WangSieve
open scoped Classical
open private Dyadic2k.RI.upperRosserWeight_prod_eq_setWeight from
  Conjectures.Goldbach.PortWangSieveS1BaseCountLowerPremise.SieveLayers

theorem V_eq (P : Finset ℕ) :
    rosserDensityProduct P = 1 - ∑ p ∈ P, (1 / ((p:ℝ)-1)) *
      rosserDensityProduct (P.filter (· < p)) := by
  simpa only [rosserDensityProduct, ← sub_eq_add_neg, neg_mul, sum_neg_distrib] using
    prod_one_add_ordered P (fun p => -(1 / ((p:ℝ)-1)))

private theorem split_max (P : Finset ℕ) (F : Finset ℕ → ℝ) :
    (∑ s ∈ P.powerset, F s) = F ∅ +
      ∑ p ∈ P, ∑ s ∈ (P.filter (· < p)).powerset, F (insert p s) := by
  induction P using Finset.induction_on_max with
  | empty => simp
  | insert p P h ih =>
    have hp : p ∉ P := fun h' => (h p h').false
    have heq : (insert p P).filter (· < p) = P := by
      rw [filter_insert, ite_eq_right (lt_irrefl _), filter_true_of_mem h]
    rw [sum_powerset_insert hp, sum_insert hp, heq, ih, add_comm
      (∑ s ∈ P.powerset, F (insert p s)), ← add_assoc]
    congr 2
    apply sum_congr rfl
    intro q hq
    rw [filter_insert, ite_eq_right (h q hq).not_gt]

private def term (b : Bool) (d : ℕ) (s : Finset ℕ) : ℝ :=
  (if b then upperRosserSetWeight (d+1) s else lowerRosserSetWeight (d+1) s) *
    ∏ p ∈ s, phiWeight p

private theorem mass_sum {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ 2 < p)
    (b : Bool) (d : ℕ) :
    mass b d P = ∑ s ∈ P.powerset, term b d s := by
  have hp (p) (h : p ∈ P) := (hP p h).1
  have ho (p) (h : p ∈ P) : p.Prime ∧ Odd p :=
    ⟨hp p h, (hp p h).odd_of_ne_two (hP p h).2.ne'⟩
  have hs (n) (hn : rosserArithmeticWeight P (d+1) b n ≠ 0) :
      n ∈ (P.prod id).divisors ∧ Odd n ∧ n ≤ d+1 := by
    obtain ⟨hd,ho,hl,_⟩ := rosserArithmeticWeight_support _ _ _ ho hn
    exact ⟨hd,ho,hl.le⟩
  rw [mass, oddMass_on_sets hp _ hs]
  apply sum_congr rfl
  intro s h
  unfold term
  congr 1
  cases b
  · exact lower_on_prod hp (mem_powerset.mp h)
  · have hsq : Squarefree (P.prod id) := by
      have ht := Nat.squarefree_prod_primeFactors (P.prod id)
      rwa [primeSet_factors hp] at ht
    exact Dyadic2k.RI.upperRosserWeight_prod_eq_setWeight hsq
      (by rw [primeSet_factors hp]; exact mem_powerset.mp h)

private theorem peel {p d : ℕ} (hp : 0 < p) (n : ℕ) :
    p * n < d+1 ↔ n < d/p+1 := by
  rw [Nat.lt_succ_iff, Nat.lt_succ_iff, Nat.le_div_iff_mul_le hp, mul_comm]

private theorem peel_lower {p d : ℕ} {s : Finset ℕ} (hp : 0 < p)
    (hs : ∀ q ∈ s, q < p) :
    LowerRosserAdmissibleSet (d+1) (insert p s) ↔
      UpperRosserAdmissibleSet (d/p+1) s := by
  have hnp : p ∉ s := fun h => (hs p h).false
  have ht : (insert p s).filter (p ≤ ·) = {p} := by
    rw [filter_insert, ite_eq_left le_rfl, filter_false_of_mem (fun q hq => (hs q hq).not_ge)]
    rfl
  constructor
  · intro h q hq
    have H := h q (mem_insert_of_mem hq)
    rw [filter_insert, ite_eq_left (hs q hq).le, card_insert_of_notMem
      (fun hm => hnp (mem_filter.mp hm).1), Nat.even_add_one,
      prod_insert (fun hm => hnp (mem_filter.mp hm).1), id_eq, mul_assoc, peel hp] at H
    exact H
  · rintro h q hq
    rcases mem_insert.mp hq with rfl|hq
    · simp [ht]
    rw [filter_insert, ite_eq_left (hs q hq).le, card_insert_of_notMem
      (fun hm => hnp (mem_filter.mp hm).1), Nat.even_add_one,
      prod_insert (fun hm => hnp (mem_filter.mp hm).1), id_eq, mul_assoc, peel hp]
    exact h q hq

private theorem peel_upper {p d : ℕ} {s : Finset ℕ} (hp : 0 < p)
    (hs : ∀ q ∈ s, q < p) :
    UpperRosserAdmissibleSet (d+1) (insert p s) ↔
      p^3 ≤ d ∧ LowerRosserAdmissibleSet (d/p+1) s := by
  have hnp : p ∉ s := fun h => (hs p h).false
  have ht : (insert p s).filter (p ≤ ·) = {p} := by
    rw [filter_insert, ite_eq_left le_rfl, filter_false_of_mem (fun q hq => (hs q hq).not_ge)]
    rfl
  constructor
  · intro h
    constructor
    · have H := h p (mem_insert_self _ _)
      simpa [ht, Nat.lt_succ_iff, pow_succ, mul_comm] using H
    intro q hq
    have H := h q (mem_insert_of_mem hq)
    rw [filter_insert, ite_eq_left (hs q hq).le, card_insert_of_notMem
      (fun hm => hnp (mem_filter.mp hm).1), Nat.even_add_one, not_not,
      prod_insert (fun hm => hnp (mem_filter.mp hm).1), id_eq, mul_assoc, peel hp] at H
    exact H
  · rintro ⟨hc,h⟩ q hq
    rcases mem_insert.mp hq with rfl|hq
    · simpa [ht, Nat.lt_succ_iff, pow_succ, mul_comm] using hc
    rw [filter_insert, ite_eq_left (hs q hq).le, card_insert_of_notMem
      (fun hm => hnp (mem_filter.mp hm).1), Nat.even_add_one, not_not,
      prod_insert (fun hm => hnp (mem_filter.mp hm).1), id_eq, mul_assoc, peel hp]
    exact h q hq

private theorem lower_insert {p : ℕ} {s : Finset ℕ} (hp : 0 < p)
    (hs : ∀ q ∈ s, q < p) (d : ℕ) :
    term false d (insert p s) = -(phiWeight p * term true (d/p) s) := by
  have hnp : p ∉ s := fun h => (hs p h).false
  simp only [term, Bool.false_eq_true, ite_false, ite_true, lowerRosserSetWeight,
    upperRosserSetWeight, prod_insert hnp, id_eq, peel hp, peel_lower hp hs,
    card_insert_of_notMem hnp, Nat.even_add_one]
  split_ifs <;> ring

private theorem upper_insert {p : ℕ} {s : Finset ℕ} (hp : 0 < p)
    (hs : ∀ q ∈ s, q < p) (d : ℕ) :
    term true d (insert p s) =
      -(phiWeight p * (if p^3 ≤ d then term false (d/p) s else 0)) := by
  have hnp : p ∉ s := fun h => (hs p h).false
  simp only [term, Bool.false_eq_true, ite_false, ite_true, lowerRosserSetWeight,
    upperRosserSetWeight, prod_insert hnp, id_eq, peel hp, peel_upper hp hs,
    card_insert_of_notMem hnp, Nat.even_add_one]
  by_cases hc : p^3 ≤ d
  · simp only [hc, true_and, ite_true]
    split_ifs <;> ring
  · simp [hc]

theorem mass_lower {d : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, Nat.Prime p ∧ 2 < p)
    (hd : 0 < d) :
    mass false d P = 1 - ∑ p ∈ P, (1 / ((p:ℝ)-1)) *
      mass true (d/p) (P.filter (· < p)) := by
  have he : term false d ∅ = 1 := by
    simp [term, lowerRosserSetWeight, LowerRosserAdmissibleSet, hd]
  rw [mass_sum hP, split_max, he, sub_eq_add_neg, ← sum_neg_distrib]
  congr 1
  apply sum_congr rfl
  intro p hp
  have hP' (q : ℕ) (hq : q ∈ P.filter (· < p)) := hP q (mem_filter.mp hq).1
  rw [mass_sum hP', mul_sum, ← sum_neg_distrib]
  apply sum_congr rfl
  intro s hs
  exact lower_insert (hP _ hp).1.pos (fun _ h => (mem_filter.mp (mem_powerset.mp hs h)).2) d

theorem mass_upper {d : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, Nat.Prime p ∧ 2 < p)
    (hd : 0 < d) :
    mass true d P = 1 - ∑ p ∈ P, (1 / ((p:ℝ)-1)) *
      (if p^3 ≤ d then mass false (d/p) (P.filter (· < p)) else 0) := by
  have he : term true d ∅ = 1 := by
    simp [term, upperRosserSetWeight, UpperRosserAdmissibleSet, hd]
  rw [mass_sum hP, split_max, he, sub_eq_add_neg, ← sum_neg_distrib]
  congr 1
  apply sum_congr rfl
  intro p hp
  have hP' (q : ℕ) (hq : q ∈ P.filter (· < p)) := hP q (mem_filter.mp hq).1
  rw [mass_sum hP', ite_sum_zero, mul_sum, ← sum_neg_distrib]
  apply sum_congr rfl
  intro s hs
  exact upper_insert (hP _ hp).1.pos (fun _ h => (mem_filter.mp (mem_powerset.mp hs h)).2) d

end Wang2.Reverse
