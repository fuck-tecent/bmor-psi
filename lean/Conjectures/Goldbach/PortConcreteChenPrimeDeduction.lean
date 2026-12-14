import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.IntervalCases

/- Independent proof of the port of Section4.arith_prime_weighted_deduction
   (Our-Proof/The-global-1-plus-2-Goldbach-conjecture, ArithmeticSieve.lean,
   e4aa0464dba2d3c313ac80a23d45e551191ef868). Use the least prime factor as
   a distinguished element and bound all remaining factors by the larger cutoff. -/

open Finset

theorem Conjectures.Goldbach.PortConcreteChenPrimeDeduction : (by
  classical
  exact
    ∀ (quadratic : Bool) (N : ℕ) (z y b : ℝ), 1 ≤ z → z < y →
      (N : ℝ) ≤ Real.exp b → Real.exp b < z * y^3 →
      let candidates := (Finset.range N).filter (fun p => p.Prime ∧ p.Coprime N)
      let weight : ℕ → ℝ := fun p =>
        if quadratic then Real.log (p : ℝ) * ((p : ℝ) / N) * (1 - (p : ℝ) / N)
        else Real.log (p : ℝ) * (1 - (p : ℝ) / N)
      let good : ℕ → Prop := fun m =>
        m.Prime ∨ ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ m = q*r
      let triple : ℕ → Prop := fun m =>
        ∃ q r s : ℕ, q.Prime ∧ r.Prime ∧ s.Prime ∧ q ≠ r ∧ q ≠ s ∧ r ≠ s ∧ m = q*r*s
      let coefficient : ℕ → ℝ := fun m =>
        if 2 ≤ m ∧ (∀ q ∈ m.primeFactors, z < (q : ℝ)) then
          1 - (((m.primeFactors.filter (fun q : ℕ => z < (q : ℝ) ∧ (q : ℝ) ≤ y)).card : ℝ)/2) -
            ((m.primeFactors.filter (fun q : ℕ => z < (q : ℝ) ∧ q^2 ∣ m)).card : ℝ)
        else 0
      (∑ p ∈ candidates, coefficient (N-p)*weight p) -
        (∑ p ∈ candidates, if triple (N-p) then max (coefficient (N-p)) 0 * weight p else 0) ≤
          ∑ p ∈ (Finset.range N).filter (fun p => p.Prime ∧ p.Coprime N ∧ good (N-p)), weight p) := by
  classical
  intro quad N z y b hz hzy hN hc candidates weight good triple coefficient
  have classify (m : ℕ) (hm : m ≤ N) (hp : 0 < coefficient m) : good m ∨ triple m := by
    dsimp only [coefficient] at hp
    split at hp
    case isFalse => exact (lt_irrefl _ hp).elim
    next h =>
      obtain ⟨hm2, hs⟩ := h
      let small := m.primeFactors.filter (fun q : ℕ => z < (q : ℝ) ∧ (q : ℝ) ≤ y)
      let dup := m.primeFactors.filter (fun q : ℕ => z < (q : ℝ) ∧ q^2 ∣ m)
      change 0 < 1 - (small.card : ℝ) / 2 - (dup.card : ℝ) at hp
      have hs1 : small.card < 2 := by
        exact_mod_cast (by linarith [Nat.cast_nonneg (α := ℝ) dup.card] : (small.card : ℝ) < 2)
      have hd0 : dup.card < 1 := by
        exact_mod_cast (by linarith [Nat.cast_nonneg (α := ℝ) small.card] : (dup.card : ℝ) < 1)
      have sq : Squarefree m := by
        apply Nat.squarefree_iff_prime_squarefree.mpr
        intro q hq hd
        have hqm := hq.mem_primeFactors ((dvd_mul_right q q).trans hd) (by omega)
        have hq' : q ∈ dup := mem_filter.mpr ⟨hqm, hs q hqm, by simpa [sq] using hd⟩
        exact (not_le.mpr hd0) (card_pos.mpr ⟨q, hq'⟩)
      have hprod := Nat.prod_primeFactors_of_squarefree sq
      have hpos : m.primeFactors.Nonempty := Nat.nonempty_primeFactors.mpr (by omega)
      let d := m.primeFactors.min' hpos
      have hd : d ∈ m.primeFactors := min'_mem _ hpos
      have hlarge (q : ℕ) (hq : q ∈ m.primeFactors.erase d) : y ≤ (q : ℝ) := by
        obtain ⟨hne, hmem⟩ := mem_erase.mp hq
        by_contra! he
        have hdq : (d : ℝ) ≤ q := Nat.cast_le.mpr (min'_le _ _ hmem)
        have hsub : ({q,d} : Finset ℕ) ⊆ small := by
          intro i hi
          simp only [mem_insert, mem_singleton] at hi
          rcases hi with rfl | rfl
          · exact mem_filter.mpr ⟨hmem, hs _ hmem, he.le⟩
          · exact mem_filter.mpr ⟨hd, hs _ hd, hdq.trans he.le⟩
        have hc' := card_le_card hsub
        simp [hne] at hc'
        omega
      have ht : m.primeFactors.card ≤ 3 := by
        by_contra! hbig
        have he : 3 ≤ (m.primeFactors.erase d).card := by
          rw [card_erase_of_mem hd]
          omega
        have hy := hz.trans hzy.le
        have hbound (s : Finset ℕ) (hs : ∀ q ∈ s, y ≤ (q : ℝ)) :
            y ^ s.card ≤ ∏ q ∈ s, (q : ℝ) := by
          induction s using Finset.induction_on with
          | empty => simp
          | @insert a s ha ih =>
            rw [card_insert_of_notMem ha, pow_succ', prod_insert ha]
            exact mul_le_mul (hs a (mem_insert_self _ _))
              (ih fun q hq => hs q (mem_insert_of_mem hq))
              (pow_nonneg (zero_le_one.trans hy) _) (by positivity)
        have hrest : y^3 ≤ ∏ q ∈ m.primeFactors.erase d, (q : ℝ) := by
          calc
            _ ≤ y ^ (m.primeFactors.erase d).card := pow_le_pow_right₀ hy he
            _ ≤ _ := hbound _ hlarge
        have H : z * y^3 ≤ (m : ℝ) := by
          calc
            _ ≤ (d : ℝ) * ∏ q ∈ m.primeFactors.erase d, (q : ℝ) :=
              mul_le_mul (hs d hd).le hrest (pow_nonneg (zero_le_one.trans hy) _) (by positivity)
            _ = ∏ q ∈ m.primeFactors, (q : ℝ) := mul_prod_erase _ _ hd
            _ = (m : ℝ) := by
              simpa only [Nat.cast_prod] using congrArg (fun k : ℕ => (k : ℝ)) hprod
        exact hc.not_ge (H.trans ((Nat.cast_le.mpr hm).trans hN))
      have hsize := card_pos.mpr hpos
      have hall : ∀ q ∈ m.primeFactors, Nat.Prime q :=
        fun _ hq => Nat.prime_of_mem_primeFactors hq
      interval_cases hcase : m.primeFactors.card
      · obtain ⟨q, eq⟩ := card_eq_one.mp hcase
        rw [eq] at hall hprod
        simp at hall hprod
        exact Or.inl (Or.inl (hprod ▸ hall))
      · obtain ⟨q, r, hqr, eq⟩ := card_eq_two.mp hcase
        rw [eq] at hall hprod
        simp [hqr] at hall hprod
        exact Or.inl (Or.inr ⟨q, r, hall.1, hall.2, hqr, hprod.symm⟩)
      · obtain ⟨q, r, s, hqr, hqs, hrs, eq⟩ := card_eq_three.mp hcase
        rw [eq] at hall hprod
        simp [hqr, hqs, hrs, ← mul_assoc] at hall hprod
        exact Or.inr ⟨q, r, s, hall.1, hall.2.1, hall.2.2, hqr, hqs, hrs, hprod.symm⟩
  have hset : (Finset.range N).filter (fun p => p.Prime ∧ p.Coprime N ∧ good (N-p)) =
      candidates.filter (fun p => good (N-p)) := by
    ext p
    simp only [candidates, mem_filter, and_assoc]
  rw [hset, sum_filter (s := candidates), ← sum_sub_distrib]
  refine sum_le_sum fun p hpm => ?_
  obtain ⟨hpr, hpp, _⟩ := mem_filter.mp hpm
  have hlt := mem_range.mp hpr
  have hlt' : (p : ℝ) < N := by exact_mod_cast hlt
  have hw : 0 ≤ weight p := by
    have hl := Real.log_nonneg (by exact_mod_cast hpp.one_lt.le : (1 : ℝ) ≤ p)
    have hu : 0 ≤ 1 - (p : ℝ) / N :=
      sub_nonneg.mpr (div_le_one_of_le₀ hlt'.le (by positivity))
    dsimp only [weight]
    split <;> positivity
  have hc1 : coefficient (N-p) ≤ 1 := by
    dsimp only [coefficient]
    split
    · exact (sub_le_self _ (by positivity)).trans (sub_le_self _ (by positivity))
    · norm_num
  have hright : (0 : ℝ) ≤ if good (N-p) then weight p else 0 := by split <;> simp [hw]
  by_cases ht : triple (N-p)
  · rw [ite_eq_left ht]
    exact (sub_nonpos.mpr (mul_le_mul_of_nonneg_right (le_max_left _ _) hw)).trans hright
  rw [ite_eq_right ht, sub_zero]
  by_cases hg : good (N-p)
  · rw [ite_eq_left hg]
    simpa using mul_le_mul_of_nonneg_right hc1 hw
  · rw [ite_eq_right hg]
    have hnon : coefficient (N-p) ≤ 0 :=
      le_of_not_gt (fun h => (classify _ (Nat.sub_le N p) h).elim hg ht)
    exact mul_nonpos_of_nonpos_of_nonneg hnon hw
