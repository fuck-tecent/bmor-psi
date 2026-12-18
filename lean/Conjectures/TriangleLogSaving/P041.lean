import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Positivity
open Finset

set_option maxHeartbeats 1500000 in
theorem Conjectures.TriangleLogSaving.P041 : (∀ (U : Finset ℕ) (x : ℕ),
  (∀ p ∈ U, Nat.Prime p ∧ 2 < p) →
  let oddContrib : ℕ → ℝ := fun n =>
    ∑ p ∈ U,
      (if 1 ≤ Nat.log p n ∧ n = p ^ (Nat.log p n) then
        (if Even (Nat.log p n) then Real.log (p : ℝ) else -Real.log (p : ℝ))
       else 0)
  let evenContrib : ℕ → ℝ := fun n =>
    ∑ p ∈ U,
      (if 1 ≤ Nat.log (p + 1) n ∧ n = (p + 1) ^ (Nat.log (p + 1) n) then
        Real.log ((p + 1 : ℕ) : ℝ)
       else 0)
  let Δ : ℕ → ℝ := fun n => oddContrib n + evenContrib n
  (∑ n ∈ Finset.Icc 1 x, |Δ n|) =
    (∑ p ∈ U, ∑ _k ∈ (Finset.Icc 1 x).filter (fun k : ℕ => p ^ k ≤ x), Real.log (p : ℝ)) +
    (∑ p ∈ U, ∑ _k ∈ (Finset.Icc 1 x).filter (fun k : ℕ => (p + 1) ^ k ≤ x),
      Real.log ((p + 1 : ℕ) : ℝ))) := by
  intro U x hu O E D
  let T := fun m n : ℕ => 1 ≤ Nat.log m n ∧ n = m ^ Nat.log m n
  let F := fun m n : ℕ => if 1 ≤ Nat.log m n ∧ n = m ^ Nat.log m n then Real.log m else 0
  have odd (p : ℕ) (hp : p ∈ U) := (hu p hp).1.odd_of_ne_two (hu p hp).2.ne'
  have ep (n : ℕ) : 0 ≤ E n := by
    apply sum_nonneg
    intro p _
    split_ifs
    · exact Real.log_nonneg (by exact_mod_cast Nat.succ_pos p)
    · exact le_rfl
  have pt (n : ℕ) : |D n| = (∑ p ∈ U, F p n) + E n := by
    by_cases h : ∃ p ∈ U, T p n
    · obtain ⟨p,hp,l,e⟩ := h
      have no (q : ℕ) (hq : q ∈ U) (hne : q ≠ p) : ¬ T q n := by
        rintro ⟨a,b⟩
        have dv : q ∣ n := b.symm ▸ dvd_pow_self q (show Nat.log q n ≠ 0 by omega)
        apply hne
        apply (Nat.prime_dvd_prime_iff_eq (hu q hq).1 (hu p hp).1).mp
        exact (hu q hq).1.dvd_of_dvd_pow (e ▸ dv : q ∣ p ^ Nat.log p n)
      have ne : E n = 0 := by
        apply sum_eq_zero
        intro q hq
        apply ite_eq_right
        rintro ⟨a,b⟩
        have on : Odd n := e.symm ▸ (odd p hp).pow
        have en : Even n := b.symm ▸ (odd q hq).add_one.pow_of_ne_zero (by omega)
        exact (Nat.not_even_iff_odd.mpr on) en
      unfold D O
      rw [ne,add_zero,add_zero,sum_eq_single_of_mem p hp (fun q hq hn => ite_eq_right (no q hq hn)),
        sum_eq_single_of_mem p hp (fun q hq hn => show F q n = 0 from ite_eq_right (no q hq hn))]
      have a : 0 ≤ Real.log (p:ℝ) := Real.log_nonneg (by exact_mod_cast (hu p hp).1.pos)
      unfold F
      simp only [T,ite_eq_left (And.intro l e)]
      split <;> simp only [abs_neg,abs_of_nonneg a]
    · push Not at h
      have e : O n = 0 := sum_eq_zero (fun p hp => ite_eq_right (h p hp))
      have f : (∑ p ∈ U, F p n) = 0 := sum_eq_zero (fun p hp => ite_eq_right (h p hp))
      simp [D,e,f,abs_of_nonneg (ep n)]
  have count (m : ℕ) (hm : 1 < m) :
      (∑ n ∈ Icc 1 x, F m n) = ∑ _k ∈ (Icc 1 x).filter (fun k => m^k ≤ x), Real.log m := by
    unfold F
    rw [← sum_filter]
    refine sum_bij' (fun n _ => Nat.log m n) (fun k _ => m^k) ?_ ?_ ?_ ?_ (by intros;rfl)
    · intro n hn
      obtain ⟨⟨a,b⟩,l,e⟩ := (by simpa only [mem_filter,mem_Icc] using hn :
        (1 ≤ n ∧ n ≤ x) ∧ 1 ≤ Nat.log m n ∧ n = m ^ Nat.log m n)
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨l,(Nat.log_le_self _ _).trans b⟩,e ▸ b⟩
    · intro k hk
      obtain ⟨l,r⟩ := mem_filter.mp hk
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.one_le_pow _ _ (by omega),r⟩,by rw [Nat.log_pow hm];exact ⟨(mem_Icc.mp l).1,rfl⟩⟩
    · exact fun n hn => (mem_filter.mp hn).2.2.symm
    · exact fun k _ => Nat.log_pow hm k
  simp_rw [pt]
  rw [sum_add_distrib,sum_comm]
  congr 1
  · exact sum_congr rfl fun p hp => count p (hu p hp).1.one_lt
  · unfold E
    rw [sum_comm]
    exact sum_congr rfl fun p hp => count (p+1) (Nat.succ_lt_succ (hu p hp).1.pos)
