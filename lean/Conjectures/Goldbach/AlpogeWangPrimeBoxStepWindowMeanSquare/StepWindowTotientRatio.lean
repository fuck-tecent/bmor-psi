import Mathlib

open Finset
open scoped BigOperators

namespace StepWindowTotientRatio

private theorem prod_le_card_add_one (S : Finset ℕ) (hS : ∀ p ∈ S, 2 ≤ p) :
    (∏ p ∈ S, (p : ℝ)/((p : ℝ)-1)) ≤ (S.card : ℝ)+1 := by
  induction S using Finset.induction_on_max with
  | empty => simp
  | insert a s hmax ih =>
    have has : a ∉ s := fun ha => (lt_irrefl a) (hmax a ha)
    have ha : 2 ≤ a := hS _ (Finset.mem_insert_self ..)
    have hs (p : ℕ) (hp : p ∈ s) : 2 ≤ p := hS p (Finset.mem_insert_of_mem hp)
    have hsub : s ⊆ Finset.Ico 2 a := fun p hp => Finset.mem_Ico.mpr ⟨hs p hp,hmax p hp⟩
    have hcard : s.card + 2 ≤ a := by
      have h := Finset.card_le_card hsub
      rw [Nat.card_Ico] at h
      omega
    have hc : (s.card : ℝ)+2 ≤ a := by exact_mod_cast hcard
    have hapos : 0 < (a : ℝ)-1 := by
      have ha' : (2 : ℝ) ≤ a := by exact_mod_cast ha
      linarith
    have hfactor : 0 ≤ (a : ℝ)/((a : ℝ)-1) := div_nonneg (Nat.cast_nonneg _) hapos.le
    have hden : 0 < (s.card : ℝ)+1 := by positivity
    rw [Finset.prod_insert has, Finset.card_insert_of_notMem has, Nat.cast_add, Nat.cast_one]
    calc
      _ ≤ ((a : ℝ)/((a : ℝ)-1))*((s.card : ℝ)+1) := mul_le_mul_of_nonneg_left (ih hs) hfactor
      _ ≤ ((s.card : ℝ)+2)/((s.card : ℝ)+1)*((s.card : ℝ)+1) := by
        apply mul_le_mul_of_nonneg_right _ hden.le
        apply (div_le_div_iff₀ hapos hden).mpr
        nlinarith only [hc]
      _ = _ := by rw [div_mul_cancel₀ _ hden.ne']; ring

theorem n_div_totient_le (n : ℕ) (hn : 0 < n) :
    (n : ℝ)/(n.totient : ℝ) ≤ 1+Real.log (n : ℝ)/Real.log 2 := by
  let S := n.primeFactors
  have hs (p : ℕ) (hp : p ∈ S) : 2 ≤ p := (Nat.prime_of_mem_primeFactors hp).two_le
  have hTwo : (2 : ℕ)^S.card ≤ n := by
    calc
      _ = ∏ p ∈ S, (2 : ℕ) := (Finset.prod_const 2).symm
      _ ≤ ∏ p ∈ S, p := Finset.prod_le_prod' fun p hp => hs p hp
      _ ≤ n := Nat.le_of_dvd hn (Nat.prod_primeFactors_dvd n)
  have hLog : (S.card : ℝ) ≤ Real.log (n : ℝ)/Real.log 2 := by
    apply (le_div_iff₀ (Real.log_pos one_lt_two)).mpr
    have h := Real.log_le_log (by positivity : 0 < (2 : ℝ)^S.card)
      (by exact_mod_cast hTwo : (2 : ℝ)^S.card ≤ (n : ℝ))
    rwa [Real.log_pow] at h
  have hq := congrArg (fun q : ℚ => (q : ℝ)) (Nat.totient_eq_mul_prod_factors n)
  push_cast at hq
  have hnz : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have ratio : (n : ℝ)/(n.totient : ℝ) = ∏ p ∈ S, (p : ℝ)/((p : ℝ)-1) := by
    rw [hq, ← div_div, div_self hnz, one_div, ← Finset.prod_inv_distrib]
    refine Finset.prod_congr rfl fun p hp => ?_
    have hp' : (2 : ℝ) ≤ p := by exact_mod_cast hs p hp
    have hp0 : (p : ℝ) ≠ 0 := by linarith
    have hp1 : (p : ℝ)-1 ≠ 0 := by linarith
    rw [show (1 - (p : ℝ)⁻¹) = ((p : ℝ)-1)/p by field_simp, inv_div]
  rw [ratio]
  exact (prod_le_card_add_one S hs).trans (by linarith)

end StepWindowTotientRatio
