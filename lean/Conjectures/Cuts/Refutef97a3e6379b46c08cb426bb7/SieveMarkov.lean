import Conjectures.Cuts.Refutef97a3e6379b46c08cb426bb7.Defs

/-!
The full Selberg mass gives an independent Bernoulli law after normalization.
Its logarithmic moment has local factor g p. At most half the mass can fall
above R if this moment has mean at most (log R)/2.
-/

namespace PreGcd
open Finset

private theorem all_mass (P : Finset ℕ) (g : ℕ → ℝ)
    (h : ∀ p ∈ P, g p < 1) :
    (∑ J ∈ P.powerset, ∏ p ∈ J, g p / (1 - g p)) = (∏ p ∈ P, (1 - g p))⁻¹ := by
  rw [← prod_one_add (f := fun p => g p / (1 - g p)), ← prod_inv_distrib]
  refine prod_congr rfl fun p hp => ?_
  have hn : 0 < 1 - g p := sub_pos.mpr (h p hp)
  field_simp
  ring

private theorem log_moment (P : Finset ℕ) (g : ℕ → ℝ)
    (h : ∀ p ∈ P, g p < 1) :
    (∑ J ∈ P.powerset, (∏ p ∈ J, g p / (1 - g p)) * ∑ p ∈ J, Real.log p) =
    (∏ p ∈ P, (1 - g p))⁻¹ * ∑ p ∈ P, g p * Real.log p := by
  induction P using Finset.induction_on with
  | empty => simp
  | @insert a P ha ih =>
    have hP : ∀ p ∈ P, g p < 1 := fun p hp => h p (mem_insert_of_mem hp)
    have hn : 0 < 1 - g a := sub_pos.mpr (h a (mem_insert_self ..))
    have hshift :
        (∑ J ∈ P.powerset, (∏ p ∈ insert a J, g p / (1 - g p)) *
          ∑ p ∈ insert a J, Real.log p) =
        g a / (1 - g a) * (Real.log a * (∑ J ∈ P.powerset, ∏ p ∈ J, g p / (1 - g p)) +
         ∑ J ∈ P.powerset, (∏ p ∈ J, g p / (1 - g p)) * ∑ p ∈ J, Real.log p) := by
      rw [mul_sum, ← sum_add_distrib, mul_sum]
      refine sum_congr rfl fun J hJ => ?_
      have hnJ : a ∉ J := fun hJ' => ha (mem_powerset.mp hJ hJ')
      rw [prod_insert hnJ, sum_insert hnJ]
      ring
    rw [sum_powerset_insert ha, hshift, ih hP, all_mass P g hP, prod_insert ha,
      sum_insert ha, mul_inv_rev]
    field_simp
    ring

theorem sieve_markov {R : ℕ} (hR : 2 ≤ R) (P : Finset ℕ) (g : ℕ → ℝ)
    (hP : ∀ p ∈ P, 1 ≤ p ∧ 0 ≤ g p ∧ g p < 1)
    (hs : (∑ p ∈ P, g p * Real.log p) ≤ Real.log R / 2) :
    1 / (∑ J ∈ P.powerset.filter (fun J => (∏ p ∈ J, p) ≤ R), ∏ p ∈ J, g p / (1 - g p)) ≤
      2 * (∏ p ∈ P, (1 - g p)) := by
  have hlt : ∀ p ∈ P, g p < 1 := fun p hp => (hP p hp).2.2
  have hprod : 0 < ∏ p ∈ P, (1 - g p) :=
    prod_pos fun p hp => sub_pos.mpr (hlt p hp)
  have hlog : 0 < Real.log (R : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < R from hR))
  let wt := fun J : Finset ℕ => ∏ p ∈ J, g p / (1 - g p)
  let small := P.powerset.filter (fun J => (∏ p ∈ J, p) ≤ R)
  have hsum : Real.log R * (∑ J ∈ P.powerset, wt J) ≤
      Real.log R * (∑ J ∈ small, wt J) +
        ∑ J ∈ P.powerset, wt J * ∑ p ∈ J, Real.log p := by
    unfold small
    rw [sum_filter, mul_sum, mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun J hJ => ?_
    have hJ' := mem_powerset.mp hJ
    have hw : 0 ≤ wt J :=
      prod_nonneg fun p hp =>
        div_nonneg (hP p (hJ' hp)).2.1 (sub_nonneg.mpr (hlt p (hJ' hp)).le)
    split_ifs with h
    · exact le_add_of_nonneg_right
        (mul_nonneg hw (sum_nonneg fun p _ => Real.log_natCast_nonneg p))
    · rw [mul_zero, zero_add, mul_comm]
      apply mul_le_mul_of_nonneg_left _ hw
      have hn : ∀ p ∈ J, (p:ℝ) ≠ 0 := by
        intro p hp
        exact_mod_cast (show p ≠ 0 by have := (hP p (hJ' hp)).1; omega)
      rw [← Real.log_prod hn]
      apply Real.log_le_log (by positivity)
      rw [← Nat.cast_prod (fun i : ℕ => i) J]
      exact_mod_cast (le_of_not_ge h)
  have hb : (∏ p ∈ P, (1 - g p))⁻¹ / 2 ≤ ∑ J ∈ small, wt J := by
    unfold wt at hsum
    rw [all_mass P g hlt, log_moment P g hlt] at hsum
    apply le_of_mul_le_mul_left _ hlog
    unfold wt
    linarith only [hsum, mul_le_mul_of_nonneg_left hs (inv_nonneg.mpr hprod.le)]
  have hpos : 0 < ∑ J ∈ small, wt J := lt_of_lt_of_le (by positivity) hb
  apply (one_div_le hpos (by positivity)).2
  rw [one_div, mul_inv_rev, ← div_eq_mul_inv]
  exact hb

end PreGcd
