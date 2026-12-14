import Mathlib

open Finset Filter Topology
open scoped Classical
noncomputable section
namespace Ogp.Amp

/-- Inclusion-exclusion stopped at the prescribed cardinality. -/
def trunc (P : Finset ℕ) (x : ℕ → ℝ) (m : ℕ) : ℝ :=
  ∑ D ∈ P.powerset.filter (fun D => D.card ≤ m), (-1:ℝ)^D.card * ∏ p ∈ D, x p

lemma trunc_insert {P : Finset ℕ} {p : ℕ} (hp : p ∉ P) (x : ℕ → ℝ) (m : ℕ) :
    trunc (insert p P) x (m+1) = trunc P x (m+1) - x p * trunc P x m := by
  unfold trunc
  simp only [sum_filter]
  rw [sum_powerset_insert hp,sub_eq_add_neg,mul_sum,← sum_neg_distrib]
  congr 1
  refine sum_congr rfl fun D hd => ?_
  have hn := notMem_mono (mem_powerset.mp hd) hp
  simp only [card_insert_of_notMem hn,prod_insert hn,pow_succ,Nat.add_le_add_iff_right]
  split <;> ring

lemma trunc_zero (P : Finset ℕ) (x : ℕ → ℝ) : trunc P x 0 = 1 := by
  have he : P.powerset.filter (fun D => D.card ≤ 0) = {∅} := by
    ext D
    simp only [mem_filter,mem_powerset,Nat.le_zero,card_eq_zero,mem_singleton]
    exact ⟨fun h => h.2,fun h => ⟨h.symm ▸ empty_subset _,h⟩⟩
  rw [trunc,he]
  simp

/-- The parity comparison holds for every real choice in the unit cube. -/
lemma alternate (P : Finset ℕ) (x : ℕ → ℝ) (hx : ∀ p ∈ P, 0 ≤ x p ∧ x p ≤ 1)
    (r : ℕ) : (∏ p ∈ P, (1 - x p)) ≤ trunc P x (2*r) ∧
      trunc P x (2*r+1) ≤ (∏ p ∈ P, (1-x p)) := by
  induction P using Finset.induction_on generalizing r with
  | empty => simp [trunc,sum_filter]
  | @insert p P hp ih =>
    have hxp := hx p (mem_insert_self ..)
    have h := ih (fun q hq => hx q (mem_insert_of_mem hq))
    rw [prod_insert hp,trunc_insert hp]
    constructor
    · cases r with
      | zero =>
        rw [mul_zero,trunc_zero]
        refine (mul_le_mul_of_nonneg_right (sub_le_self _ hxp.1)
          (prod_nonneg fun q hq => sub_nonneg.mpr (hx q (mem_insert_of_mem hq)).2)).trans ?_
        rw [one_mul]
        exact (prod_le_one₀ (fun q hq => sub_nonneg.mpr (hx q (mem_insert_of_mem hq)).2)
            fun q hq => sub_le_self _ (hx q (mem_insert_of_mem hq)).1)
      | succ r =>
        rw [show 2 * (r+1) = 2*r+1+1 by omega,trunc_insert hp,sub_mul,one_mul]
        refine sub_le_sub ?_ (mul_le_mul_of_nonneg_left (h r).2 hxp.1)
        simpa only [show 2 * (r+1) = 2*r+1+1 by omega] using (h (r+1)).1
    · rw [sub_mul,one_mul]
      exact sub_le_sub (h r).2 (mul_le_mul_of_nonneg_left (h r).1 hxp.1)

end Ogp.Amp
end
