import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open Finset Filter

namespace WuSingularTail

private noncomputable def factor (n : ℕ) : ℝ := 1 - 1 / ((n : ℝ) - 1) ^ 2

private noncomputable def term (n : ℕ) : ℝ :=
  if n.Prime ∧ 2 < n then factor n else 1

private theorem factor_bounds {n : ℕ} (hn : 3 ≤ n) : 0 ≤ factor n ∧ factor n ≤ 1 := by
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hsq : (1 : ℝ) ≤ ((n : ℝ) - 1) ^ 2 := by nlinarith [sq_nonneg ((n : ℝ) - 2)]
  unfold factor
  constructor
  · have hd := (div_le_one (by linarith : 0 < ((n : ℝ) - 1) ^ 2)).mpr hsq
    linarith
  · have hd : (0 : ℝ) ≤ 1 / ((n : ℝ) - 1) ^ 2 := by positivity
    linarith

private theorem term_bounds (n : ℕ) : 0 ≤ term n ∧ term n ≤ 1 := by
  unfold term
  split_ifs with h
  · exact factor_bounds h.2
  · exact ⟨zero_le_one, le_rfl⟩

private theorem term_multipliable : Multipliable term := by
  let V (s : Finset ℕ) := ∏ n ∈ s, term n
  refine ⟨⨅ s, V s, tendsto_atTop_ciInf (f := V) ?_ ?_⟩
  · exact prod_anti_set_of_le_one₀ (fun n => (term_bounds n).1) (fun n => (term_bounds n).2)
  · refine ⟨0, ?_⟩
    rintro _ ⟨s, rfl⟩
    exact prod_nonneg fun n _ => (term_bounds n).1

private theorem telescope (P : ℕ) (hP : 3 ≤ P) (L : ℕ) :
    (∏ k ∈ range L, factor (P + 1 + k)) =
      ((P : ℝ) - 1) / P * (((P : ℝ) + L) / ((P : ℝ) + L - 1)) := by
  have hp : (3 : ℝ) ≤ P := by exact_mod_cast hP
  induction L with
  | zero =>
    simp only [prod_range_zero, Nat.cast_zero, add_zero]
    field_simp [show (P : ℝ) ≠ 0 by linarith, show (P : ℝ) - 1 ≠ 0 by linarith]
  | succ L ih =>
    rw [prod_range_succ, ih]
    unfold factor
    push_cast
    have hL : (0 : ℝ) ≤ L := Nat.cast_nonneg _
    have step (x : ℝ) (hx : 2 ≤ x) :
        x / (x - 1) * (1 - 1 / x ^ 2) = (x + 1) / x := by
      field_simp [show x ≠ 0 by linarith, show x - 1 ≠ 0 by linarith]
      ring
    rw [mul_assoc, show (P : ℝ) + 1 + L - 1 = P + L by ring,
      show (P : ℝ) + ((L : ℝ) + 1) = P + L + 1 by ring, add_sub_cancel_right]
    exact congrArg (((P : ℝ) - 1) / P * ·) (step (P + L) (by linarith))

private theorem start (P : ℕ) :
    (∏ n ∈ range (P + 1), term n) =
      ∏ n ∈ (Icc 3 P).filter Nat.Prime, factor n := by
  unfold term
  rw [← prod_filter]
  congr 1
  ext n
  simp only [mem_filter, mem_range, mem_Icc]
  constructor
  · rintro ⟨hlt, hp, hodd⟩
    exact ⟨⟨hodd, Nat.lt_succ_iff.mp hlt⟩, hp⟩
  · rintro ⟨⟨hodd, hle⟩, hp⟩
    exact ⟨Nat.lt_succ_of_le hle, hp, hodd⟩

private theorem lower_nat (P : ℕ) (hP : 3 ≤ P) :
    ((P : ℝ) - 1) / P * (∏ n ∈ (Icc 3 P).filter Nat.Prime, factor n) ≤ ∏' n, term n := by
  have hp : (3 : ℝ) ≤ P := by exact_mod_cast hP
  have hp0 : 0 ≤ ((P : ℝ) - 1) / P := by apply div_nonneg <;> linarith
  apply ge_of_tendsto term_multipliable.hasProd.tendsto_prod_nat
  filter_upwards [eventually_ge_atTop (P + 1)] with n hn
  obtain ⟨L, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [prod_range_add, start, mul_comm (((P : ℝ) - 1) / P)]
  apply mul_le_mul_of_nonneg_left _ (prod_nonneg fun k hk => (factor_bounds (mem_Icc.mp (mem_filter.mp hk).1).1).1)
  calc
    _ ≤ ((P : ℝ) - 1) / P * (((P : ℝ) + L) / ((P : ℝ) + L - 1)) := by
      apply le_mul_of_one_le_right hp0
      have hL : (0 : ℝ) ≤ L := Nat.cast_nonneg _
      rw [one_le_div (by linarith)]
      linarith
    _ = _ := (telescope P hP L).symm
    _ ≤ ∏ k ∈ range L, term (P + 1 + k) := by
      apply prod_le_prod₀
      · intro k _
        exact (factor_bounds (by omega)).1
      · intro k _
        unfold term
        split_ifs
        · exact le_rfl
        · exact (factor_bounds (by omega)).2

/-- An explicit lower bound for the full prime product from a truncation at any `P ≥ 3`. -/
theorem prime_product_lower (P : ℕ) (hP : 3 ≤ P) :
    ((P : ℝ) - 1) / P *
      (∏ p ∈ (Icc 3 P).filter Nat.Prime, (1 - 1 / ((p : ℝ) - 1) ^ 2)) ≤
      ∏' p : Nat.Primes, (if 2 < p.val then 1 - 1 / ((p.val : ℝ) - 1) ^ 2 else 1) := by
  have hsub : Function.mulSupport term ⊆ {n : ℕ | n.Prime} := by
    intro n hn
    by_contra h
    change ¬ n.Prime at h
    exact hn (by simp [term, h])
  calc
    _ ≤ ∏' n, term n := lower_nat P hP
    _ = ∏' p : Nat.Primes, term p.val := (tprod_subtype_eq_of_mulSupport_subset hsub).symm
    _ = _ := tprod_congr fun p => by simp [term, factor, p.property]

end WuSingularTail
