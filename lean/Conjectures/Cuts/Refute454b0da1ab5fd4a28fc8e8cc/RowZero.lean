import Conjectures.Cuts.Refute454b0da1ab5fd4a28fc8e8cc.Base

/-! Bounds for uncentered rows outside the range of the discrepancy estimate. -/

namespace TFI
open Finset

private lemma first_bound {q : ℕ} (K N : ℕ) (a b : ZMod q) :
    counts K N a b ≤ (N:ℝ)+1 := by
  unfold counts
  rw [← Nat.cast_one, ← Nat.cast_add, Nat.cast_le]
  apply le_trans _ (card_range (N+1)).le
  apply card_le_card_of_injOn Prod.fst
  · intro v hv
    have he := (mem_filter.mp hv).2.1
    apply mem_range.mpr
    omega
  · intro v hv w hw h
    have hv' := (mem_filter.mp hv).2.1
    have hw' := (mem_filter.mp hw).2.1
    exact Prod.ext h (by omega)

theorem row_zero {q : ℕ} [Fact q.Prime] (K N : ℕ) :
    row (q:=q) K N 0 ≤ (q:ℝ)*((N:ℝ)+1)^2 := by
  calc
    _ ≤ ∑ _a : ZMod q, ((N:ℝ)+1)^2 := by
      refine sum_le_sum fun a _ => ?_
      rw [sum_eq_single ((N:ZMod q)-a)]
      · split
        · rw [sub_zero]
          exact pow_le_pow_left₀ (Nat.cast_nonneg _) (first_bound K N a ((N:ZMod q)-a)) 2
        · positivity
      · intro b _ hb
        apply ite_eq_right
        intro he
        exact hb (by rw [he.2.2.2, add_comm, add_sub_cancel_right])
      · simp
    _ = _ := by rw [sum_const, nsmul_eq_mul, card_univ, ZMod.card]

private lemma no_odd_pair {q : ℕ} (K N : ℕ) (hn : ¬ Even N) (a b : ZMod q) :
    counts K N a b = 0 := by
  unfold counts
  rw [Nat.cast_eq_zero, card_eq_zero, eq_empty_iff_forall_notMem]
  intro v hv
  obtain ⟨hmem,heq,_⟩ := mem_filter.mp hv
  obtain ⟨hx,hy⟩ := mem_product.mp hmem
  apply hn
  rw [← heq]
  exact Odd.add_odd (mem_filter.mp hx).2.2.1 (mem_filter.mp hy).2.2.1

theorem row_odd {q : ℕ} [Fact q.Prime] (K N : ℕ) (hn : ¬ Even N) :
    row (q:=q) K N 0 = 0 := by
  simp [row, no_odd_pair K N hn]

end TFI
