import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Intervals

theorem Conjectures.TriangleLogSaving.A01c : (∀ R : ℕ → ℝ,
let S := fun n : ℕ => ∑ k ∈ Finset.Icc 1 n, R k
∀ n h : ℕ, 0 < h → 2*h ≤ n →
  (∑ s ∈ Finset.range h, (S (n-s) - S (n-h-s))) =
  ∑ s ∈ Finset.range h, ∑ t ∈ Finset.range h, R (n-s-t)) := by
  intro R S n h _ hn
  have step (m : ℕ) : S (m+1) = R (m+1) + S m := by
    have e : Finset.Icc 1 (m+1) = insert (m+1) (Finset.Icc 1 m) := by
      ext i
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    unfold S
    rw [e, Finset.sum_insert (by simp)]
  have aux (m d : ℕ) (hd : d ≤ m) :
      S m - S (m-d) = ∑ i ∈ Finset.range d, R (m-i) := by
    induction d with
    | zero => simp
    | succ d ih =>
      rw [Finset.sum_range_succ, ← ih (by omega)]
      have he : S (m-d) = R (m-d) + S (m-(d+1)) := by
        simpa only [show m-(d+1)+1 = m-d by omega] using step (m-(d+1))
      rw [he, add_comm (R (m-d)), ← sub_sub, sub_add_cancel]
  apply Finset.sum_congr rfl
  intro s hs
  have := Finset.mem_range.mp hs
  rw [show n-h-s = n-s-h by omega]
  exact aux (n-s) h (by omega)
