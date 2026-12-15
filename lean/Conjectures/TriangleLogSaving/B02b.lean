import Mathlib.Analysis.Real.Sqrt
import Mathlib.Order.Interval.Set.Nat
import Mathlib.Tactic.Linarith

theorem Conjectures.TriangleLogSaving.B02b : (∀ (F : ℝ → ℝ) (p : ℕ → ℝ), Monotone F → F 2 = 0 → StrictMono p → 2 ≤ p 0 →
 (∀ j : ℕ, F (p j) = (j : ℝ) + 1/2) →
 ∀ x : ℝ, 2 ≤ x → {j : ℕ | p j ≤ x}.Finite ∧ |(Set.ncard {j : ℕ | p j ≤ x} : ℝ) - F x| ≤ 1/2) := by
  intro F p hm hz hp _ he x hx
  classical
  have h : ∃ j, x < p j := by
    obtain ⟨j, hj⟩ := exists_nat_gt (F x)
    refine ⟨j, lt_of_not_ge (fun hle => ?_)⟩
    have ht := hm hle
    rw [he] at ht
    linarith
  let k := Nat.find h
  have hk : x < p k := Nat.find_spec h
  have hlt (j : ℕ) (hj : j < k) : p j ≤ x := le_of_not_gt (Nat.find_min h hj)
  have eq : {j : ℕ | p j ≤ x} = Set.Iio k := by
    ext j
    exact ⟨fun hj => lt_of_not_ge (fun hkj => hk.not_ge ((hp.monotone hkj).trans hj)),
      hlt j⟩
  rw [eq, Set.ncard_Iio_nat]
  refine ⟨Set.finite_Iio _, abs_le.mpr ⟨?_, ?_⟩⟩
  · have ht := hm hk.le
    rw [he] at ht
    linarith
  · cases hcase : k with
    | zero => have ht := hm hx; rw [hz] at ht; simp; linarith
    | succ j =>
      have ht := hm (hlt j (by omega))
      rw [he] at ht
      rw [Nat.cast_succ]
      linarith
