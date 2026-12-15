import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.Sqrt
import Mathlib.Data.Nat.Bitwise
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Push
import Mathlib.Tactic.Tauto
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Nat.Dist
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
lemma noPair : ∀ u : Fin 801, Nat.Coprime (305423+u.val) (Nat.factorial 900) →
    ¬ Nat.Coprime (1049714-(305423+u.val)) (Nat.factorial 900) := by decide +kernel
lemma cop {p : ℕ} (h : p.Prime) (hp : 900 < p) : Nat.Coprime p (Nat.factorial 900) :=
  h.coprime_iff_not_dvd.mpr (fun e => (Nat.not_le.mpr hp) ((Nat.Prime.dvd_factorial h).mp e))
theorem Conjectures.Cuts.Refute8570985c3b0f4f3bf5ee7b24 : ¬ (by
  classical
  exact
    ∀ k : ℕ, 20 ≤ k →
      let N : ℕ := 2 ^ k
      ∀ n : ℕ, N ≤ n → n < 2*N → Even n →
        let P := (Finset.Icc 5 (N/2)).filter (fun p => Nat.Prime p ∧ Nat.Prime (n-p))
        let L := 6*(N/72)
        ∃ x : ℕ → ℕ, (∀ i : ℕ, i < 6 →
          x i ∈ P ∧ Nat.dist (x i) ((2*i+1)*L/2) ≤ k^2) ∧
          (x 1-x 0) + (x 3-x 2) + (x 5-x 4) = 3*L) := by

  intro H
  obtain ⟨x,hx,_⟩ := H 20 (by decide) 1049714 (by decide) (by decide) ⟨524857,rfl⟩
  obtain ⟨hp,hd⟩ := hx 3 (by decide)
  change Nat.dist (x 3) 305823 ≤ 400 at hd
  unfold Nat.dist at hd
  have ep := (Finset.mem_filter.mp hp).2
  have e : 305423+(x 3-305423) = x 3 := by omega
  have z := noPair ⟨x 3-305423,by omega⟩
  dsimp only at z
  rw [e] at z
  exact z (cop ep.1 (by omega)) (cop ep.2 (by omega))
