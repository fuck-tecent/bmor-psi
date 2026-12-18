import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

theorem Conjectures.TriangleLogSaving.K081 : (∀ (m : ℕ) (p : Finset (Fin m) → ℝ) (A : Fin m → Fin m → ℝ),
  (∀ S, 0 ≤ p S) → (∑ S : Finset (Fin m), p S) = 1 →
  let E : (Finset (Fin m) → ℝ) → ℝ := fun F => ∑ S : Finset (Fin m), p S * F S
  let ind2 : Fin m → Fin m → Finset (Fin m) → ℝ := fun i j S =>
    if i ∈ S ∧ j ∈ S then 1 else 0
  let Q : Finset (Fin m) → ℝ := fun S =>
    ∑ i : Fin m, ∑ j : Fin m, A i j * ind2 i j S
  let cov4 : Fin m → Fin m → Fin m → Fin m → ℝ := fun i j k l =>
    E (fun S => ind2 i j S * ind2 k l S) - E (ind2 i j) * E (ind2 k l)
  E (fun S => (Q S - E Q) ^ 2)
    = ∑ c ∈ ({1, 2, 3, 4} : Finset ℕ),
        ∑ t ∈ Finset.univ.filter (fun t : Fin m × Fin m × Fin m × Fin m =>
          ({t.1, t.2.1, t.2.2.1, t.2.2.2} : Finset (Fin m)).card = c),
          A t.1 t.2.1 * A t.2.2.1 t.2.2.2 * cov4 t.1 t.2.1 t.2.2.1 t.2.2.2 ∧
  (∀ i j k l : Fin m,
    E (fun S => ind2 i j S * ind2 k l S) = E (ind2 i j) * E (ind2 k l) →
    cov4 i j k l = 0)) := by
  intro m p A _hp_nn hp_sum E ind2 Q cov4
  constructor
  · -- Step 1: E[(Q - E Q)^2] = E[Q^2] - (E Q)^2
    have hvar : E (fun S => (Q S - E Q) ^ 2) = E (fun S => Q S ^ 2) - (E Q) ^ 2 := by
      have hexp : ∀ S : Finset (Fin m),
          p S * (Q S - E Q) ^ 2 = p S * Q S ^ 2 - 2 * E Q * (p S * Q S) + (E Q) ^ 2 * p S := by
        intro S; ring
      change (∑ S : Finset (Fin m), p S * (Q S - E Q) ^ 2) =
        (∑ S : Finset (Fin m), p S * Q S ^ 2) - (E Q) ^ 2
      simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
      rw [hp_sum]
      change (∑ S : Finset (Fin m), p S * Q S ^ 2) - 2 * E Q * E Q + (E Q) ^ 2 * 1 =
        (∑ S : Finset (Fin m), p S * Q S ^ 2) - (E Q) ^ 2
      ring
    -- Step 2: E Q = ∑ i, ∑ j, A i j * E (ind2 i j)
    have hEQ : E Q = ∑ i : Fin m, ∑ j : Fin m, A i j * E (ind2 i j) := by
      change (∑ S : Finset (Fin m), p S * ∑ i : Fin m, ∑ j : Fin m, A i j * ind2 i j S) = _
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      change (∑ S : Finset (Fin m), p S * (A i j * ind2 i j S)) =
        A i j * ∑ S : Finset (Fin m), p S * ind2 i j S
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun S _ => by ring
    -- Step 3: E[Q^2] = ∑ i, ∑ j, ∑ k, ∑ l, A i j * A k l * E (ind2 i j * ind2 k l)
    have hEQ2 : E (fun S => Q S ^ 2) =
        ∑ i : Fin m, ∑ j : Fin m, ∑ k : Fin m, ∑ l : Fin m,
          A i j * A k l * E (fun S => ind2 i j S * ind2 k l S) := by
      have hQsq : ∀ S : Finset (Fin m),
          p S * Q S ^ 2 =
          ∑ i : Fin m, ∑ j : Fin m, ∑ k : Fin m, ∑ l : Fin m,
            A i j * A k l * (p S * (ind2 i j S * ind2 k l S)) := by
        intro S
        change p S * (∑ i : Fin m, ∑ j : Fin m, A i j * ind2 i j S) ^ 2 = _
        rw [sq, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun l _ => by ring
      change (∑ S : Finset (Fin m), p S * Q S ^ 2) = _
      simp_rw [hQsq]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun l _ => ?_
      change (∑ S : Finset (Fin m), A i j * A k l * (p S * (ind2 i j S * ind2 k l S))) =
        A i j * A k l * ∑ S : Finset (Fin m), p S * (ind2 i j S * ind2 k l S)
      rw [Finset.mul_sum]
    -- Step 4: (E Q)^2 = ∑ i, ∑ j, ∑ k, ∑ l, A i j * A k l * (E (ind2 i j) * E (ind2 k l))
    have hEQ_sq : (E Q) ^ 2 =
        ∑ i : Fin m, ∑ j : Fin m, ∑ k : Fin m, ∑ l : Fin m,
          A i j * A k l * (E (ind2 i j) * E (ind2 k l)) := by
      rw [hEQ, sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ => by ring
    -- Step 5: Combine into sum over 4-tuples
    have h4 : E (fun S => (Q S - E Q) ^ 2) =
        ∑ t : Fin m × Fin m × Fin m × Fin m,
          A t.1 t.2.1 * A t.2.2.1 t.2.2.2 * cov4 t.1 t.2.1 t.2.2.1 t.2.2.2 := by
      rw [hvar, hEQ2, hEQ_sq]
      simp_rw [← Finset.sum_sub_distrib, ← mul_sub]
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Fintype.sum_prod_type]
    rw [h4]
    -- Step 6: Fiberwise partition by card ∈ {1, 2, 3, 4}
    symm
    refine Finset.sum_fiberwise_of_maps_to
      (g := fun t : Fin m × Fin m × Fin m × Fin m =>
        ({t.1, t.2.1, t.2.2.1, t.2.2.2} : Finset (Fin m)).card) ?_ _
    intro t _
    have hpos : 1 ≤ ({t.1, t.2.1, t.2.2.1, t.2.2.2} : Finset (Fin m)).card :=
      Finset.card_pos.mpr ⟨t.1, by simp⟩
    have hle4 : ({t.1, t.2.1, t.2.2.1, t.2.2.2} : Finset (Fin m)).card ≤ 4 := by
      have h1 := Finset.card_insert_le t.1 ({t.2.1, t.2.2.1, t.2.2.2} : Finset (Fin m))
      have h2 := Finset.card_insert_le t.2.1 ({t.2.2.1, t.2.2.2} : Finset (Fin m))
      have h3 := Finset.card_insert_le t.2.2.1 ({t.2.2.2} : Finset (Fin m))
      have h4' : ({t.2.2.2} : Finset (Fin m)).card = 1 := Finset.card_singleton _
      omega
    simp only [Finset.mem_insert, Finset.mem_singleton]
    omega
  · intro i j k l h
    change E (fun S => ind2 i j S * ind2 k l S) - E (ind2 i j) * E (ind2 k l) = 0
    linarith
