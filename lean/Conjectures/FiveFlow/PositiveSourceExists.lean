import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Ring.Int

namespace Conjectures.FiveFlow.PositiveSourceExistsAux


theorem main :
    ∀ (V E : Type) [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E] (t h : E → V),
      let ZI : (E → V) → (E → V) → (E → ℤ) → V → ℤ := fun t h f x => ∑ e, ((if t e = x then f e else 0) - (if h e = x then f e else 0))
      let Cost : (E → ℤ) → ℕ := fun r => ∑ v, (ZI t h r v).natAbs
      (∀ r, Cost r ≠ 0 → (∃ x, 0 < ZI t h r x) ∧ (∃ y, ZI t h r y < 0)) := by
  intro V E _ _ _ _ t h ZI Cost r hCost
  have hsum0 : (∑ v : V, ZI t h r v) = 0 := by
    dsimp only [ZI]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero (fun e _ => ?_)
    rw [Finset.sum_sub_distrib]
    have ht : (∑ x : V, if t e = x then r e else 0) = r e := by
      rw [Finset.sum_eq_single (t e)]
      · simp
      · intro x _ hne; simp [Ne.symm hne]
      · intro hn; exact (hn (Finset.mem_univ _)).elim
    have hh : (∑ x : V, if h e = x then r e else 0) = r e := by
      rw [Finset.sum_eq_single (h e)]
      · simp
      · intro x _ hne; simp [Ne.symm hne]
      · intro hn; exact (hn (Finset.mem_univ _)).elim
    rw [ht, hh, sub_self]
  have hne0 : ∃ v : V, ZI t h r v ≠ 0 := by
    by_contra hall
    simp only [not_exists, not_not] at hall
    apply hCost
    dsimp only [Cost]
    refine Finset.sum_eq_zero (fun v _ => by rw [hall v]; rfl)
  rcases hne0 with ⟨v₀, hv₀⟩
  constructor
  · by_contra hno
    simp only [not_exists, not_lt] at hno
    have hvlt : ZI t h r v₀ < 0 := lt_of_le_of_ne (hno v₀) hv₀
    have hlt0 : (∑ v : V, ZI t h r v) < 0 := by
      have h1 : (∑ v : V, ZI t h r v) < (∑ _v : V, (0 : ℤ)) :=
        Finset.sum_lt_sum (fun v _ => hno v) ⟨v₀, Finset.mem_univ v₀, hvlt⟩
      simpa using h1
    omega
  · by_contra hno
    simp only [not_exists, not_lt] at hno
    have hvgt : 0 < ZI t h r v₀ := lt_of_le_of_ne (hno v₀) hv₀.symm
    have hgt0 : 0 < (∑ v : V, ZI t h r v) := by
      have h1 : (∑ _v : V, (0 : ℤ)) < (∑ v : V, ZI t h r v) :=
        Finset.sum_lt_sum (fun v _ => hno v) ⟨v₀, Finset.mem_univ v₀, hvgt⟩
      simpa using h1
    omega


end Conjectures.FiveFlow.PositiveSourceExistsAux

theorem Conjectures.FiveFlow.PositiveSourceExists : (by
  classical
  exact ∀ (V E : Type) [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E] (t h : E → V),
    let ZI : (E → V) → (E → V) → (E → ℤ) → V → ℤ := fun t h f x => ∑ e, ((if t e = x then f e else 0) - (if h e = x then f e else 0))
    let Cost : (E → ℤ) → ℕ := fun r => ∑ v, (ZI t h r v).natAbs
    (∀ r, Cost r ≠ 0 → (∃ x, 0 < ZI t h r x) ∧ (∃ y, ZI t h r y < 0))) := by
  classical
  exact Conjectures.FiveFlow.PositiveSourceExistsAux.main
