import Mathlib

theorem Conjectures.TwinPrimes.Edge168Pair : (by
  classical
  exact
    ∀ (S : Finset ℕ) (w : ℕ → ℂ) (A B : ℕ → Prop) [DecidablePred A] [DecidablePred B], (∑ i ∈ S.filter (fun i => A i ∧ B i), w i) = (∑ i ∈ S, w i) - (∑ i ∈ S.filter (fun i => ¬ A i), w i) - (∑ i ∈ S.filter (fun i => A i ∧ ¬ B i), w i)) := by
  intro S w A B _ _
  simp only [Finset.sum_filter]
  rw [eq_sub_iff_add_eq, eq_sub_iff_add_eq, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  by_cases ha : A i <;> by_cases hb : B i <;> simp [ha, hb]
