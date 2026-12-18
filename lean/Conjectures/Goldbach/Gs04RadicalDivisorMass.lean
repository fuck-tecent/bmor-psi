import Mathlib.Data.Nat.Squarefree
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Order.Interval.Finset.Nat

theorem Conjectures.Goldbach.Gs04RadicalDivisorMass : (by
  classical
  exact
    let D := fun m : ℕ => (Finset.Icc 1 m).filter (fun d => d ∣ m ∧ Squarefree d)
    let P := fun m : ℕ => (Finset.Icc 1 m).filter (fun r => Nat.Prime r ∧ r ∣ m)
    ∀ m : ℕ, 0 < m → (∑ d ∈ D m,d)=∏ r ∈ P m,(r+1)) := by
  classical
  intro D P m hm
  have hP : P m = m.primeFactors := by
    ext p
    constructor
    · intro hp
      obtain ⟨_, hpr, hd⟩ := Finset.mem_filter.mp hp
      exact Nat.mem_primeFactors.mpr ⟨hpr, hd, hm.ne'⟩
    · intro hp
      obtain ⟨hpr, hd, _⟩ := Nat.mem_primeFactors.mp hp
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_Icc.mpr ⟨hpr.pos, Nat.le_of_dvd hm hd⟩, hpr, hd⟩
  rw [hP, Finset.prod_add_one (f := fun p : ℕ => p)]
  symm
  refine Finset.sum_bij' (fun s _ => ∏ p ∈ s, p) (fun d _ => d.primeFactors)
    ?_ ?_ ?_ ?_ (fun _ _ => rfl)
  · intro s hs
    have hd := Finset.prod_dvd_prod_of_subset s m.primeFactors (fun p => p)
      (Finset.mem_powerset.mp hs)
    have hdm := hd.trans m.prod_primeFactors_dvd
    have hsq := m.squarefree_prod_primeFactors.squarefree_of_dvd hd
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨Nat.pos_of_ne_zero hsq.ne_zero, Nat.le_of_dvd hm hdm⟩, hdm, hsq⟩
  · intro d hd
    exact Finset.mem_powerset.mpr
      (Nat.primeFactors_mono (Finset.mem_filter.mp hd).2.1 hm.ne')
  · intro s hs
    exact Nat.primeFactors_prod fun _ hp =>
      Nat.prime_of_mem_primeFactors (Finset.mem_powerset.mp hs hp)
  · intro d hd
    exact Nat.prod_primeFactors_of_squarefree (Finset.mem_filter.mp hd).2.2
