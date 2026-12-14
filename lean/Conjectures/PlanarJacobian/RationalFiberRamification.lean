import Mathlib

theorem Conjectures.PlanarJacobian.RationalFiberRamification : (by
  classical
  exact
    ∀ (d p q : ℕ) (pole : Fin p → ℤ) (finite : Fin q → ℤ),
      1 ≤ d → 1 ≤ p → (∀ i, 1 ≤ pole i) → (∀ i, 1 ≤ finite i) →
      Finset.univ.sum pole = (d : ℤ) →
      Finset.univ.sum (fun i => pole i - 1) + Finset.univ.sum (fun i => finite i - 1) = 2 * (d : ℤ) - 2 →
      (d : ℤ) = 2 - ((p + q : ℕ) : ℤ) + Finset.univ.sum finite ∧
        (q = 0 → d = 1 ∧ p = 1)) := by
  intro d p q pole finite hd hp hpole hfinite hsum hRH
  have h1 : Finset.univ.sum (fun i : Fin p => pole i - 1) = (d : ℤ) - (p : ℤ) := by
    rw [Finset.sum_sub_distrib, hsum]
    simp
  have h2 : Finset.univ.sum (fun i : Fin q => finite i - 1) = Finset.univ.sum finite - (q : ℤ) := by
    rw [Finset.sum_sub_distrib]
    simp
  have hEqF : Finset.univ.sum finite = (d : ℤ) + (p : ℤ) + (q : ℤ) - 2 := by
    linarith
  have hpq : ((p + q : ℕ) : ℤ) = (p : ℤ) + (q : ℤ) := by
    push_cast
    ring
  have hge : (p : ℤ) ≤ (d : ℤ) := by
    rw [← hsum]
    calc (p : ℤ) = Finset.univ.sum (fun _ : Fin p => (1 : ℤ)) := by simp
      _ ≤ Finset.univ.sum pole := Finset.sum_le_sum (fun i _ => hpole i)
  constructor
  · rw [hpq]
    linarith
  · intro hq
    have hq0 : (q : ℤ) = 0 := by simp [hq]
    have hSf : Finset.univ.sum finite = 0 := by simp [hq]
    have hdp : (d : ℤ) = 2 - (p : ℤ) := by linarith
    have hple : p ≤ 1 := by
      have hz : (p : ℤ) ≤ 1 := by linarith
      exact_mod_cast hz
    have hp1 : p = 1 := by omega
    have hd1 : d = 1 := by
      have hz : (d : ℤ) = 1 := by
        rw [hdp, hp1]
        norm_num
      exact_mod_cast hz
    exact ⟨hd1, hp1⟩
