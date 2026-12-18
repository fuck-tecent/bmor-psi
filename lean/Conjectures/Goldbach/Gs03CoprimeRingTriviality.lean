import Mathlib

theorem Conjectures.Goldbach.Gs03CoprimeRingTriviality : (by
  classical
  exact
    ∀ d : ℕ, 3 ≤ d →
      let I := Finset.range d
      let J := fun A B : Finset ℕ => ∃ i ∈ I, ∃ s ∈ ({1,d-1} : Finset ℕ),
        let j := (i+s) % d
        let z := (j+s) % d
        i ∈ A ∧ j ∈ A ∧ z ∉ A ∧ B = insert z ((A.erase i).erase j)
      ∀ w : ℕ → ZMod 2, (∀ i ∈ I, w i+w ((i+1) % d)=w ((i+2) % d)) →
        ¬ 3 ∣ d → ∀ i ∈ I, w i=0) := by
  intro d hd I J w hw h3 i hi
  let f := fun n : ℕ => w (n % d)
  have recu (n : ℕ) : f n + f (n+1) = f (n+2) := by
    simpa only [f, Nat.mod_add_mod] using
      hw (n % d) (Finset.mem_range.mpr (Nat.mod_lt n (by omega)))
  have twice : ∀ x : ZMod 2, x + x = 0 := by decide
  have three (n : ℕ) : f (n+3) = f n := by
    rw [← recu (n+1), ← recu n, add_left_comm, twice, add_zero]
  have reduce (n k : ℕ) : f (n+3*k) = f n := by
    induction k with
    | zero => simp
    | succ k ih => rw [Nat.mul_succ, ← Nat.add_assoc, three, ih]
  have cycle (n : ℕ) : f (n+d) = f n := by simp [f]
  have one (n : ℕ) : f (n+1) = f n := by
    by_cases h : d % 3 = 1
    · rw [← reduce (n+1) (d/3), show n+1+3*(d/3) = n+d by omega, cycle]
    · rw [← reduce (n+1) (2*(d/3)+1),
        show n+1+3*(2*(d/3)+1) = n+d+d by omega, cycle, cycle]
  have e := recu i
  rw [one (i+1), one i, twice] at e
  simpa only [f, Nat.mod_eq_of_lt (Finset.mem_range.mp hi)] using e.symm
