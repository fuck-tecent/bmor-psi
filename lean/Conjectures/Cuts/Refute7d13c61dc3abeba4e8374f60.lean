import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Find

theorem Conjectures.Cuts.Refute7d13c61dc3abeba4e8374f60 : ¬ (by
  classical
  exact
    ∀ k : ℕ, 20 ≤ k →
      let N : ℕ := 2 ^ k
      ∀ n : ℕ, N ≤ n → n < 2*N → Even n →
        let hit := fun i : ℕ => Nat.Prime (2*i+1) ∧ Nat.Prime (n-(2*i+1))
        let m := k^3
        ∃ v : ℕ → ℕ, ∀ i < m, 0 < v i ∧
          (¬ hit i → (k^2+1)*(v ((2*i) % m)+v ((3*i+1) % m)) < 2*k^2*v i)) := by
  classical
  intro h
  obtain ⟨v, hv⟩ := h 21 (by omega) 2097158
    (by change 2097152 ≤ 2097158; omega)
    (by change 2097158 < 4194304; omega)
    ⟨1048579, rfl⟩
  change ∀ i < 9261, 0 < v i ∧
    (¬ (Nat.Prime (2*i+1) ∧ Nat.Prime (2097158-(2*i+1))) →
      442*(v ((2*i) % 9261)+v ((3*i+1) % 9261)) < 882*v i) at hv
  have ex : ∃ a, ∃ i < 9261, i % 3 ≠ 0 ∧ v i = a :=
    ⟨v 1, 1, by omega, by omega, rfl⟩
  obtain ⟨i, hi, hr, he⟩ := Nat.find_spec ex
  have least (j : ℕ) (hj : j < 9261) (hj' : j % 3 ≠ 0) : v i ≤ v j := by
    rw [he]
    exact Nat.find_min' ex ⟨j, hj, hj', rfl⟩
  have ha := least ((2*i) % 9261) (by omega) (by omega)
  have hb := least ((3*i+1) % 9261) (by omega) (by omega)
  have hc := (hv i hi).2 (by
    rintro ⟨hp, hq⟩
    by_cases ht : i % 3 = 1
    · have hd := hp.eq_one_or_self_of_dvd 3 (by omega)
      have hf := hq.eq_one_or_self_of_dvd 5 (by omega)
      omega
    · have hd := hq.eq_one_or_self_of_dvd 3 (by omega)
      omega)
  omega
