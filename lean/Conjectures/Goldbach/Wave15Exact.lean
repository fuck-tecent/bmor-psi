import Mathlib

theorem Conjectures.Goldbach.Wave15Exact : (by
  classical
  exact
    ∀ (m : ℕ) (w : ℂ), 3 ≤ m → IsPrimitiveRoot w m →
    let I := Finset.range m
    let P := fun j : ℕ => Nat.Prime (2*j+1)
    let F := fun k : ℕ => ∑ j ∈ I, if P j then w^(j*k) else 0
    let R := (I.filter (fun j => P j ∧ P (m-1-j))).card
    let A := fun G : ℕ → ℂ => (∑ k ∈ I, w^k * (G k)^2)/(m : ℂ)
    A F = (R : ℂ)) := by
  classical
  intro m w hm hw I P F R A
  let S := I.filter P
  have hf (k : ℕ) : F k = ∑ j ∈ S, w^(j*k) := by
    simp only [F, S, Finset.sum_filter]
  have orth (i j : ℕ) (hi : i < m) (hj : j < m) :
      (∑ k ∈ I, w^k * (w^(i*k) * w^(j*k))) =
        if j = m-1-i then (m : ℂ) else 0 := by
    have e (k : ℕ) : w^k * (w^(i*k) * w^(j*k)) = (w^(1+i+j))^k := by
      rw [← pow_add, ← pow_add, ← pow_mul]
      ring_nf
    simp_rw [e]
    split
    · rename_i h
      rw [show 1+i+j = m by omega, hw.pow_eq_one]
      simp [I]
    · rename_i h
      have ne : w^(1+i+j) ≠ 1 := by
        rw [Ne, hw.pow_eq_one_iff_dvd]
        rintro ⟨a, ha⟩
        have : a < 2 := by
          by_contra! hn
          have := Nat.mul_le_mul_left m hn
          omega
        interval_cases a <;> simp at ha <;> omega
      unfold I
      rw [geom_sum_eq ne, ← pow_mul, mul_comm, pow_mul, hw.pow_eq_one, one_pow, sub_self, zero_div]
  unfold A
  rw [div_eq_iff (by exact_mod_cast (show m ≠ 0 by omega) : (m : ℂ) ≠ 0)]
  simp_rw [hf, sq, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  have hr : R = (S.filter (fun i => P (m-1-i))).card := by
    simp only [S, Finset.filter_filter, R]
  rw [hr, ← nsmul_eq_mul, ← Finset.sum_const]
  conv_rhs => rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro i hi
  have hi' : i < m := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
  rw [Finset.sum_comm]
  trans ∑ j ∈ S, if j = m-1-i then (m : ℂ) else 0
  · apply Finset.sum_congr rfl
    intro j hj
    exact orth i j hi' (Finset.mem_range.mp (Finset.mem_filter.mp hj).1)
  simp [S, I, show m-1-i < m by omega]


