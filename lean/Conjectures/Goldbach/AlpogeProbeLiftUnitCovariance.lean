import Mathlib

theorem Conjectures.Goldbach.AlpogeProbeLiftUnitCovariance : (by
  classical
  exact
    ∀ N p : ℕ, p.Prime → let w : ℤ → ℤ := fun x => (if (p:ℤ) ∣ x then 0 else (p:ℤ)) - (p-1:ℤ)
    (∑ x ∈ Finset.range p, w x * w ((N:ℤ)-x)) = (p:ℤ) * (if p ∣ N then (p:ℤ)-1 else -1)) := by
  intro N p hp w
  have h0 : 0 ∈ Finset.range p := Finset.mem_range.mpr hp.pos
  have hr : N % p ∈ Finset.range p := Finset.mem_range.mpr (Nat.mod_lt _ hp.pos)
  calc
    _ = ∑ x ∈ Finset.range p, ((1 : ℤ) - (if x = N % p then (p : ℤ) else 0) -
        (if x = 0 then (p : ℤ) * w ((N : ℤ) - x) else 0)) := by
      refine Finset.sum_congr rfl ?_
      intro x hx
      have hlt := Finset.mem_range.mp hx
      have h₁ : (p : ℤ) ∣ (x : ℤ) ↔ x = 0 := by
        rw [Int.natCast_dvd_natCast]
        exact ⟨fun h => Nat.eq_zero_of_dvd_of_lt h hlt, fun h => h ▸ dvd_zero _⟩
      have h₂ : (p : ℤ) ∣ (N : ℤ) - x ↔ x = N % p := by
        rw [← Int.modEq_iff_dvd, Int.natCast_modEq_iff]
        exact (congrArg (· = N % p) (Nat.mod_eq_of_lt hlt)).to_iff
      simp only [w, h₁, h₂]
      split_ifs <;> ring
    _ = _ := by
      rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_ite_eq',
        Finset.sum_ite_eq', if_pos hr, if_pos h0]
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one, Nat.cast_zero,
        sub_zero, w, Int.natCast_dvd_natCast]
      split_ifs <;> ring
