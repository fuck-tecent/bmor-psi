import Mathlib

theorem Conjectures.Goldbach.GranvilleMovingSmoothIndicator : (by
  classical
  exact ∀ α : ℝ, 0 < α →
    let Y : ℝ → ℕ := fun N => ⌊N ^ (2 * α)⌋₊ + 1
    let F : ℝ → ℕ → ℝ := fun N n =>
      if n ∈ Nat.smoothNumbers (Y N) then 1 else 0
    (∀ N : ℝ, 1 ≤ N →
      (∀ n : ℕ, ((n ∈ Nat.smoothNumbers (Y N)) ↔
        ((0 < n) ∧ (∀ p : ℕ, p.Prime → p ∣ n → (p : ℝ) ≤ N ^ (2 * α))))) ∧
      F N 0 = 0 ∧ F N 1 = 1 ∧
      (∀ n : ℕ, 0 ≤ F N n ∧ F N n ≤ 1) ∧
      (∀ m n : ℕ, F N (m * n) = F N m * F N n)) ∧
    (∀ S : Finset ℕ, (∀ n ∈ S, 0 < n) →
      Filter.Eventually (fun N : ℝ => ∀ n ∈ S, F N n = 1) Filter.atTop)) := by
  classical
  intro α ha Y F
  constructor
  · intro N hN
    have h : 0 ≤ N ^ (2*α) := Real.rpow_nonneg (by linarith) _
    refine ⟨?_,?_,?_,?_,?_⟩
    · intro n
      constructor
      · intro hn
        refine ⟨Nat.pos_of_ne_zero (Nat.ne_zero_of_mem_smoothNumbers hn),?_⟩
        intro p hp hd
        have lt := Nat.mem_smoothNumbers'.mp hn p hp hd
        exact (Nat.le_floor_iff h).mp (Nat.le_of_lt_succ lt)
      rintro ⟨_,hdiv⟩
      apply Nat.mem_smoothNumbers'.mpr
      intro p hp hd
      exact Nat.lt_succ_of_le ((Nat.le_floor_iff h).mpr (hdiv p hp hd))
    · exact ite_eq_right (fun h0 => Nat.ne_zero_of_mem_smoothNumbers h0 rfl)
    · exact ite_eq_left (by simp [Nat.mem_smoothNumbers])
    · intro n
      unfold F
      split <;> norm_num
    intro m n
    have e : m*n ∈ Nat.smoothNumbers (Y N) ↔
        m ∈ Nat.smoothNumbers (Y N) ∧ n ∈ Nat.smoothNumbers (Y N) :=
      ⟨fun hmn => ⟨Nat.mem_smoothNumbers_of_dvd hmn (dvd_mul_right _ _),
        Nat.mem_smoothNumbers_of_dvd hmn (dvd_mul_left _ _)⟩,
        fun hmn => Nat.mul_mem_smoothNumbers hmn.1 hmn.2⟩
    unfold F
    simp only [e]
    split_ifs <;> simp_all
  intro S hS
  apply (Filter.eventually_all_finset S).mpr
  intro n hn
  have lim := tendsto_rpow_atTop (show 0 < 2*α by positivity)
  filter_upwards [lim.eventually (Filter.eventually_ge_atTop (n:ℝ))] with N hN
  apply ite_eq_left
  exact Nat.mem_smoothNumbers_of_lt (hS n hn) (Nat.lt_succ_of_le (Nat.le_floor hN))
