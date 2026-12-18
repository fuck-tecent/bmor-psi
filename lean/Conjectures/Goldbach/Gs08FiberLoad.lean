import Mathlib

theorem Conjectures.Goldbach.Gs08FiberLoad : (by
  classical
  exact
    let H := fun (p : ℕ) (a d t : ℝ) => ∃ z : ℤ, |(p:ℝ)*t-a-z| ≤ d; let I := fun (p : ℕ) (a d t : ℝ) => if H p a d t then (1:ℝ) else 0; ∀ d : ℝ, 0 < d → d < 1/2 → ∀ p q : ℕ, 0 < p → Nat.Coprime p q → ∀ b t : ℝ, (∑ j ∈ Finset.range p, I q b d ((t+j)/p)) ≤ 2*d*p+1) := by
  classical
  intro H I d hd _ p q hp hc b t
  let S := (Finset.range p).filter fun (j : ℕ) => H q b d ((t+j)/p)
  have hw : ∀ j : ℕ, j ∈ S → ∃ z : ℤ, |(q:ℝ)*((t+j)/p)-b-z| ≤ d :=
    fun _ hj => (Finset.mem_filter.mp hj).2
  choose! z hz using hw
  let f := fun j : ℕ => (q:ℤ)*j - (p:ℤ)*z j
  let c := (p:ℝ)*b - q*t
  have pp : (0:ℝ) < p := by exact_mod_cast hp
  have hcard : S.card ≤ (Finset.Icc ⌈c-d*p⌉ ⌊c+d*p⌋).card := by
    apply Finset.card_le_card_of_injOn f
    · intro j hj
      have h := abs_le.mp (hz j hj)
      have e : ((q:ℝ)*((t+j)/p)-b-z j)*p = (f j:ℝ)-c := by
        dsimp [f,c]
        push_cast
        field_simp
        <;> ring
      rw [Finset.mem_coe, Finset.mem_Icc, Int.ceil_le, Int.le_floor]
      constructor
      · linarith only [e, mul_le_mul_of_nonneg_right h.1 pp.le]
      · linarith only [e, mul_le_mul_of_nonneg_right h.2 pp.le]
    · intro i hi j hj he
      have hm : q*i ≡ q*j [MOD p] := by
        rw [Nat.modEq_iff_dvd]
        refine ⟨z j - z i, ?_⟩
        push_cast
        dsimp [f] at he
        linear_combination -he
      exact (Nat.ModEq.cancel_left_of_coprime hc hm).eq_of_lt_of_lt
        (Finset.mem_range.mp (Finset.mem_filter.mp hi).1)
        (Finset.mem_range.mp (Finset.mem_filter.mp hj).1)
  change (∑ j ∈ Finset.range p, if H q b d ((t+j)/p) then (1:ℝ) else 0) ≤ _
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  change (S.card : ℝ) ≤ _
  rw [Int.card_Icc] at hcard
  by_cases hS : S.card = 0
  · rw [hS, Nat.cast_zero]
    positivity
  have hZ : (S.card : ℤ) ≤ ⌊c+d*p⌋ + 1 - ⌈c-d*p⌉ := by omega
  have hR := (Int.cast_le (R := ℝ)).mpr hZ
  push_cast at hR
  linarith only [hR, Int.floor_le (c+d*p), Int.le_ceil (c-d*p)]
