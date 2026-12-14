import Mathlib.Data.Finset.Image
import Mathlib.Order.Interval.Finset.Nat

theorem Conjectures.Goldbach.AcantDensityS08 : (by
  classical
  exact ∀ (n m r : ℕ), 1 ≤ r → r < m → ((Finset.Icc 1 n).filter (fun k => k % m = r)).card = (n + m - r) / m) := by
  classical
  intro n m r hr1 hrm
  have hm0 : 0 < m := by omega
  by_cases hnr : r ≤ n
  · set a := n - r with ha
    have hna : n = r + a := by omega
    have hq : (n + m - r) / m = a / m + 1 := by
      have h1 : n + m - r = a + m := by omega
      rw [h1]
      have hdm0 : m * (a / m) + a % m = a := Nat.div_add_mod a m
      have h2 : a + m = m * (a / m + 1) + a % m := by
        rw [Nat.mul_add, Nat.mul_one]
        omega
      rw [h2, Nat.mul_add_div hm0, Nat.div_eq_of_lt (Nat.mod_lt a hm0)]
    set q := a / m + 1 with hqdef
    have hinj : Function.Injective (fun j : ℕ => r + m * j) := by
      intro j j' h
      have h1 : r + m * j = r + m * j' := h
      exact Nat.mul_left_cancel hm0 (Nat.add_left_cancel h1)
    have hset : (Finset.Icc 1 n).filter (fun k => k % m = r)
        = (Finset.range q).image (fun j => r + m * j) := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
      constructor
      · rintro ⟨⟨hk1, hkn⟩, hmod⟩
        let j := k / m
        have hdm : m * j + r = k := by
          have h := Nat.div_add_mod k m
          rw [hmod] at h
          exact h
        have hmj : m * j ≤ a := by omega
        have hmj' : j * m ≤ a := by rwa [Nat.mul_comm]
        have hjq : j < q := by
          have hjle : j ≤ a / m := (Nat.le_div_iff_mul_le hm0).mpr hmj'
          omega
        exact ⟨j, hjq, by omega⟩
      · rintro ⟨j, hjq, rfl⟩
        have hjle : j ≤ a / m := by omega
        have hmj' : j * m ≤ a := (Nat.le_div_iff_mul_le hm0).mp hjle
        have hmj : m * j ≤ a := by rwa [Nat.mul_comm]
        have hkn : r + m * j ≤ n := by omega
        have hmod : (r + m * j) % m = r := by
          rw [Nat.mul_comm m j]
          rw [Nat.add_mul_mod_self_right r j m, Nat.mod_eq_of_lt hrm]
        exact ⟨⟨by omega, hkn⟩, hmod⟩
    rw [hset, Finset.card_image_of_injective _ hinj, Finset.card_range, hq]
  · have hnr' : n < r := by omega
    have hq0 : (n + m - r) / m = 0 := by
      apply Nat.div_eq_of_lt
      omega
    have hempty : (Finset.Icc 1 n).filter (fun k => k % m = r) = ∅ := by
      apply Finset.filter_eq_empty_iff.mpr
      intro k hk
      simp only [Finset.mem_Icc] at hk
      have hle : k % m ≤ k := Nat.mod_le k m
      omega
    rw [hempty, Finset.card_empty, hq0]
