import Mathlib

theorem Conjectures.PrimeCertificates.FiveSpacing : (by
  classical
  exact
    ∀ (P V : ℕ) (q : Fin 5 → ℕ), 3 ≤ P → StrictMono q →
      (∀ i, 0 < q i ∧ P ∣ q i + 1) →
      P ^ 4 * V ≤ (∏ i : Fin 5, (q i + 1)) →
      V * (P - 1) * (2 * P - 1) * (3 * P - 1) * (4 * P - 1) * (5 * P - 1) ≤
        120 * P * (∏ i : Fin 5, q i)) := by
  classical
  intro P V q hP hmono hdiv hV
  have hPpos : 0 < P := by omega
  let m : Fin 5 → ℕ := fun i => (q i + 1) / P
  have hq1 : ∀ i, q i + 1 = P * m i := by
    intro i
    have hd : P ∣ q i + 1 := (hdiv i).2
    exact (Nat.mul_div_cancel' hd).symm
  have hmpos : ∀ i, 0 < m i := by
    intro i
    by_contra h
    have hm0 : m i = 0 := Nat.eq_zero_of_not_pos h
    have hzero : q i + 1 = 0 := by rw [hq1 i, hm0, mul_zero]
    have := (hdiv i).1
    omega
  have hmmono : StrictMono m := by
    intro i j hij
    have hqij : q i < q j := hmono hij
    have h1 : P * m i < P * m j := by
      rw [← hq1 i, ← hq1 j]
      omega
    exact (Nat.mul_lt_mul_left hPpos).mp h1
  have h01 : m 0 < m 1 := hmmono (by decide)
  have h12 : m 1 < m 2 := hmmono (by decide)
  have h23 : m 2 < m 3 := hmmono (by decide)
  have h34 : m 3 < m 4 := hmmono (by decide)
  have hm0 : 1 ≤ m 0 := hmpos 0
  have hmin : ∀ i : Fin 5, (i : ℕ) + 1 ≤ m i := by
    intro i
    fin_cases i <;> simp <;> omega
  have hprodq : (∏ i : Fin 5, (q i + 1)) = P ^ 5 * (∏ i : Fin 5, m i) := by
    calc
      (∏ i : Fin 5, (q i + 1)) = ∏ i : Fin 5, (P * m i) := by
        apply Finset.prod_congr rfl
        intro i hi
        exact hq1 i
      _ = (∏ _i : Fin 5, P) * (∏ i : Fin 5, m i) := by
        rw [Finset.prod_mul_distrib]
      _ = P ^ 5 * (∏ i : Fin 5, m i) := by
        simp
  have hVle : V ≤ P * (∏ i : Fin 5, m i) := by
    have h4 : P ^ 4 * V ≤ P ^ 4 * (P * (∏ i : Fin 5, m i)) := by
      calc
        P ^ 4 * V ≤ ∏ i : Fin 5, (q i + 1) := hV
        _ = P ^ 5 * (∏ i : Fin 5, m i) := hprodq
        _ = P ^ 4 * (P * (∏ i : Fin 5, m i)) := by ring
    exact Nat.le_of_mul_le_mul_left h4 (by positivity)
  have hterm : ∀ i : Fin 5,
      m i * (P * ((i : ℕ) + 1) - 1) ≤ ((i : ℕ) + 1) * (P * m i - 1) := by
    intro i
    have hle : (i : ℕ) + 1 ≤ m i := hmin i
    have hP1 : 1 ≤ P * ((i : ℕ) + 1) := by nlinarith
    have hPm : 1 ≤ P * m i := by nlinarith
    rw [Nat.mul_sub_left_distrib, Nat.mul_sub_left_distrib]
    have hcomm : m i * (P * ((i : ℕ) + 1)) = ((i : ℕ) + 1) * (P * m i) := by ring
    rw [hcomm]
    simp only [Nat.mul_one]
    exact Nat.sub_le_sub_left hle _
  have hprodterm : (∏ i : Fin 5, (m i * (P * ((i : ℕ) + 1) - 1))) ≤
      (∏ i : Fin 5, (((i : ℕ) + 1) * (P * m i - 1))) := by
    exact Finset.prod_le_prod' (fun i _ => hterm i)
  have hleft : (∏ i : Fin 5, (m i * (P * ((i : ℕ) + 1) - 1))) =
      (∏ i : Fin 5, m i) * ((P - 1) * (2 * P - 1) * (3 * P - 1) * (4 * P - 1) * (5 * P - 1)) := by
    rw [Finset.prod_mul_distrib]
    congr 1
    simp [Fin.prod_univ_five]
    ring
  have hright : (∏ i : Fin 5, (((i : ℕ) + 1) * (P * m i - 1))) =
      120 * (∏ i : Fin 5, q i) := by
    rw [Finset.prod_mul_distrib]
    have h1 : (∏ i : Fin 5, ((i : ℕ) + 1)) = 120 := by
      simp [Fin.prod_univ_five]
    have h2 : (∏ i : Fin 5, (P * m i - 1)) = (∏ i : Fin 5, q i) := by
      apply Finset.prod_congr rfl
      intro i hi
      rw [← hq1 i]
      omega
    rw [h1, h2]
  have hmain : (∏ i : Fin 5, m i) * ((P - 1) * (2 * P - 1) * (3 * P - 1) * (4 * P - 1) * (5 * P - 1)) ≤
      120 * (∏ i : Fin 5, q i) := by
    rw [← hleft, ← hright]
    exact hprodterm
  calc
    V * (P - 1) * (2 * P - 1) * (3 * P - 1) * (4 * P - 1) * (5 * P - 1)
        = V * ((P - 1) * (2 * P - 1) * (3 * P - 1) * (4 * P - 1) * (5 * P - 1)) := by ring
    _ ≤ (P * (∏ i : Fin 5, m i)) *
          ((P - 1) * (2 * P - 1) * (3 * P - 1) * (4 * P - 1) * (5 * P - 1)) := by
      exact Nat.mul_le_mul_right _ hVle
    _ = P * ((∏ i : Fin 5, m i) *
          ((P - 1) * (2 * P - 1) * (3 * P - 1) * (4 * P - 1) * (5 * P - 1))) := by ring
    _ ≤ P * (120 * (∏ i : Fin 5, q i)) := by
      exact Nat.mul_le_mul_left P hmain
    _ = 120 * P * (∏ i : Fin 5, q i) := by ring
