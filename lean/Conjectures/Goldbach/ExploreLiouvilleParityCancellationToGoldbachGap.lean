import Mathlib

theorem Conjectures.Goldbach.ExploreLiouvilleParityCancellationToGoldbachGap : (letI := Classical.propDecidable;
∀ (N : ℕ) (z : ℝ),
  16 ≤ N → 2 ∣ N → 2 ≤ z → (N : ℝ) < z ^ 3 →
  let A_rough : Finset ℕ := (Finset.Ico 2 N).filter (fun p : ℕ =>
    Nat.Prime p ∧ 2 ≤ N - p ∧
    ∀ r : ℕ, Nat.Prime r → r ∣ (N - p) → z ≤ (r : ℝ));
  (2 : ℝ) * ((A_rough.filter (fun p : ℕ => Nat.Prime (N - p))).card : ℝ) =
    (A_rough.card : ℝ) -
      ∑ p ∈ A_rough, ((-1 : ℝ) ^ ((N - p).primeFactorsList.length))) := by
  intro N z _hN _hev hz hNz A_rough
  have hlen : ∀ p ∈ A_rough,
      (Nat.Prime (N - p) → (N - p).primeFactorsList.length = 1) ∧
      (¬ Nat.Prime (N - p) → (N - p).primeFactorsList.length = 2) := by
    intro p hp
    simp only [A_rough, Finset.mem_filter, Finset.mem_Ico] at hp
    obtain ⟨⟨_, _⟩, _, h2, hr⟩ := hp
    have hm0 : N - p ≠ 0 := by omega
    have hmN : ((N - p : ℕ) : ℝ) < z ^ 3 :=
      lt_of_le_of_lt (by exact_mod_cast Nat.sub_le N p) hNz
    have hz0 : (0 : ℝ) ≤ z := by linarith
    have hprod := Nat.prod_primeFactorsList hm0
    have hmem : ∀ x ∈ (N - p).primeFactorsList, z ≤ (x : ℝ) := fun x hx =>
      hr x (Nat.prime_of_mem_primeFactorsList hx) (Nat.dvd_of_mem_primeFactorsList hx)
    have hmemP : ∀ x ∈ (N - p).primeFactorsList, Nat.Prime x := fun x hx =>
      Nat.prime_of_mem_primeFactorsList hx
    constructor
    · intro hP
      rw [Nat.primeFactorsList_prime hP]
      rfl
    · intro hP
      generalize hm : N - p = m at hm0 hmN hprod hmem hmemP h2 hP ⊢
      generalize hl : m.primeFactorsList = l at hprod hmem hmemP ⊢
      rcases l with _ | ⟨a, _ | ⟨b, _ | ⟨c, rest⟩⟩⟩
      · simp at hprod
        omega
      · simp at hprod
        have ha := hmemP a (by simp)
        rw [hprod] at ha
        exact absurd ha hP
      · rfl
      · exfalso
        have ha := hmem a (by simp)
        have hb := hmem b (by simp)
        have hc := hmem c (by simp)
        simp only [List.prod_cons] at hprod
        have hP0 : 1 ≤ rest.prod := by
          rcases Nat.eq_zero_or_pos rest.prod with h | h
          · rw [h] at hprod
            simp at hprod
            omega
          · exact h
        have hle : a * b * c ≤ m := by
          rw [← hprod]
          calc a * b * c = a * (b * (c * 1)) := by ring
            _ ≤ a * (b * (c * rest.prod)) := by gcongr
        have hR : ((a * b * c : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast hle
        push_cast at hR
        have h1 : z * z ≤ (a : ℝ) * b := mul_le_mul ha hb hz0 (by positivity)
        have h3 : z ^ 3 ≤ (a : ℝ) * b * c := by
          calc z ^ 3 = z * z * z := by ring
            _ ≤ (a : ℝ) * b * c := mul_le_mul h1 hc hz0 (by positivity)
        linarith
  rw [Finset.card_filter, Finset.card_eq_sum_ones, Nat.cast_sum, Nat.cast_sum]
  simp only [Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro p hp
  obtain ⟨k1, k2⟩ := hlen p hp
  by_cases hP : Nat.Prime (N - p)
  · rw [if_pos hP, k1 hP]
    norm_num
  · rw [if_neg hP, k2 hP]
    norm_num
