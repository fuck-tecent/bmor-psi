import Mathlib

theorem Conjectures.Goldbach.ExploreLiouvilleStrictCancellationGoldbachCriterion : (letI := Classical.propDecidable;
∀ (N : ℕ) (z : ℝ),
  16 ≤ N → 2 ∣ N → 2 ≤ z → (N : ℝ) < z ^ 3 →
  let A_rough : Finset ℕ := (Finset.Ico 2 N).filter (fun p : ℕ =>
    Nat.Prime p ∧ 2 ≤ N - p ∧
    ∀ r : ℕ, Nat.Prime r → r ∣ (N - p) → z ≤ (r : ℝ));
  (∑ p ∈ A_rough, ((-1 : ℝ) ^ ((N - p).primeFactorsList.length))) < (A_rough.card : ℝ) →
  ∃ p₁ p₂ : ℕ, Nat.Prime p₁ ∧ Nat.Prime p₂ ∧ p₁ + p₂ = N) := by
  intro N z hN hN2 hz hNz A_rough hlt
  by_contra hno
  apply absurd hlt
  rw [not_lt, Finset.card_eq_sum_ones, Nat.cast_sum]
  apply Finset.sum_le_sum
  intro p hp
  simp only [A_rough, Finset.mem_filter, Finset.mem_Ico] at hp
  obtain ⟨⟨hp2, hpN⟩, hpp, hm2, hr⟩ := hp
  have hm0 : N - p ≠ 0 := Nat.ne_of_gt (lt_of_lt_of_le two_pos hm2)
  have hmN : N - p ≤ N := Nat.sub_le N p
  have hmN' : ((N - p : ℕ) : ℝ) ≤ N := by exact_mod_cast hmN
  have hprime : ∀ q ∈ (N - p).primeFactorsList, q.Prime := fun q hq => Nat.prime_of_mem_primeFactorsList hq
  have hdvd : ∀ q ∈ (N - p).primeFactorsList, q ∣ (N - p) := fun q hq => Nat.dvd_of_mem_primeFactorsList hq
  have hge : ∀ q ∈ (N - p).primeFactorsList, z ≤ (q : ℝ) := fun q hq => hr q (hprime q hq) (hdvd q hq)
  have hprod : (N - p).primeFactorsList.prod = N - p := Nat.prod_primeFactorsList hm0
  have hz0 : (0 : ℝ) ≤ z := by linarith
  rcases h : (N - p).primeFactorsList with _ | ⟨a, _ | ⟨b, _ | ⟨c, rest⟩⟩⟩
  · simp
  · exfalso
    rw [h] at hprod hprime
    simp only [List.prod_cons, List.prod_nil, mul_one] at hprod
    apply hno
    refine ⟨p, N - p, hpp, ?_, Nat.add_sub_cancel' hpN.le⟩
    rw [← hprod]
    exact hprime a (by simp)
  · simp
  · exfalso
    rw [h] at hprod hge
    have ha := hge a (by simp)
    have hb := hge b (by simp)
    have hc := hge c (by simp)
    have hdvd' : a * b * c ∣ N - p := by
      rw [← hprod]; simp only [List.prod_cons]
      exact ⟨rest.prod, by ring⟩
    have hle : a * b * c ≤ N - p := Nat.le_of_dvd (Nat.pos_of_ne_zero hm0) hdvd'
    have hle' : ((a * b * c : ℕ) : ℝ) ≤ ((N - p : ℕ) : ℝ) := by exact_mod_cast hle
    push_cast at hle'
    have h3 : z ^ 3 ≤ (a : ℝ) * b * c := by
      calc z ^ 3 = z * z * z := by ring
        _ ≤ (a : ℝ) * b * c := by
          apply mul_le_mul (mul_le_mul ha hb hz0 (by linarith)) hc hz0 (by positivity)
    have : ((N - p : ℕ) : ℝ) = (N : ℝ) - p := by push_cast [Nat.cast_sub hpN.le]; ring
    linarith
