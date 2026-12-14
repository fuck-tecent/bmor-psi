import Mathlib

theorem Conjectures.Goldbach.ExploreBuchstabTwoIterationExactDecomposition : (letI := Classical.propDecidable;
∀ (A : Finset ℕ) (z₁ z₂ : ℝ),
  (∀ n ∈ A, 2 ≤ n) → 2 ≤ z₁ → z₁ < z₂ →
  let S : Finset ℕ → ℝ → ℝ := fun B z =>
    ((B.filter (fun n : ℕ => ∀ r : ℕ, Nat.Prime r → r ∣ n → z ≤ (r : ℝ))).card : ℝ);
  let P_mid : Finset ℕ := (Finset.Icc 2 (Nat.ceil z₂)).filter
    (fun p : ℕ => Nat.Prime p ∧ z₁ ≤ (p : ℝ) ∧ (p : ℝ) < z₂);
  S A z₂ =
    S A z₁ -
    (∑ p ∈ P_mid, S (A.filter (fun n : ℕ => p ∣ n)) z₁) +
    (∑ p ∈ P_mid,
      ∑ q ∈ P_mid.filter (fun q : ℕ => q < p),
        S (A.filter (fun n : ℕ => (p * q) ∣ n)) (q : ℝ))) := by
  intro A z₁ z₂ hA hz1 hz12 S P_mid
  let _ := Classical.propDecidable
  -- general one-step Buchstab identity
  have key : ∀ (B : Finset ℕ) (a b : ℝ) (Q : Finset ℕ), (∀ n ∈ B, 2 ≤ n) → a ≤ b →
      (∀ r : ℕ, r.Prime → a ≤ (r : ℝ) → (r : ℝ) < b → r ∈ Q) →
      (∀ q ∈ Q, q.Prime ∧ a ≤ (q : ℝ) ∧ (q : ℝ) < b) →
      (B.filter (fun n : ℕ => ∀ r : ℕ, Nat.Prime r → r ∣ n → a ≤ (r : ℝ))).card =
        (B.filter (fun n : ℕ => ∀ r : ℕ, Nat.Prime r → r ∣ n → b ≤ (r : ℝ))).card +
        ∑ q ∈ Q, ((B.filter (fun n : ℕ => q ∣ n)).filter
          (fun n : ℕ => ∀ r : ℕ, Nat.Prime r → r ∣ n → (q : ℝ) ≤ (r : ℝ))).card := by
    intro B a b Q hB hab hQ1 hQ2
    set ra := fun n : ℕ => ∀ r : ℕ, Nat.Prime r → r ∣ n → a ≤ (r : ℝ) with hra
    set rb := fun n : ℕ => ∀ r : ℕ, Nat.Prime r → r ∣ n → b ≤ (r : ℝ) with hrb
    rw [← Finset.card_filter_add_card_filter_not (s := B.filter ra) rb]
    have e1 : (B.filter ra).filter rb = B.filter rb := by
      ext n
      simp only [Finset.mem_filter]
      constructor
      · exact fun h => ⟨h.1.1, h.2⟩
      · intro h; exact ⟨⟨h.1, fun r hr hrn => le_trans hab (h.2 r hr hrn)⟩, h.2⟩
    rw [e1]
    congr 1
    have hmaps : ∀ n ∈ (B.filter ra).filter (fun n => ¬ rb n), Nat.minFac n ∈ Q := by
      intro n hn
      simp only [Finset.mem_filter] at hn
      obtain ⟨⟨hnB, hna⟩, hnb⟩ := hn
      have hn1 : n ≠ 1 := (Nat.lt_of_lt_of_le one_lt_two (hB n hnB)).ne'
      have hmp := Nat.minFac_prime hn1
      apply hQ1 _ hmp (hna _ hmp (Nat.minFac_dvd n))
      simp only [rb, not_forall, not_le] at hnb
      obtain ⟨r, hr, hrn, hrb⟩ := hnb
      have := Nat.minFac_le_of_dvd hr.two_le hrn
      have : (Nat.minFac n : ℝ) ≤ r := by exact_mod_cast this
      linarith
    rw [Finset.card_eq_sum_card_fiberwise hmaps]
    apply Finset.sum_congr rfl
    intro q hq
    obtain ⟨hqp, haq, hqb⟩ := hQ2 q hq
    congr 1
    ext n
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨⟨⟨hnB, hna⟩, hnb⟩, hmin⟩
      refine ⟨⟨hnB, hmin ▸ Nat.minFac_dvd n⟩, ?_⟩
      intro r hr hrn
      have := Nat.minFac_le_of_dvd hr.two_le hrn
      rw [hmin] at this
      exact_mod_cast this
    · rintro ⟨⟨hnB, hqn⟩, hnq⟩
      have hn1 : n ≠ 1 := (Nat.lt_of_lt_of_le one_lt_two (hB n hnB)).ne'
      have hmin : Nat.minFac n = q := by
        apply le_antisymm (Nat.minFac_le_of_dvd hqp.two_le hqn)
        have := hnq _ (Nat.minFac_prime hn1) (Nat.minFac_dvd n)
        exact_mod_cast this
      refine ⟨⟨⟨hnB, fun r hr hrn => le_trans haq (hnq r hr hrn)⟩, ?_⟩, hmin⟩
      intro h
      have := h q hqp hqn
      linarith
  have hPm : ∀ p ∈ P_mid, p.Prime ∧ z₁ ≤ (p : ℝ) ∧ (p : ℝ) < z₂ := by
    intro p hp
    simp only [P_mid, Finset.mem_filter] at hp
    exact hp.2
  have outer := key A z₁ z₂ P_mid hA hz12.le (by
      intro r hr h1 h2
      simp only [P_mid, Finset.mem_filter, Finset.mem_Icc]
      refine ⟨⟨hr.two_le, ?_⟩, hr, h1, h2⟩
      have : (r : ℝ) ≤ (Nat.ceil z₂ : ℝ) := le_trans h2.le (Nat.le_ceil _)
      exact_mod_cast this) hPm
  have inner : ∀ p ∈ P_mid,
      ((A.filter (fun n : ℕ => p ∣ n)).filter
          (fun n : ℕ => ∀ r : ℕ, Nat.Prime r → r ∣ n → z₁ ≤ (r : ℝ))).card =
        ((A.filter (fun n : ℕ => p ∣ n)).filter
          (fun n : ℕ => ∀ r : ℕ, Nat.Prime r → r ∣ n → (p : ℝ) ≤ (r : ℝ))).card +
        ∑ q ∈ P_mid.filter (fun q : ℕ => q < p), ((A.filter (fun n : ℕ => (p * q) ∣ n)).filter
          (fun n : ℕ => ∀ r : ℕ, Nat.Prime r → r ∣ n → (q : ℝ) ≤ (r : ℝ))).card := by
    intro p hp
    obtain ⟨hpp, hzp, hpz⟩ := hPm p hp
    rw [key (A.filter (fun n : ℕ => p ∣ n)) z₁ p (P_mid.filter (fun q : ℕ => q < p))
      (fun n hn => hA n (Finset.mem_of_mem_filter n hn)) hzp ?_ ?_]
    · congr 1
      apply Finset.sum_congr rfl
      intro q hq
      simp only [Finset.mem_filter] at hq
      have hqp : q.Prime := (hPm q hq.1).1
      have hne : p ≠ q := hq.2.ne'
      have hcop : Nat.Coprime p q := (Nat.coprime_primes hpp hqp).mpr hne
      congr 1
      ext n
      simp only [Finset.mem_filter]
      constructor
      · rintro ⟨⟨⟨hnA, hpn⟩, hqn⟩, hr⟩
        exact ⟨⟨hnA, hcop.mul_dvd_of_dvd_of_dvd hpn hqn⟩, hr⟩
      · rintro ⟨⟨hnA, hpq⟩, hr⟩
        exact ⟨⟨⟨hnA, dvd_trans (dvd_mul_right p q) hpq⟩, dvd_trans (dvd_mul_left q p) hpq⟩, hr⟩
    · intro r hr h1 h2
      simp only [P_mid, Finset.mem_filter, Finset.mem_Icc]
      have h2' : r < p := by exact_mod_cast h2
      refine ⟨⟨⟨hr.two_le, ?_⟩, hr, h1, lt_trans h2 hpz⟩, h2'⟩
      have : (r : ℝ) ≤ (Nat.ceil z₂ : ℝ) := le_trans (lt_trans h2 hpz).le (Nat.le_ceil _)
      exact_mod_cast this
    · intro q hq
      simp only [Finset.mem_filter] at hq
      obtain ⟨hqp, hzq, -⟩ := hPm q hq.1
      exact ⟨hqp, hzq, by exact_mod_cast hq.2⟩
  simp only [S]
  rw [outer]
  push_cast
  have hin : ∀ p ∈ P_mid,
      (((A.filter (fun n : ℕ => p ∣ n)).filter
          (fun n : ℕ => ∀ r : ℕ, Nat.Prime r → r ∣ n → z₁ ≤ (r : ℝ))).card : ℝ) =
        (((A.filter (fun n : ℕ => p ∣ n)).filter
          (fun n : ℕ => ∀ r : ℕ, Nat.Prime r → r ∣ n → (p : ℝ) ≤ (r : ℝ))).card : ℝ) +
        ∑ q ∈ P_mid.filter (fun q : ℕ => q < p), (((A.filter (fun n : ℕ => (p * q) ∣ n)).filter
          (fun n : ℕ => ∀ r : ℕ, Nat.Prime r → r ∣ n → (q : ℝ) ≤ (r : ℝ))).card : ℝ) := by
    intro p hp
    exact_mod_cast inner p hp
  rw [Finset.sum_congr rfl hin]
  rw [Finset.sum_add_distrib]
  ring
