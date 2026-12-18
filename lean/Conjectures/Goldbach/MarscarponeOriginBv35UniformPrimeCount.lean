import Conjectures.Goldbach.MarscarponeOriginBv35UniformPrimeCount.Transfer

open OriginBV Filter

theorem Conjectures.Goldbach.MarscarponeOriginBv35UniformPrimeCount : (by
  classical
  exact
    (∀ A : ℝ, 0 < A → ∃ (C : ℝ) (X₀ : ℕ), 0 < C ∧ ∀ X : ℕ, X₀ ≤ X → ∃ B : ℕ → ℝ, (∀ q ∈ Finset.Icc 1 ⌊(X : ℝ) ^ (3 / 5 : ℝ)⌋₊, ∀ a : ℕ, Nat.Coprime a q → |(∑ k ∈ (Finset.Icc 1 X).filter (fun k => k % q = a % q), ArithmeticFunction.vonMangoldt k) - (X : ℝ) / (Nat.totient q : ℝ)| ≤ B q) ∧ (∑ q ∈ Finset.Icc 1 ⌊(X : ℝ) ^ (3 / 5 : ℝ)⌋₊, B q) ≤ C * (X : ℝ) / (Real.log (X : ℝ)) ^ A) →
    let primeError := fun (T q a : ℕ) =>
      (((Finset.Ioc T (5 * T / 4)).filter (fun p => p.Prime ∧ p % q = a % q)).card : ℝ) -
        ∫ t in (T : ℝ)..(5 * (T : ℝ) / 4), (1 / (Nat.totient q : ℝ)) / Real.log t
    ∀ A : ℝ, 0 < A → ∃ (C : ℝ) (X₀ : ℕ), 0 < C ∧ ∀ X : ℕ, X₀ ≤ X → ∃ B : ℕ → ℝ,
      (∀ q ∈ Finset.Icc 1 ⌊(X : ℝ) ^ (3 / 5 : ℝ)⌋₊, ∀ a : ℕ, Nat.Coprime a q →
          ∀ T : ℕ, X ≤ T → T ≤ 5 * X / 4 → |primeError T q a| ≤ B q) ∧
      (∑ q ∈ Finset.Icc 1 ⌊(X : ℝ) ^ (3 / 5 : ℝ)⌋₊, B q) ≤ C * (X : ℝ) / (Real.log (X : ℝ)) ^ A) := by
  intro h
  dsimp only
  intro A hA
  obtain ⟨C, X₀, hc, hC⟩ := h (A + (A + 2)) (by positivity)
  obtain ⟨K, hk, hK⟩ := tail_bound A
  obtain ⟨N, hn⟩ := eventually_atTop.1
    (hK.and ((log_small (A + 2)).and (large_log.and
      ((eventually_ge_atTop X₀).and (eventually_ge_atTop 2)))))
  refine ⟨3 * (8 * C + 12 + K), N, by positivity, fun X hX => ?_⟩
  obtain ⟨⟨E, he, hs⟩, hL, hl, hx, hx2⟩ := hn X hX
  have h2 : 2 ≤ (X : ℝ) := by exact_mod_cast hx2
  have hp (Y : ℕ) (hY : X ≤ Y) : ∃ B : ℕ → ℝ, Point Y B ∧
      ∑ q ∈ Finset.Icc 1 (cutoff Y), B q ≤ C * Y / Real.log (Y : ℝ) ^ (A + (A + 2)) := by
    obtain ⟨B, hb, ht⟩ := hC Y (hx.trans hY)
    refine ⟨B, fun q hq a ha => ?_, ht⟩
    simpa only [psi, Nat.floor_natCast, Nat.ModEq] using hb q hq a ha
  obtain ⟨U, hu, hm⟩ := uniform_psi hA hc (by linarith) hl hL hp
  refine ⟨fun q => 3 * (U q + E q), ?_, ?_⟩
  · intro q hq a ha T ht ht'
    exact window_bound h2 hl ht ht' (hu q hq a ha) (he q a)
  · rw [← Finset.mul_sum, Finset.sum_add_distrib]
    exact (mul_le_mul_of_nonneg_left (add_le_add hm hs) (by norm_num : (0 : ℝ) ≤ 3)).trans_eq
      (by ring)
