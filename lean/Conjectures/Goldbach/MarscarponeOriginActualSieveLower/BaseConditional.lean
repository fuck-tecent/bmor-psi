import Conjectures.Goldbach.MarscarponeOriginActualSieveLower.BaseReduction

open OriginSieve Filter

theorem OriginSieve.of_switch (hs : SwitchBound) : (by
  classical
  exact
    let C₀ : ℝ := ∏' p : {p : ℕ // p.Prime ∧ 2 < p}, (1 - 1 / ((p.val : ℝ) - 1) ^ 2)
    let singularSeries := fun (N : ℕ) =>
      2 * C₀ * ∏ p ∈ N.primeFactors.filter (2 < ·), ((p : ℝ) - 1) / ((p : ℝ) - 2)
    let win := fun (T : ℕ) => Finset.Ioc T (5 * T / 4)
    let primeError := fun (T m a : ℕ) =>
      (((win T).filter (fun p => p.Prime ∧ p % m = a % m)).card : ℝ) -
        ∫ t in (T : ℝ)..(5 * (T : ℝ) / 4), (1 / (Nat.totient m : ℝ)) / Real.log t
    ∃ N₀ : ℕ, ∀ N A H : ℕ, N₀ ≤ N → Even N → 0 < A → A ≤ H → 2 * A ≤ N → A + H ≤ N →
      (N : ℝ) ^ (697 / 800 : ℝ) ≤ (H : ℝ) →
      let T := (A + H) / 2
      let R₂ := ((win T).filter (fun p => p.Prime ∧ 1 < N - p ∧
        ArithmeticFunction.cardFactors (N - p) ≤ 2)).card
      let U := singularSeries N * (((5 * T / 4 - T : ℕ)) : ℝ) /
        (Real.log (T : ℝ) * Real.log (N : ℝ))
      let D := ⌊(N : ℝ) ^ (39 / 80 : ℝ)⌋₊
      ∃ (c₀ : ℝ) (coef : ℕ → ℝ),
        (7 : ℝ) / 1000 ≤ c₀ ∧
        (∀ m, |coef m| ≤ 1) ∧
        (∀ m, D < m → coef m = 0) ∧
        (∀ m, ¬ Nat.Coprime N m → coef m = 0) ∧
        c₀ * U + (∑ m ∈ Finset.Icc 1 D, coef m * primeError T m N) ≤ (R₂ : ℝ)) := by
  classical
  dsimp only
  obtain ⟨B,hB⟩ := eventually_atTop.mp (signed_lower.and hs)
  refine ⟨B, ?_⟩
  intro N A H hN he ha hah h2 hsum hlen
  let T := (A+H)/2
  have ht : eligible N T := by
    refine ⟨by unfold T; omega, hlen.trans ?_⟩
    exact_mod_cast (show H ≤ 2*T by unfold T; omega)
  obtain ⟨hlo,hhi⟩ := hB N hN
  obtain ⟨hc,hd,hn⟩ := coef_spec N T
  refine ⟨7/1000, coef N T, le_rfl, hc, hd, hn, ?_⟩
  rw [series N]
  change 7/1000 * U N T + (∑ m ∈ Finset.Icc 1 ⌊(N : ℝ) ^ θg⌋₊, coef N T m * err T m N) ≤ (R N T : ℝ)
  linarith only [hlo he T ht,hhi he T ht]
