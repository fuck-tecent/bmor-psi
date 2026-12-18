import Mathlib

theorem Conjectures.EhMomentFrontier.EhR4ArithmeticFactorization : (by
  classical
  exact ∀ (x : ℝ) (q : ℕ), x ≠ 0 → 0 < q →
    let G := (Finset.Icc 1 (max 1 q)).filter (fun a => Nat.Coprime a q)
    let S := fun a : ℕ =>
      ∑ n ∈ Finset.Ioc 0 ⌊x⌋₊,
        if n % q = a % q then ArithmeticFunction.vonMangoldt n else 0
    let delta := fun a : ℕ => S a - x / (q.totient : ℝ)
    let phi : ℝ := q.totient
    (∑ a ∈ G, ∑ b ∈ G,
      ((delta a ^ 2 / x) - (delta b ^ 2 / x)) ^ 2) / (2 * phi) =
    (∑ a ∈ G, ∑ b ∈ G,
      ((delta a - delta b) * (delta a + delta b)) ^ 2) /
        (2 * phi * x ^ 2)) := by
  classical
  intro x q hx hq G S delta phi
  have hphi_pos : 0 < phi := by
    dsimp [phi]
    exact_mod_cast (Nat.totient_pos.mpr hq)
  have hterm : ∀ a b : ℕ,
      (delta a ^ 2 / x - delta b ^ 2 / x) ^ 2 =
      ((delta a - delta b) * (delta a + delta b)) ^ 2 / x ^ 2 := by
    intro a b
    field_simp [hx]
    ring
  have hsum_eq : (∑ a ∈ G, ∑ b ∈ G,
      ((delta a - delta b) * (delta a + delta b)) ^ 2 / x ^ 2) =
      (∑ a ∈ G, ∑ b ∈ G,
      ((delta a - delta b) * (delta a + delta b)) ^ 2) / x ^ 2 := by
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro a ha
    rw [Finset.sum_div]
  simp_rw [hterm]
  rw [hsum_eq]
  field_simp [hx, ne_of_gt hphi_pos, pow_ne_zero 2 hx]
