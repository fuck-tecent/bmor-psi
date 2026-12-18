import Mathlib

theorem Conjectures.TwinPrimes.F31p1MonicFiberBijectionAndConductorAnnihilation : (((∀ (d₀ k : ℕ) (B₀ F₁ F₂ : Polynomial (ZMod 3)),
      Polynomial.Monic B₀ → B₀.natDegree = d₀ →
      Polynomial.Monic F₁ → F₁.natDegree = k →
      Polynomial.Monic F₂ → F₂.natDegree = k →
      k < d₀ →
      Polynomial.modByMonic F₁ B₀ = Polynomial.modByMonic F₂ B₀ →
      F₁ = F₂) ∧
   (∀ (d₀ k : ℕ) (B₀ R : Polynomial (ZMod 3)),
      Polynomial.Monic B₀ → B₀.natDegree = d₀ →
      Polynomial.degree R < Polynomial.degree B₀ →
      d₀ ≤ k →
      (∀ Q : Polynomial (ZMod 3),
        Polynomial.Monic Q → Q.natDegree = k - d₀ →
          Polynomial.Monic (Q * B₀ + R) ∧
          (Q * B₀ + R).natDegree = k ∧
          Polynomial.modByMonic (Q * B₀ + R) B₀ = R ∧
          Polynomial.divByMonic (Q * B₀ + R) B₀ = Q))) ∧
  ((12 : ℕ) ^ 10 < (3 : ℕ) ^ 23 ∧
   ∀ (s u x d₀ : ℚ),
      0 ≤ u → u ≤ s → s ≤ 1 / 2 → 1 ≤ 3 * s - u → 8 * s + 5 * u ≤ 6 → 1 + s ≤ 4 * u →
      x ≤ ((1 - s) + (s - u)) / 2 →
      d₀ ≤ (1 - s) - u →
      -3 * (1 - s) - 4 * (s - u) + 2 * x + 5 * d₀ ≤ -((1 - s) - u) - 3 / 11 ∧
      d₀ - (1 - s) / 2 ≤ -1 / 11)) := by
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · intro d₀ k B₀ F₁ F₂ hB hd hF₁ hk₁ hF₂ hk₂ hlt heq
    have h1 : Polynomial.modByMonic F₁ B₀ = F₁ :=
      (Polynomial.modByMonic_eq_self_iff hB).mpr
        (Polynomial.degree_lt_degree (by rw [hk₁, hd]; exact hlt))
    have h2 : Polynomial.modByMonic F₂ B₀ = F₂ :=
      (Polynomial.modByMonic_eq_self_iff hB).mpr
        (Polynomial.degree_lt_degree (by rw [hk₂, hd]; exact hlt))
    rw [h1, h2] at heq
    exact heq
  · intro d₀ k B₀ R hB hd hR hk Q hQ hQd
    have hQB : Polynomial.Monic (Q * B₀) := hQ.mul hB
    have hdeg : (Q * B₀).natDegree = k := by
      rw [hQ.natDegree_mul hB, hQd, hd]
      omega
    have hRlt : Polynomial.degree R < Polynomial.degree (Q * B₀) := by
      rw [Polynomial.degree_eq_natDegree hQB.ne_zero, hdeg]
      rw [Polynomial.degree_eq_natDegree hB.ne_zero, hd] at hR
      exact lt_of_lt_of_le hR (by exact_mod_cast hk)
    have hu := Polynomial.div_modByMonic_unique (f := Q * B₀ + R) Q R hB ⟨by ring, hR⟩
    refine ⟨hQB.add_of_left hRlt, ?_, hu.2, hu.1⟩
    rw [Polynomial.natDegree_add_eq_left_of_degree_lt hRlt, hdeg]
  · norm_num
  · intro s u x d₀ h1 h2 h3 h4 h5 h6 h7 h8
    constructor <;> linarith
