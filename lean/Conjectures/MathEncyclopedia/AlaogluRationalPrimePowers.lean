import Mathlib
import Conjectures.Goldbach.OaiDec12B09FourExponentialsConjecture

-- Project theorem submitted by olivershould (589ae6204dc2d4c0a57f66cf12d7895bdc07c943).
-- Port of OpenAI/math at 0a7d702ba75db81ba09de7600adeefcd637588c1 (Apache-2.0).

/- A valuation computes the exponent of every rational power of a prime
   whose value is rational. Negative exponents are included. -/
private theorem alaoglu_val {p : ℕ} (hp : p.Prime) (a r : ℚ)
    (hr : (p : ℝ) ^ (a : ℝ) = (r : ℝ)) :
    (a : ℝ) = ((padicValRat p r : ℤ) : ℝ) := by
  let : Fact p.Prime := ⟨hp⟩
  have hden : (a.den : ℝ) ≠ 0 := by exact_mod_cast a.den_ne_zero
  have he : (a : ℝ) * a.den = (a.num : ℝ) := by
    rw [Rat.cast_def, div_mul_cancel₀ _ hden]
  have hr' : (p : ℚ) ^ a.num = r ^ a.den := by
    apply Rat.cast_injective (α := ℝ)
    push_cast
    rw [← hr, ← Real.rpow_mul_natCast (by exact_mod_cast hp.pos.le), he,
      Real.rpow_intCast]
  have hv := congrArg (padicValRat p) hr'
  rw [padicValRat.zpow, padicValRat.self hp.one_lt, mul_one, padicValRat.pow] at hv
  apply mul_right_cancel₀ hden
  rw [he, mul_comm (↑(padicValRat p r) : ℝ)]
  exact_mod_cast hv

private theorem alaoglu_logs {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) :
    LinearIndependent ℚ ![(Real.log (q : ℝ) : ℂ), (Real.log (p : ℝ) : ℂ)] := by
  let : Fact p.Prime := ⟨hp⟩
  let : Fact q.Prime := ⟨hq⟩
  rw [linearIndependent_fin2]
  constructor
  · change (Real.log (p : ℝ) : ℂ) ≠ 0
    exact_mod_cast (Real.log_pos (show (1:ℝ) < p by exact_mod_cast hp.one_lt)).ne'
  intro a ha
  change a • (Real.log (p : ℝ) : ℂ) = (Real.log (q : ℝ) : ℂ) at ha
  rw [Rat.smul_def] at ha
  have he : (a : ℝ) * Real.log (p : ℝ) = Real.log (q : ℝ) := by
    apply Complex.ofReal_injective
    simpa only [Complex.ofReal_mul, Complex.ofReal_ratCast] using ha
  have hr : (p : ℝ) ^ (a : ℝ) = ((q : ℚ) : ℝ) := by
    rw [Real.rpow_def_of_pos (by exact_mod_cast hp.pos), mul_comm, he,
      Real.exp_log (by exact_mod_cast hq.pos), Rat.cast_natCast]
  have ha0 := alaoglu_val hp a q hr
  rw [padicValRat.of_nat, multiplicity_primes hpq, Nat.cast_zero, Int.cast_zero] at ha0
  rw [ha0, zero_mul] at he
  exact (Real.log_pos (show (1:ℝ) < q by exact_mod_cast hq.one_lt)).ne he

private theorem alaoglu_exp {p : ℕ} (hp : p.Prime) (x : ℝ)
    (h : ∃ r : ℚ, (p : ℝ)^x = r) :
    ∀ j : Fin 2, IsAlgebraic ℚ
      (Complex.exp ((Real.log (p : ℝ) : ℂ) * ![(x : ℂ), (1 : ℂ)] j)) := by
  obtain ⟨r, hr⟩ := h
  have hp' : 0 < (p : ℝ) := by exact_mod_cast hp.pos
  intro j
  fin_cases j
  · change IsAlgebraic ℚ (Complex.exp ((Real.log (p : ℝ) : ℂ) * (x : ℂ)))
    rw [← Complex.ofReal_mul, ← Complex.ofReal_exp, ← Real.rpow_def_of_pos hp',
      hr, Complex.ofReal_ratCast]
    exact isAlgebraic_ratCast ℚ r
  · change IsAlgebraic ℚ (Complex.exp ((Real.log (p : ℝ) : ℂ) * 1))
    rw [mul_one, ← Complex.ofReal_exp, Real.exp_log hp', Complex.ofReal_natCast]
    exact isAlgebraic_natCast p

private theorem alaoglu_from_four
    (four : (by
  classical
  exact
    ∀ (x : Fin 2 → ℂ) (y : Fin 2 → ℂ)
        (h1 : LinearIndependent ℚ x) (h2 : LinearIndependent ℚ y), ∃ i j : Fin 2, Transcendental ℚ (Complex.exp (x i * y j)))) : (by
  classical
  exact
    ∀ (p q : ℕ) (x : ℝ), p.Prime → q.Prime → p ≠ q → (∃ r : ℚ, (p : ℝ)^x = r) → (∃ s : ℚ, (q : ℝ)^x = s) → ∃ k : ℤ, x = k) := by
  intro p q x hp hq hpq hr hs
  by_cases h : ∃ a : ℚ, x = a
  · obtain ⟨a, rfl⟩ := h
    obtain ⟨r, hr⟩ := hr
    exact ⟨_, alaoglu_val hp a r hr⟩
  have hy : LinearIndependent ℚ ![(x : ℂ), (1 : ℂ)] := by
    rw [linearIndependent_fin2]
    refine ⟨one_ne_zero, ?_⟩
    intro a ha
    change a • (1 : ℂ) = (x : ℂ) at ha
    rw [Rat.smul_def, mul_one] at ha
    exact h ⟨a, Complex.ofReal_injective (by rw [Complex.ofReal_ratCast, ha])⟩
  obtain ⟨i, j, ht⟩ := four _ _ (alaoglu_logs hp hq hpq) hy
  exfalso
  apply ht
  fin_cases i
  · exact alaoglu_exp hq x hs j
  · exact alaoglu_exp hp x hr j

theorem Conjectures.MathEncyclopedia.AlaogluRationalPrimePowers : (by
  classical
  exact
    ∀ (p q : ℕ) (x : ℝ), p.Prime → q.Prime → p ≠ q → (∃ r : ℚ, (p : ℝ)^x = r) → (∃ s : ℚ, (q : ℝ)^x = s) → ∃ k : ℤ, x = k) := by
  exact alaoglu_from_four Conjectures.Goldbach.OaiDec12B09FourExponentialsConjecture
