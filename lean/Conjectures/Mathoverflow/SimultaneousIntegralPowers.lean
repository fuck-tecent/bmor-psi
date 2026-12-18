import Mathlib
import Conjectures.Goldbach.OaiDec12B09FourExponentialsConjecture

/- Reduction of MathOverflow 17560 using the verified Goldbach theorem
Conjectures.Goldbach.OaiDec12B09FourExponentialsConjecture.
For the four exponentials input see OpenAI, Schanuel's conjecture (2026),
https://github.com/openai/math/blob/main/lean/docs/382.md.
The logarithmic independence argument below uses only the valuation at two. -/
namespace IntegralPowers16

theorem rational_exponent (q : ℚ) (a : ℕ) (h : (2 : ℝ) ^ (q : ℝ) = (a : ℝ)) :
    (q : ℝ) = (a.factorization 2 : ℝ) := by
  have ha : 0 < (a : ℝ) := h ▸ Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) (q : ℝ)
  have ha1 : 1 ≤ (a : ℝ) := by
    have : 0 < a := by exact_mod_cast ha
    exact_mod_cast this
  have hq : 0 ≤ (q : ℝ) := by
    by_contra! hneg
    exact (not_lt_of_ge ha1) (h ▸ Real.rpow_lt_one_of_one_lt_of_neg (by norm_num : (1 : ℝ) < 2) hneg)
  have hn : 0 ≤ q.num := Rat.num_nonneg.mpr (by exact_mod_cast hq)
  have hd : (q.den : ℝ) ≠ 0 := by exact_mod_cast q.den_ne_zero
  have he : (q : ℝ) * q.den = (q.num.toNat : ℝ) := by
    rw [Rat.cast_def, div_mul_cancel₀ _ hd, ← Int.cast_natCast, Int.toNat_of_nonneg hn]
  have hp : (2 : ℝ) ^ q.num.toNat = (a : ℝ) ^ q.den := by
    rw [← Real.rpow_natCast, ← he, Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2), h]
  have hp' : (2 : ℕ) ^ q.num.toNat = a ^ q.den := by exact_mod_cast hp
  have hf : q.num.toNat = q.den * a.factorization 2 := by
    calc
      _ = ((2 : ℕ) ^ q.num.toNat).factorization 2 := (Nat.factorization_pow_self Nat.prime_two).symm
      _ = _ := by rw [hp', Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
  apply mul_right_cancel₀ hd
  rw [he, hf, Nat.cast_mul, mul_comm]

theorem log_pair : LinearIndependent ℚ ![((Real.log 3 : ℝ) : ℂ), ((Real.log 2 : ℝ) : ℂ)] := by
  rw [linearIndependent_fin2]
  constructor
  · change ((Real.log 2 : ℝ) : ℂ) ≠ 0
    exact_mod_cast (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne'
  · intro q hq
    change q • ((Real.log 2 : ℝ) : ℂ) = ((Real.log 3 : ℝ) : ℂ) at hq
    have hreal : (q : ℝ) * Real.log 2 = Real.log 3 := by
      apply Complex.ofReal_injective
      rw [Complex.ofReal_mul, Complex.ofReal_ratCast]
      simpa only [Rat.smul_def] using hq
    have hpow : (2 : ℝ) ^ (q : ℝ) = ((3 : ℕ) : ℝ) := by
      rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), mul_comm, hreal,
        Real.exp_log (by norm_num : (0 : ℝ) < 3)]
      norm_num
    rw [rational_exponent q 3 hpow, Nat.factorization_eq_zero_of_not_dvd (by decide : ¬ 2 ∣ (3 : ℕ))] at hpow
    norm_num at hpow

theorem exp_entry (n a : ℕ) (hn : 0 < (n : ℝ)) (x : ℝ)
    (h : (n : ℝ) ^ x = (a : ℝ)) :
    IsAlgebraic ℚ (Complex.exp ((Real.log n : ℝ) * (x : ℂ))) := by
  rw [← Complex.ofReal_mul, ← Complex.ofReal_exp,
    ← Real.rpow_def_of_pos hn, h, Complex.ofReal_natCast]
  exact isAlgebraic_natCast a

theorem reduce (four : ∀ (u v : Fin 2 → ℂ),
    LinearIndependent ℚ u → LinearIndependent ℚ v →
    ∃ i j : Fin 2, Transcendental ℚ (Complex.exp (u i * v j))) :
    ∀ x : ℝ, (∃ a : ℕ, (2 : ℝ)^x = (a : ℝ)) →
      (∃ b : ℕ, (3 : ℝ)^x = (b : ℝ)) → ∃ k : ℕ, x = (k : ℝ) := by
  rintro x ⟨a, ha⟩ ⟨b, hb⟩
  by_cases hx : ∃ q : ℚ, (q : ℝ) = x
  · obtain ⟨q, rfl⟩ := hx
    exact ⟨a.factorization 2, rational_exponent q a ha⟩
  have hy : LinearIndependent ℚ ![(x : ℂ), (1 : ℂ)] := by
    rw [linearIndependent_fin2]
    refine ⟨one_ne_zero, fun q h => hx ⟨q, Complex.ofReal_injective ?_⟩⟩
    change q • (1 : ℂ) = (x : ℂ) at h
    simpa only [Complex.ofReal_ratCast, Rat.smul_def, mul_one] using h
  obtain ⟨i, j, hij⟩ := four _ _ log_pair hy
  exfalso
  apply hij
  fin_cases i <;> fin_cases j
  · exact exp_entry 3 b (by norm_num) x (by simpa using hb)
  · simpa using exp_entry 3 3 (by norm_num) 1 (by simp)
  · exact exp_entry 2 a (by norm_num) x (by simpa using ha)
  · simpa using exp_entry 2 2 (by norm_num) 1 (by simp)

end IntegralPowers16

theorem Conjectures.Mathoverflow.SimultaneousIntegralPowers : (by
  classical
  exact
    ∀ x : ℝ, (∃ a : ℕ, (2 : ℝ)^x = (a : ℝ)) →
      (∃ b : ℕ, (3 : ℝ)^x = (b : ℝ)) → ∃ k : ℕ, x = (k : ℝ)) := by
  exact IntegralPowers16.reduce Conjectures.Goldbach.OaiDec12B09FourExponentialsConjecture
