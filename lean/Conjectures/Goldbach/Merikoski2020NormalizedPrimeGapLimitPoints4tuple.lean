import Mathlib
import Conjectures.Goldbach.Merikoski2020NormalizedPrimeGapLimitPoints4tuple.FourBlockSieve

theorem Conjectures.Goldbach.Merikoski2020NormalizedPrimeGapLimitPoints4tuple : (letI := Classical.propDecidable;
∀ β : Fin 4 → ℝ,
  (∀ i j : Fin 4, i < j → β i < β j) →
  ∃ (i j : Fin 4),
    i < j ∧
    ∀ (ε : ℝ) (X₀ : ℕ),
      0 < ε →
      ∃ (p q : ℕ),
        max X₀ 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧
        (∀ m ∈ Finset.Ioc p (q - 1), ¬m.Prime) ∧
        |(((q - p : ℕ) : ℝ) / Real.log (p : ℝ)) - (β j - β i)| < ε) := by
  intro β hβ
  have hex : ∀ n : ℕ, ∃ x : Fin 4 × Fin 4, x.1 < x.2 ∧ ∃ (p q : ℕ),
      max n 3 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧
      (∀ m ∈ Finset.Ioc p (q - 1), ¬m.Prime) ∧
      |(((q - p : ℕ) : ℝ) / Real.log (p : ℝ)) - (β x.2 - β x.1)| < 1 / ((n : ℝ) + 1) := fun n => by
    obtain ⟨i, j, hij, p, q, hpX, hpq, hpp, hqp, hno, hgap⟩ :=
      Merikoski4.exists_pair_for_eps_X0 β hβ (1 / ((n : ℝ) + 1)) n (by positivity)
    exact ⟨(i, j), hij, p, q, hpX, hpq, hpp, hqp, hno, hgap⟩
  choose f hf_lt hf_ex using hex
  obtain ⟨x, hinf⟩ := Finite.exists_infinite_fiber f
  obtain ⟨n0, hn0⟩ := hinf.nonempty
  refine ⟨x.1, x.2, hn0 ▸ hf_lt n0, fun ε X₀ hε => ?_⟩
  set N : ℕ := max X₀ (Nat.ceil (1 / ε))
  have hsub_fin : {n : ℕ | n < N}.Finite := Set.finite_lt_nat N
  have hdiff_inf : (f ⁻¹' {x} \ {n : ℕ | n < N}).Infinite := (Set.infinite_coe_iff.mp hinf).diff hsub_fin
  obtain ⟨n, hn_fib, hn_not_lt⟩ := hdiff_inf.nonempty
  have hfx : f n = x := hn_fib
  have hN_le : N ≤ n := not_lt.mp hn_not_lt
  obtain ⟨p, q, hpX, hpq, hpp, hqp, hno, hgap⟩ := hf_ex n
  rw [hfx] at hgap
  have hX0_le : max X₀ 3 ≤ p := (max_le_max_right 3 ((le_max_left X₀ _).trans hN_le)).trans hpX
  have h1_lt_eps : 1 / ((n : ℝ) + 1) < ε := by
    have hceil : 1 / ε ≤ (n : ℝ) := (Nat.le_ceil (1 / ε)).trans (by exact_mod_cast (le_max_right X₀ _).trans hN_le)
    rw [div_lt_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 1)]
    have h1 := (div_le_iff₀ hε).mp hceil
    nlinarith
  exact ⟨p, q, hX0_le, hpq, hpp, hqp, hno, hgap.trans h1_lt_eps⟩
