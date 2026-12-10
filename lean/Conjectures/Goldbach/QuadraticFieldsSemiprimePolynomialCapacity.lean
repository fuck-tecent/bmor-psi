import Mathlib

theorem Conjectures.Goldbach.QuadraticFieldsSemiprimePolynomialCapacity : (by
  classical
  exact
    ∀ A : ℕ, ∃ C : ℝ, 0<C ∧ ∀ N M : ℕ, 2≤N → 0<M → M≤N^A →
      ∀ S : Finset ℕ,
        (∀ m ∈ S, ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q<r ∧ m=q*r ∧ q∣M ∧ r∣M) →
        (S.card : ℝ) ≤ C*(Real.log (N : ℝ))^2) := by
  classical
  intro A
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨((A : ℝ) / Real.log 2) ^ 2 + 1, by positivity, ?_⟩
  intro N M hN hM hMle S hS
  set P := M.primeFactors with hP
  have hsub : S ⊆ (P ×ˢ P).image (fun x => x.1 * x.2) := by
    intro m hm
    obtain ⟨q, r, hq, hr, _, rfl, hqM, hrM⟩ := hS m hm
    rw [Finset.mem_image]
    refine ⟨(q, r), ?_, rfl⟩
    rw [Finset.mem_product]
    exact ⟨Nat.mem_primeFactors.mpr ⟨hq, hqM, hM.ne'⟩, Nat.mem_primeFactors.mpr ⟨hr, hrM, hM.ne'⟩⟩
  have hcard : S.card ≤ P.card ^ 2 := by
    calc S.card ≤ ((P ×ˢ P).image (fun x => x.1 * x.2)).card := Finset.card_le_card hsub
      _ ≤ (P ×ˢ P).card := Finset.card_image_le
      _ = P.card ^ 2 := by rw [Finset.card_product, sq]
  have h2P : 2 ^ P.card ≤ M := by
    calc 2 ^ P.card ≤ ∏ p ∈ P, p :=
          Finset.pow_card_le_prod P id 2 (fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le)
      _ ≤ M := Nat.le_of_dvd hM (Nat.prod_primeFactors_dvd M)
  have hpow : (2 : ℝ) ^ P.card ≤ (N : ℝ) ^ A := by
    exact_mod_cast h2P.trans hMle
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hlog : (P.card : ℝ) * Real.log 2 ≤ (A : ℝ) * Real.log N := by
    have := Real.log_le_log (by positivity) hpow
    rwa [Real.log_pow, Real.log_pow] at this
  have hlogN : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N))
  have hk : (P.card : ℝ) ≤ (A : ℝ) / Real.log 2 * Real.log N := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hl2]; linarith
  have hk2 : (P.card : ℝ) ^ 2 ≤ ((A : ℝ) / Real.log 2 * Real.log N) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hk 2
  calc (S.card : ℝ) ≤ (P.card : ℝ) ^ 2 := by exact_mod_cast hcard
    _ ≤ ((A : ℝ) / Real.log 2 * Real.log N) ^ 2 := hk2
    _ = ((A : ℝ) / Real.log 2) ^ 2 * (Real.log N) ^ 2 := by ring
    _ ≤ (((A : ℝ) / Real.log 2) ^ 2 + 1) * (Real.log N) ^ 2 := by nlinarith [sq_nonneg (Real.log N)]
