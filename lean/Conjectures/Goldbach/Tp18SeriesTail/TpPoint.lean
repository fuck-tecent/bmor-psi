import Mathlib

namespace TpT

theorem point_aux (K δ : ℝ) (hk : 1 ≤ K) (hd : 0 < δ)
    (T : ℕ) (hT : K ^ δ⁻¹ ≤ (T : ℝ))
    (A : ℕ → ℂ) (N : ℕ) (h1 : A 1 = 1)
    (hm : ∀ m n : ℕ, 0 < m → 0 < n → m.Coprime n → A (m*n) = A m * A n)
    (hp : ∀ p : ℕ, p.Prime → ∀ k : ℕ,
      ‖A (p^(k+1))‖ * ((p^(k+1) : ℕ) : ℝ)^2 ≤ K * (Nat.gcd (p^(k+1)) N : ℝ))
    (n : ℕ) :
    ‖A n‖ * (n:ℝ)^2 ≤
      K ^ (n.primeFactors.filter (fun p => p < T)).card * (n:ℝ)^δ * (Nat.gcd n N : ℝ) := by
  have hk0 : 0 < K := lt_of_lt_of_le zero_lt_one hk
  induction n using Nat.recOnPrimeCoprime with
  | zero => simp [Real.zero_rpow hd.ne']
  | prime_pow p k hpr =>
    cases k with
    | zero => simp [h1]
    | succ k =>
      apply (hp p hpr k).trans
      apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
      rw [Nat.primeFactors_pow_succ, hpr.primeFactors]
      have hkp : 0 < p^(k+1) := pow_pos hpr.pos _
      by_cases h : p < T
      · simp only [Finset.filter_singleton, ite_eq_left h, Finset.card_singleton, pow_one]
        exact le_mul_of_one_le_right hk0.le
          (Real.one_le_rpow (by exact_mod_cast hkp : (1:ℝ) ≤ ((p^(k+1):ℕ):ℝ)) hd.le)
      · simp only [Finset.filter_singleton, ite_eq_right h, Finset.card_empty, pow_zero, one_mul]
        have htp : T ≤ p^(k+1) :=
          (le_of_not_gt h).trans (Nat.le_of_dvd hkp (dvd_pow_self p (by omega)))
        calc
          K = (K ^ δ⁻¹) ^ δ := (Real.rpow_inv_rpow hk0.le hd.ne').symm
          _ ≤ ((p^(k+1):ℕ):ℝ)^δ := Real.rpow_le_rpow (by positivity)
            (hT.trans (by exact_mod_cast htp)) hd.le
  | coprime a b ha hb hab ia ib =>
    have hdis : Disjoint (a.primeFactors.filter (fun p => p < T))
        (b.primeFactors.filter (fun p => p < T)) :=
      hab.disjoint_primeFactors.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    have hg : Nat.gcd (a*b) N = Nat.gcd a N * Nat.gcd b N := by
      rw [Nat.gcd_comm, hab.gcd_mul, Nat.gcd_comm N a, Nat.gcd_comm N b]
    rw [hm a b (by omega) (by omega) hab, norm_mul, hg, Nat.cast_mul, Nat.cast_mul,
      mul_pow, Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _), hab.primeFactors_mul,
      Finset.filter_union, Finset.card_union_of_disjoint hdis, pow_add]
    calc
      _ = (‖A a‖ * (a:ℝ)^2) * (‖A b‖ * (b:ℝ)^2) := by ring
      _ ≤ _ := mul_le_mul ia ib (by positivity) (by positivity)
      _ = _ := by ring

theorem point (K δ : ℝ) (hk : 1 ≤ K) (hd : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (A : ℕ → ℂ) (N : ℕ), A 1 = 1 →
      (∀ m n : ℕ, 0 < m → 0 < n → m.Coprime n → A (m*n) = A m * A n) →
      (∀ p : ℕ, p.Prime → ∀ k : ℕ,
        ‖A (p^(k+1))‖ * ((p^(k+1) : ℕ) : ℝ)^2 ≤ K * (Nat.gcd (p^(k+1)) N : ℝ)) →
      ∀ n : ℕ, 0 < n → ‖A n‖ * (n:ℝ)^2 ≤ C * (n:ℝ)^δ * (Nat.gcd n N : ℝ) := by
  obtain ⟨T,hT⟩ := exists_nat_gt (K ^ δ⁻¹)
  have hk0 : 0 < K := lt_of_lt_of_le zero_lt_one hk
  refine ⟨K^T, pow_pos hk0 _, ?_⟩
  intro A N h1 hm hp n _
  have hsub : n.primeFactors.filter (fun p => p < T) ⊆ Finset.range T :=
    fun _ hx => Finset.mem_range.mpr (Finset.mem_filter.mp hx).2
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_range] at hcard
  apply (point_aux K δ hk hd T hT.le A N h1 hm hp n).trans
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hk hcard) (by positivity)) (by positivity)

end TpT
