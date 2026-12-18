import Mathlib
import Conjectures.LogRank.MuSimulate

theorem Conjectures.LogRank.SrrBridge : (by
  classical
  exact
    (∃ C : ℕ, 0 < C ∧ ∀ (m n : ℕ) (M : Matrix (Fin m) (Fin n) ℝ), 0 < m → 0 < n → (∀ i j, M i j = 0 ∨ M i j = 1) →
    ∃ t : ℕ, t ≤ C*M.rank*(1+Nat.log 2 M.rank) ∧ (∃ (A : Fin t → Finset (Fin m)) (B : Fin t → Finset (Fin n)) (neg : Fin t → Bool),
    ∀ i j, M i j = ∑ k : Fin t, if i ∈ A k ∧ j ∈ B k then (if neg k then (-1 : ℝ) else 1) else 0))
    → ((∃ K d : ℕ, 0 < K ∧ 0 < d ∧ ∀ (m n : ℕ) (M : Matrix (Fin m) (Fin n) ℝ), 0 < m → 0 < n → (∀ i j, M i j = 0 ∨ M i j = 1) →
    ∀ t : ℕ, (∃ (A : Fin t → Finset (Fin m)) (B : Fin t → Finset (Fin n)) (neg : Fin t → Bool),
    ∀ i j, M i j = ∑ k : Fin t, if i ∈ A k ∧ j ∈ B k then (if neg k then (-1 : ℝ) else 1) else 0) → ∃ u : ℕ, u ≤ 2^(K*(1+Nat.log 2 t)^d) ∧ ∃ (X : Fin u → Finset (Fin m)) (Y : Fin u → Finset (Fin n)) (color : Fin u → ℝ),
    (∀ i j, ∃! k, i ∈ X k ∧ j ∈ Y k) ∧
    ∀ k, ∀ i ∈ X k, ∀ j ∈ Y k, M i j = color k)
    → (by
      classical
      exact
        ∃ C d : ℕ, 0 < C ∧ 0 < d ∧
        ∀ (m n : ℕ) (M : Matrix (Fin m) (Fin n) ℝ), 0 < m → 0 < n → (∀ i j, M i j = 0 ∨ M i j = 1) →
        ∃ (owner : ℕ → Bool) (row : ℕ → Fin m → Bool) (col : ℕ → Fin n → Bool) (out : ℕ → ℝ),
        ∀ i j, let step := fun v : ℕ => 2*v + (if (if owner v then row v i else col v j) then 1 else 0)
        M i j = out ((step^[C*(1+Nat.log 2 M.rank)^d]) 1)))) := by
  classical
  rintro ⟨C₁, hC₁, hH1⟩ ⟨K, d, hK, hd, hH2⟩
  apply Conjectures.LogRank.MuSimulate
  refine ⟨K * (C₁ + 3) ^ d, d, Nat.mul_pos hK (pow_pos (by omega) d), hd, ?_⟩
  intro m n M hm hn hM
  obtain ⟨t, ht_le, hrepr⟩ := hH1 m n M hm hn hM
  obtain ⟨u, hu_le, X, Y, color, hpart, hmono⟩ := hH2 m n M hm hn hM t hrepr
  -- Bound 1 + Nat.log 2 t ≤ (C₁ + 3) * (1 + Nat.log 2 M.rank)
  set s : ℕ := 1 + Nat.log 2 M.rank
  have hs_pos : 1 ≤ s := by omega
  have hlog_t : 1 + Nat.log 2 t ≤ (C₁ + 3) * s := by
    by_cases hrank0 : M.rank = 0
    · have ht0 : t = 0 := by rw [hrank0] at ht_le; simp at ht_le; exact ht_le
      subst ht0
      simp only [Nat.log_zero_right, add_zero]
      nlinarith
    · have hr_lt : M.rank < 2 ^ s := by
        simpa only [s, Nat.add_comm 1] using Nat.lt_pow_succ_log_self (b := 2) (by decide) M.rank
      have hC_lt : C₁ < 2 ^ C₁ := Nat.lt_two_pow_self
      have hs_lt : s < 2 ^ s := Nat.lt_two_pow_self
      have ht_lt : t < 2 ^ ((C₁ + 2) * s) := by
        have h1 : C₁ * M.rank * s < 2 ^ C₁ * 2 ^ s * 2 ^ s := by
          have h12 : C₁ * M.rank < 2 ^ C₁ * 2 ^ s :=
            Nat.mul_lt_mul_of_lt_of_lt hC_lt hr_lt
          exact Nat.mul_lt_mul_of_lt_of_lt h12 hs_lt
        have h2 : 2 ^ C₁ * 2 ^ s * 2 ^ s = 2 ^ (C₁ + 2 * s) := by
          rw [← pow_add, ← pow_add]
          congr 1
          omega
        have h3 : C₁ + 2 * s ≤ (C₁ + 2) * s := by nlinarith
        have h4 : 2 ^ (C₁ + 2 * s) ≤ 2 ^ ((C₁ + 2) * s) :=
          Nat.pow_le_pow_right (by decide) h3
        omega
      have hlog_lt : Nat.log 2 t < (C₁ + 2) * s := by
        by_cases ht0 : t = 0
        · rw [ht0, Nat.log_zero_right]; nlinarith
        · exact (Nat.log_lt_iff_lt_pow (by decide) ht0).mpr ht_lt
      nlinarith
  have hu_bound : u ≤ 2 ^ (K * (C₁ + 3) ^ d * s ^ d) := by
    have hexp : K * (1 + Nat.log 2 t) ^ d ≤ K * (C₁ + 3) ^ d * s ^ d := by
      have hpow : (1 + Nat.log 2 t) ^ d ≤ ((C₁ + 3) * s) ^ d := Nat.pow_le_pow_left hlog_t d
      rw [mul_pow] at hpow
      calc K * (1 + Nat.log 2 t) ^ d ≤ K * ((C₁ + 3) ^ d * s ^ d) := Nat.mul_le_mul_left K hpow
        _ = K * (C₁ + 3) ^ d * s ^ d := by ring
    exact hu_le.trans (Nat.pow_le_pow_right (by decide) hexp)
  -- Partition implies m * n = ∑ k : Fin u, (X k).card * (Y k).card
  have hsum_area : m * n = ∑ k : Fin u, (X k).card * (Y k).card := by
    have hcard_prod : (Finset.univ : Finset (Fin m × Fin n)).card = m * n := by
      simp
    rw [← hcard_prod]
    have hdisj : Set.PairwiseDisjoint ((Finset.univ : Finset (Fin u)) : Set (Fin u))
        (fun k => X k ×ˢ Y k) := by
      intro k₁ _ k₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      rintro ⟨i, j⟩ h1 h2
      simp only [Finset.mem_product] at h1 h2
      obtain ⟨k, _, huniq⟩ := hpart i j
      exact hne ((huniq k₁ h1).trans (huniq k₂ h2).symm)
    have hunion : (Finset.univ : Finset (Fin m × Fin n)) =
        Finset.univ.biUnion (fun k : Fin u => X k ×ˢ Y k) := by
      ext ⟨i, j⟩
      simp only [Finset.mem_univ, Finset.mem_biUnion, Finset.mem_product, true_and, true_iff]
      obtain ⟨k, hk, _⟩ := hpart i j
      exact ⟨k, hk⟩
    rw [hunion, Finset.card_biUnion hdisj]
    apply Finset.sum_congr rfl
    intro k _
    exact Finset.card_product (X k) (Y k)
  -- Fin u is nonempty because m * n > 0
  have hu_pos : 0 < u := by
    by_contra hu0
    have h0 : u = 0 := by omega
    subst h0
    simp at hsum_area
    have hmn : 0 < m * n := Nat.mul_pos hm hn
    omega
  have hne : (Finset.univ : Finset (Fin u)).Nonempty := ⟨⟨0, hu_pos⟩, Finset.mem_univ _⟩
  obtain ⟨k₀, _, hk₀_max⟩ := Finset.exists_max_image Finset.univ (fun k : Fin u => (X k).card * (Y k).card) hne
  refine ⟨X k₀, Y k₀, ?_, color k₀, hmono k₀⟩
  have hle_sum : ∑ k : Fin u, (X k).card * (Y k).card ≤ u * ((X k₀).card * (Y k₀).card) := by
    calc ∑ k : Fin u, (X k).card * (Y k).card
        ≤ ∑ _k : Fin u, ((X k₀).card * (Y k₀).card) :=
          Finset.sum_le_sum (fun k _ => hk₀_max k (Finset.mem_univ k))
      _ = u * ((X k₀).card * (Y k₀).card) := by
          simp
  rw [hsum_area]
  calc ∑ k : Fin u, (X k).card * (Y k).card
      ≤ u * ((X k₀).card * (Y k₀).card) := hle_sum
    _ = ((X k₀).card * (Y k₀).card) * u := mul_comm _ _
    _ ≤ ((X k₀).card * (Y k₀).card) * 2 ^ (K * (C₁ + 3) ^ d * s ^ d) :=
        Nat.mul_le_mul_left _ hu_bound
    _ = (X k₀).card * (Y k₀).card * 2 ^ (K * (C₁ + 3) ^ d * s ^ d) := by ring
