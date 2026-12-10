import Mathlib

open MeasureTheory Finset

theorem Conjectures.Goldbach.AlpogeWangLowFareyZeroFrequencyDiagonal : (by
  classical
  exact
    ∀ (N D Q T : ℕ) (B ω₀ : ℝ) (a : ℕ → ℕ → ℂ) (γ : ℕ → ℂ),
      0 < D → 0 ≤ B → 0 ≤ ω₀ →
      (∀ n ∈ Finset.Icc 1 N, n.divisors.card ≤ T) →
      (∀ d n : ℕ, ‖a d n‖ ≤ B) →
      (∀ d ∈ Finset.Ioc D (2*D), ‖γ d‖ ≤ B) →
      (ω₀ * ∑ n ∈ Finset.Icc 1 N,
        ‖∑ d ∈ n.divisors, a d n‖^2) ≤ ω₀ * (N : ℝ) * (T : ℝ)^2 * B^2 ∧
      (ω₀ * ∑ q ∈ Finset.Icc 1 Q, (q.totient : ℝ) *
        ‖∑ d ∈ (Finset.Ioc D (2*D)).filter (q ∣ ·), γ d / (d : ℂ)‖^2) ≤
        4 * ω₀ * B^2 * (∑ q ∈ Finset.Icc 1 Q, (1 : ℝ)/(q : ℝ))) := by
  classical
  intro N D Q T B ω a γ hD hB hω hT ha hγ
  have hDr : 0 < (D:ℝ) := by exact_mod_cast hD
  constructor
  · have each (n : ℕ) (hn : n ∈ Icc 1 N) :
        ‖∑ d ∈ n.divisors, a d n‖ ≤ (T:ℝ)*B := by
      calc
        _ ≤ ∑ d ∈ n.divisors, ‖a d n‖ := norm_sum_le _ _
        _ ≤ ∑ _d ∈ n.divisors, B := sum_le_sum fun d _ => ha d n
        _ ≤ _ := by simpa using mul_le_mul_of_nonneg_right (show (n.divisors.card:ℝ) ≤ T by exact_mod_cast hT n hn) hB
    have hsum : (∑ n ∈ Icc 1 N, ‖∑ d ∈ n.divisors, a d n‖^2) ≤ ∑ _n ∈ Icc 1 N, ((T:ℝ)*B)^2 :=
      sum_le_sum fun n hn => pow_le_pow_left₀ (norm_nonneg _) (each n hn) 2
    calc
      _ ≤ ω * ∑ _n ∈ Icc 1 N, ((T:ℝ)*B)^2 := mul_le_mul_of_nonneg_left hsum hω
      _ = _ := by simp [Nat.card_Icc]; ring
  · have each (q : ℕ) (hq : q ∈ Icc 1 Q) :
        (q.totient:ℝ) * ‖∑ d ∈ (Ioc D (2*D)).filter (q ∣ ·), γ d / (d:ℂ)‖^2 ≤
          (4*B^2)*(1/(q:ℝ)) := by
      have hq' : 0 < q := (mem_Icc.mp hq).1
      have hqr : 0 < (q:ℝ) := by exact_mod_cast hq'
      let S := (Ioc D (2*D)).filter (q ∣ ·)
      have hn : S.card ≤ 2*D/q := by
        rw [← Nat.card_multiples']
        apply card_le_card
        intro n h
        obtain ⟨hn,hd⟩ := mem_filter.mp h
        obtain ⟨h1,h2⟩ := mem_Ioc.mp hn
        exact mem_filter.mpr ⟨mem_range.mpr (by omega), by omega, hd⟩
      have hc : (S.card:ℝ) ≤ (2*D:ℝ)/q := (le_div_iff₀ hqr).mpr (by
        exact_mod_cast (Nat.mul_le_mul_right q hn).trans (Nat.div_mul_le_self _ _))
      have hz : ‖∑ d ∈ S, γ d/(d:ℂ)‖ ≤ 2*B/q := by
        calc
          _ ≤ ∑ d ∈ S, ‖γ d/(d:ℂ)‖ := norm_sum_le _ _
          _ ≤ ∑ _d ∈ S, B/(D:ℝ) := by
            apply sum_le_sum; intro d hd
            have hm := (mem_filter.mp hd).1
            have hl : (D:ℝ) ≤ d := by exact_mod_cast (mem_Ioc.mp hm).1.le
            rw [norm_div, Complex.norm_natCast]
            exact div_le_div₀ hB (hγ d hm) hDr hl
          _ ≤ ((2*D:ℝ)/q)*(B/D) := by simpa using mul_le_mul_of_nonneg_right hc (show 0 ≤ B/(D:ℝ) by positivity)
          _ = _ := by field_simp
      calc
        _ ≤ (q:ℝ)*(2*B/q)^2 := mul_le_mul (by exact_mod_cast Nat.totient_le q)
          (pow_le_pow_left₀ (norm_nonneg _) hz 2) (sq_nonneg _) (by positivity)
        _ = _ := by field_simp; ring
    calc
      _ ≤ ω * ∑ q ∈ Icc 1 Q, (4*B^2)*(1/(q:ℝ)) := mul_le_mul_of_nonneg_left (sum_le_sum each) hω
      _ = _ := by rw [← mul_sum]; ring
