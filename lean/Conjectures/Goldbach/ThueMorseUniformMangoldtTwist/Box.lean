import Mathlib
import Conjectures.Goldbach.ThueMorseUniformMangoldtTwist.Base

/- Adapted from MauduitRivat2010SumOfDigitsPrimesGelfond in goldbach-proofs,
   Apache-2.0, revision c16c29f20. Uniform linear twist and explicit binary rates. -/
open scoped BigOperators
open Finset
namespace UniformTM
noncomputable section

lemma type2_dyadic_box_ordered {q : ℕ} (hq : 2 ≤ q) (α : ℝ)
    (a b : ℕ → ℂ) (ha : ∀ k, ‖a k‖ ≤ 1) (hb : ∀ l, ‖b l‖ ≤ 1)
    {β_rect : ℝ} {ν₀ : ℕ} (hβ_pos : 0 < β_rect)
    (hrect : ∀ (M₁ M N₁ N : ℕ) (τ : ℝ),
      1 ≤ M → 1 ≤ N₁ → 1 ≤ N → 1 ≤ τ →
      ν₀ ≤ Nat.log q (N₁ + N) + 1 →
      ((N₁ + N : ℕ) : ℝ) ≤ 4 * τ * (M : ℝ) →
      ((N₁ + N : ℕ) : ℝ) ≤ 4 * τ * (N : ℝ) →
      τ ≤ (q : ℝ) ^ (2 * β_rect * ((Nat.log q (N₁ + N) + 1 : ℕ) : ℝ)) →
      ‖∑ m ∈ Finset.Ico M₁ (M₁ + M), ∑ n ∈ Finset.Ico N₁ (N₁ + N),
          a m * b n * fDigit q α (m * n)‖ ≤
        (M : ℝ) * (N : ℝ) * ((N₁ + N : ℕ) : ℝ) ^ (-β_rect))
    {N K₁ K₂ L₁ L₂ T : ℕ}
    (hN1 : 1 ≤ N) (hL1 : 1 ≤ L₁) (hLK : L₁ ≤ K₁)
    (hK2 : K₂ ≤ 2 * K₁) (hL2 : L₂ ≤ 2 * L₁)
    (hT1 : 1 ≤ T)
    (hν_L1 : ν₀ ≤ Nat.log q L₁ + 1)
    (hT_sq : ((T : ℝ) ^ 2) ≤ (q : ℝ) ^ (2 * β_rect * ((Nat.log q L₁ + 1 : ℕ) : ℝ))) :
    ‖∑ k ∈ Finset.Ico K₁ K₂, ∑ l ∈ (Finset.Ico L₁ L₂).filter (fun l => k * l ≤ N),
        a k * b l * fDigit q α (k * l)‖ ≤
      4 * (N : ℝ) / (T : ℝ) +
      4 * (T : ℝ) * Real.sqrt (N : ℝ) +
      4 * (T : ℝ) * ((N : ℝ) / (L₁ : ℝ)) +
      (N : ℝ) * (L₁ : ℝ) ^ (-β_rect) := by
  have hTpos : (0 : ℝ) < (T : ℝ) := by positivity
  have hL1pos : (0 : ℝ) < (L₁ : ℝ) := by positivity
  have hNnn : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
  have hrhs_nn : 0 ≤ 4 * (N : ℝ) / (T : ℝ) + 4 * (T : ℝ) * Real.sqrt (N : ℝ) +
      4 * (T : ℝ) * ((N : ℝ) / (L₁ : ℝ)) + (N : ℝ) * (L₁ : ℝ) ^ (-β_rect) := by
    have : 0 ≤ (L₁ : ℝ) ^ (-β_rect) := Real.rpow_nonneg (Nat.cast_nonneg L₁) _
    positivity

  by_cases hgtN : N < K₁ * L₁
  · have hzero : ∑ k ∈ Finset.Ico K₁ K₂, ∑ l ∈ (Finset.Ico L₁ L₂).filter (fun l => k * l ≤ N),
        a k * b l * fDigit q α (k * l) = 0 := by
      refine Finset.sum_eq_zero fun k hk => Finset.sum_eq_zero fun l hl => ?_
      simp only [Finset.mem_filter, Finset.mem_Ico] at hk hl
      have : K₁ * L₁ ≤ k * l := Nat.mul_le_mul hk.1 hl.1.1
      omega
    rw [hzero, norm_zero]; exact hrhs_nn
  push Not at hgtN
  have hL1_sq : (L₁ : ℝ) ≤ Real.sqrt (N : ℝ) := by
    have h1 : L₁ * L₁ ≤ N := le_trans (Nat.mul_le_mul_right L₁ hLK) hgtN
    have h2 : (L₁ : ℝ) ^ 2 ≤ (N : ℝ) := by rw [sq]; exact_mod_cast h1
    exact Real.le_sqrt_of_sq_le h2
  have hK1_le : (K₁ : ℝ) ≤ (N : ℝ) / (L₁ : ℝ) := by
    rw [le_div_iff₀ hL1pos]; exact_mod_cast hgtN
  set K := K₂ - K₁
  set L := L₂ - L₁
  have hK_le : K ≤ K₁ := by omega
  have hL_le : L ≤ L₁ := by omega

  have htriv : ‖∑ k ∈ Finset.Ico K₁ K₂, ∑ l ∈ (Finset.Ico L₁ L₂).filter (fun l => k * l ≤ N),
        a k * b l * fDigit q α (k * l)‖ ≤ (K : ℝ) * (L : ℝ) := by
    calc _ ≤ ∑ k ∈ Finset.Ico K₁ K₂, ‖∑ l ∈ (Finset.Ico L₁ L₂).filter (fun l => k * l ≤ N),
              a k * b l * fDigit q α (k * l)‖ := norm_sum_le _ _
      _ ≤ ∑ _k ∈ Finset.Ico K₁ K₂, (L : ℝ) := by
            refine Finset.sum_le_sum fun k _ => ?_
            calc _ ≤ ∑ l ∈ (Finset.Ico L₁ L₂).filter (fun l => k * l ≤ N),
                      ‖a k * b l * fDigit q α (k * l)‖ := norm_sum_le _ _
              _ ≤ ∑ _l ∈ (Finset.Ico L₁ L₂).filter (fun l => k * l ≤ N), (1 : ℝ) :=
                    Finset.sum_le_sum fun l _ => by
                      rw [norm_mul, norm_mul, norm_fDigit, mul_one]
                      calc ‖a k‖ * ‖b l‖ ≤ 1 * 1 := mul_le_mul (ha k) (hb l) (norm_nonneg _) zero_le_one
                        _ = 1 := one_mul 1
              _ = (((Finset.Ico L₁ L₂).filter (fun l => k * l ≤ N)).card : ℝ) := by
                    rw [Finset.sum_const, nsmul_eq_mul, mul_one]
              _ ≤ (L : ℝ) := by
                    have h1 : ((Finset.Ico L₁ L₂).filter (fun l => k * l ≤ N)).card ≤ L := by
                      have := Finset.card_filter_le (Finset.Ico L₁ L₂) (fun l => k * l ≤ N)
                      rw [Nat.card_Ico] at this; exact this
                    exact_mod_cast h1
      _ = (K : ℝ) * (L : ℝ) := by rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
  have hterm_nn1 : 0 ≤ 4 * (N : ℝ) / (T : ℝ) := by positivity
  have hterm_nn2 : 0 ≤ (T : ℝ) * Real.sqrt (N : ℝ) := by positivity
  have hterm_nn3 : 0 ≤ (T : ℝ) * ((N : ℝ) / (L₁ : ℝ)) := by positivity
  have hterm_nn4 : 0 ≤ (N : ℝ) * (L₁ : ℝ) ^ (-β_rect) := mul_nonneg hNnn (Real.rpow_nonneg (Nat.cast_nonneg L₁) _)

  by_cases hK_small : K < 2 * T
  · have h1 : (K : ℝ) * (L : ℝ) ≤ 2 * (T : ℝ) * Real.sqrt (N : ℝ) := by
      have hKR : (K : ℝ) ≤ 2 * (T : ℝ) := by exact_mod_cast le_of_lt hK_small
      have hLR : (L : ℝ) ≤ Real.sqrt (N : ℝ) := le_trans (by exact_mod_cast hL_le) hL1_sq
      exact mul_le_mul hKR hLR (Nat.cast_nonneg L) (by positivity)
    linarith only [htriv, h1, hterm_nn1, hterm_nn2, hterm_nn3, hterm_nn4]
  by_cases hL_small : L < 2 * T
  · have h1 : (K : ℝ) * (L : ℝ) ≤ 2 * (T : ℝ) * ((N : ℝ) / (L₁ : ℝ)) := by
      have hKR : (K : ℝ) ≤ (N : ℝ) / (L₁ : ℝ) := le_trans (by exact_mod_cast hK_le) hK1_le
      have hLR : (L : ℝ) ≤ 2 * (T : ℝ) := by exact_mod_cast le_of_lt hL_small
      calc (K : ℝ) * (L : ℝ) ≤ ((N : ℝ) / (L₁ : ℝ)) * (2 * (T : ℝ)) :=
            mul_le_mul hKR hLR (Nat.cast_nonneg L) (by positivity)
        _ = _ := by ring
    linarith only [htriv, h1, hterm_nn1, hterm_nn2, hterm_nn3, hterm_nn4]
  by_cases hK_thin : K * T < K₁
  · have h1 : (K : ℝ) * (L : ℝ) ≤ (N : ℝ) / (T : ℝ) := by
      rw [le_div_iff₀ hTpos]
      have hnat : K * L * T ≤ N := by
        calc K * L * T = (K * T) * L := by ring
          _ ≤ K₁ * L₁ := Nat.mul_le_mul (le_of_lt hK_thin) hL_le
          _ ≤ N := hgtN
      exact_mod_cast hnat
    have h4NT : (N : ℝ) / (T : ℝ) ≤ 4 * (N : ℝ) / (T : ℝ) := by
      rw [mul_div_assoc]
      have hnn : 0 ≤ (N : ℝ) / (T : ℝ) := by positivity
      linarith
    linarith only [htriv, h1, h4NT, hterm_nn2, hterm_nn3, hterm_nn4]
  push Not at hK_small hL_small hK_thin

  set ΔK := K / T
  have hΔK_ge2 : 2 ≤ ΔK := by
    have : 2 * T ≤ K := hK_small
    exact (Nat.le_div_iff_mul_le (by omega)).mpr this
  have hΔK_pos : 1 ≤ ΔK := by omega
  have hTΔK_le : T * ΔK ≤ K := Nat.mul_div_le K T
  have hrem_lt : K - T * ΔK < T := by
    have h1 : T * ΔK + K % T = K := Nat.div_add_mod K T
    have h2 : K % T < T := Nat.mod_lt K (by omega)
    omega
  have hK1_le_2T2ΔK : K₁ ≤ 2 * T * T * ΔK := by
    have hK_le_2TΔK : K ≤ 2 * T * ΔK := by
      have h1 : T * ΔK + K % T = K := Nat.div_add_mod K T
      have h2 : K % T < T := Nat.mod_lt K (by omega)
      nlinarith only [h1, h2, hΔK_ge2, hT1]
    have h3 : K * T ≤ (2 * T * ΔK) * T := Nat.mul_le_mul_right T hK_le_2TΔK
    calc K₁ ≤ K * T := hK_thin
      _ ≤ (2 * T * ΔK) * T := h3
      _ = 2 * T * T * ΔK := by ring

  have hsplit_k :
      ∑ k ∈ Finset.Ico K₁ K₂, ∑ l ∈ (Finset.Ico L₁ L₂).filter (fun l => k * l ≤ N),
        a k * b l * fDigit q α (k * l) =
      (∑ j ∈ range T, ∑ k ∈ Finset.Ico (K₁ + j * ΔK) (K₁ + (j + 1) * ΔK),
        ∑ l ∈ (Finset.Ico L₁ L₂).filter (fun l => k * l ≤ N), a k * b l * fDigit q α (k * l)) +
      (∑ k ∈ Finset.Ico (K₁ + T * ΔK) K₂,
        ∑ l ∈ (Finset.Ico L₁ L₂).filter (fun l => k * l ≤ N), a k * b l * fDigit q α (k * l)) := by
    have hpart : ∀ m : ℕ,
        ∑ k ∈ Finset.Ico K₁ (K₁ + m * ΔK),
          ∑ l ∈ (Finset.Ico L₁ L₂).filter (fun l => k * l ≤ N), a k * b l * fDigit q α (k * l) =
        ∑ j ∈ range m, ∑ k ∈ Finset.Ico (K₁ + j * ΔK) (K₁ + (j + 1) * ΔK),
          ∑ l ∈ (Finset.Ico L₁ L₂).filter (fun l => k * l ≤ N), a k * b l * fDigit q α (k * l) := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        rw [Finset.sum_range_succ, ← ih]
        have hIco : Finset.Ico K₁ (K₁ + (m + 1) * ΔK) =
            Finset.Ico K₁ (K₁ + m * ΔK) ∪ Finset.Ico (K₁ + m * ΔK) (K₁ + (m + 1) * ΔK) := by
          ext k; simp only [Finset.mem_union, Finset.mem_Ico]
          have : (m + 1) * ΔK = m * ΔK + ΔK := by ring
          omega
        have hdisj : Disjoint (Finset.Ico K₁ (K₁ + m * ΔK)) (Finset.Ico (K₁ + m * ΔK) (K₁ + (m + 1) * ΔK)) := by
          rw [Finset.disjoint_left]; intro k h1 h2; simp only [Finset.mem_Ico] at h1 h2; omega
        rw [hIco, Finset.sum_union hdisj]
    have hIco_all : Finset.Ico K₁ K₂ = Finset.Ico K₁ (K₁ + T * ΔK) ∪ Finset.Ico (K₁ + T * ΔK) K₂ := by
      ext k; simp only [Finset.mem_union, Finset.mem_Ico]; omega
    have hdisj_all : Disjoint (Finset.Ico K₁ (K₁ + T * ΔK)) (Finset.Ico (K₁ + T * ΔK) K₂) := by
      rw [Finset.disjoint_left]; intro k h1 h2; simp only [Finset.mem_Ico] at h1 h2; omega
    rw [hIco_all, Finset.sum_union hdisj_all, hpart T]

  have hrem_bd :
      ‖∑ k ∈ Finset.Ico (K₁ + T * ΔK) K₂,
        ∑ l ∈ (Finset.Ico L₁ L₂).filter (fun l => k * l ≤ N), a k * b l * fDigit q α (k * l)‖ ≤
      (T : ℝ) * Real.sqrt (N : ℝ) := by
    calc _ ≤ ∑ k ∈ Finset.Ico (K₁ + T * ΔK) K₂, (L : ℝ) := by
            refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun k _ => ?_)
            calc _ ≤ ∑ l ∈ (Finset.Ico L₁ L₂).filter (fun l => k * l ≤ N), (1 : ℝ) :=
                  le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun l _ => by
                    rw [norm_mul, norm_mul, norm_fDigit, mul_one]
                    calc ‖a k‖ * ‖b l‖ ≤ 1 * 1 := mul_le_mul (ha k) (hb l) (norm_nonneg _) zero_le_one
                      _ = 1 := one_mul 1)
              _ ≤ (L : ℝ) := by
                    rw [Finset.sum_const, nsmul_eq_mul, mul_one]
                    have h1 := Finset.card_filter_le (Finset.Ico L₁ L₂) (fun l => k * l ≤ N)
                    rw [Nat.card_Ico] at h1; exact_mod_cast h1
      _ = ((K₂ - (K₁ + T * ΔK) : ℕ) : ℝ) * (L : ℝ) := by rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
      _ ≤ (T : ℝ) * Real.sqrt (N : ℝ) := by
            have h1 : ((K₂ - (K₁ + T * ΔK) : ℕ) : ℝ) ≤ (T : ℝ) := by exact_mod_cast (by omega : K₂ - (K₁ + T * ΔK) ≤ T)
            have h2 : (L : ℝ) ≤ Real.sqrt (N : ℝ) := le_trans (by exact_mod_cast hL_le) hL1_sq
            exact mul_le_mul h1 h2 (Nat.cast_nonneg L) (by positivity)

  have hj_bd : ∀ j ∈ range T,
      ‖∑ k ∈ Finset.Ico (K₁ + j * ΔK) (K₁ + (j + 1) * ΔK),
        ∑ l ∈ (Finset.Ico L₁ L₂).filter (fun l => k * l ≤ N), a k * b l * fDigit q α (k * l)‖ ≤
      (ΔK : ℝ) * ((N / (K₁ + j * ΔK) - N / (K₁ + (j + 1) * ΔK) : ℕ) : ℝ) +
      (ΔK : ℝ) * ((L₁ / T : ℕ) : ℝ) +
      (ΔK : ℝ) * (L₁ : ℝ) * (L₁ : ℝ) ^ (-β_rect) := by
    intro j _
    set k_lo := K₁ + j * ΔK
    set k_hi := K₁ + (j + 1) * ΔK
    set L_cut := max L₁ (min L₂ (N / k_hi + 1))

    have hsplit_l : ∀ k ∈ Finset.Ico k_lo k_hi,
        (Finset.Ico L₁ L₂).filter (fun l => k * l ≤ N) =
        Finset.Ico L₁ L_cut ∪ (Finset.Ico L_cut L₂).filter (fun l => k * l ≤ N) := by
      intro k hk
      simp only [Finset.mem_Ico] at hk
      ext l; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_Ico]
      constructor
      · rintro ⟨⟨hl1, hl2⟩, hkl⟩
        by_cases hlt : l < L_cut
        · exact Or.inl ⟨hl1, hlt⟩
        · exact Or.inr ⟨⟨by omega, hl2⟩, hkl⟩
      · rintro (⟨hl1, hlt⟩ | ⟨⟨hge, hl2⟩, hkl⟩)
        · have hl2 : l < L₂ := by dsimp only [L_cut] at hlt; omega
          have hkl : k * l ≤ N := by
            have hle_div : l ≤ N / k_hi := by dsimp only [L_cut] at hlt; omega
            calc k * l ≤ k_hi * l := Nat.mul_le_mul_right l (le_of_lt hk.2)
              _ ≤ k_hi * (N / k_hi) := Nat.mul_le_mul_left k_hi hle_div
              _ ≤ N := Nat.mul_div_le N k_hi
          exact ⟨⟨hl1, hl2⟩, hkl⟩
        · exact ⟨⟨by dsimp only [L_cut] at hge; omega, hl2⟩, hkl⟩
    have hdisj_l : ∀ k, Disjoint (Finset.Ico L₁ L_cut) ((Finset.Ico L_cut L₂).filter (fun l => k * l ≤ N)) := by
      intro k; rw [Finset.disjoint_left]; intro l h1 h2
      simp only [Finset.mem_Ico, Finset.mem_filter] at h1 h2; omega
    have hsum_eq :
        ∑ k ∈ Finset.Ico k_lo k_hi, ∑ l ∈ (Finset.Ico L₁ L₂).filter (fun l => k * l ≤ N),
          a k * b l * fDigit q α (k * l) =
        (∑ k ∈ Finset.Ico k_lo k_hi, ∑ l ∈ Finset.Ico L₁ L_cut, a k * b l * fDigit q α (k * l)) +
        (∑ k ∈ Finset.Ico k_lo k_hi, ∑ l ∈ (Finset.Ico L_cut L₂).filter (fun l => k * l ≤ N),
          a k * b l * fDigit q α (k * l)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [hsplit_l k hk, Finset.sum_union (hdisj_l k)]
    rw [hsum_eq]

    have hbdry :
        ‖∑ k ∈ Finset.Ico k_lo k_hi, ∑ l ∈ (Finset.Ico L_cut L₂).filter (fun l => k * l ≤ N),
          a k * b l * fDigit q α (k * l)‖ ≤
        (ΔK : ℝ) * ((N / k_lo - N / k_hi : ℕ) : ℝ) := by
      calc _ ≤ ∑ k ∈ Finset.Ico k_lo k_hi, ((N / k_lo - N / k_hi : ℕ) : ℝ) := by
              refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun k hk => ?_)
              simp only [Finset.mem_Ico] at hk
              have hsub : (Finset.Ico L_cut L₂).filter (fun l => k * l ≤ N) ⊆
                  Finset.Ico (N / k_hi + 1) (N / k_lo + 1) := by
                intro l hl
                simp only [Finset.mem_filter, Finset.mem_Ico] at hl ⊢
                have hl_le : l ≤ N / k_lo := by
                  rw [Nat.le_div_iff_mul_le (by omega)]
                  calc l * k_lo = k_lo * l := mul_comm _ _
                    _ ≤ k * l := Nat.mul_le_mul_right l hk.1
                    _ ≤ N := hl.2
                have hl_ge : N / k_hi + 1 ≤ l := by dsimp only [L_cut] at hl; omega
                omega
              calc _ ≤ ∑ l ∈ (Finset.Ico L_cut L₂).filter (fun l => k * l ≤ N), (1 : ℝ) :=
                    le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun l _ => by
                      rw [norm_mul, norm_mul, norm_fDigit, mul_one]
                      calc ‖a k‖ * ‖b l‖ ≤ 1 * 1 := mul_le_mul (ha k) (hb l) (norm_nonneg _) zero_le_one
                        _ = 1 := one_mul 1)
                _ ≤ ((N / k_lo - N / k_hi : ℕ) : ℝ) := by
                      rw [Finset.sum_const, nsmul_eq_mul, mul_one]
                      have h1 := Finset.card_le_card hsub
                      rw [Nat.card_Ico] at h1
                      have h2 : N / k_lo + 1 - (N / k_hi + 1) = N / k_lo - N / k_hi := by omega
                      rw [h2] at h1; exact_mod_cast h1
        _ = (ΔK : ℝ) * ((N / k_lo - N / k_hi : ℕ) : ℝ) := by
              rw [Finset.sum_const, Nat.card_Ico, show k_hi - k_lo = ΔK by dsimp only [k_lo, k_hi]; ring_nf; omega,
                nsmul_eq_mul]

    set N_j := L_cut - L₁
    have hrect_eq : Finset.Ico k_lo k_hi = Finset.Ico k_lo (k_lo + ΔK) := by
      congr 1; dsimp only [k_lo, k_hi]; ring
    have hrect_l : Finset.Ico L₁ L_cut = Finset.Ico L₁ (L₁ + N_j) := by
      congr 1; dsimp only [N_j, L_cut]; omega
    have hrect_bd :
        ‖∑ k ∈ Finset.Ico k_lo k_hi, ∑ l ∈ Finset.Ico L₁ L_cut, a k * b l * fDigit q α (k * l)‖ ≤
        (ΔK : ℝ) * ((L₁ / T : ℕ) : ℝ) + (ΔK : ℝ) * (L₁ : ℝ) * (L₁ : ℝ) ^ (-β_rect) := by
      have hrp_nn : 0 ≤ (L₁ : ℝ) ^ (-β_rect) := Real.rpow_nonneg (Nat.cast_nonneg L₁) _
      by_cases hNj_small : N_j ≤ L₁ / T
      · have h1 : ‖∑ k ∈ Finset.Ico k_lo k_hi, ∑ l ∈ Finset.Ico L₁ L_cut, a k * b l * fDigit q α (k * l)‖ ≤
            (ΔK : ℝ) * (N_j : ℝ) := by
          rw [hrect_eq, hrect_l]
          calc _ ≤ ∑ _k ∈ Finset.Ico k_lo (k_lo + ΔK), (N_j : ℝ) := by
                  refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun k _ => ?_)
                  calc _ ≤ ∑ _l ∈ Finset.Ico L₁ (L₁ + N_j), (1 : ℝ) :=
                        le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun l _ => by
                          rw [norm_mul, norm_mul, norm_fDigit, mul_one]
                          calc ‖a k‖ * ‖b l‖ ≤ 1 * 1 := mul_le_mul (ha k) (hb l) (norm_nonneg _) zero_le_one
                            _ = 1 := one_mul 1)
                    _ = (N_j : ℝ) := by simp
            _ = (ΔK : ℝ) * (N_j : ℝ) := by simp
        have h2 : (ΔK : ℝ) * (N_j : ℝ) ≤ (ΔK : ℝ) * ((L₁ / T : ℕ) : ℝ) :=
          mul_le_mul_of_nonneg_left (by exact_mod_cast hNj_small) (Nat.cast_nonneg ΔK)
        nlinarith [mul_nonneg (mul_nonneg (Nat.cast_nonneg ΔK) (Nat.cast_nonneg L₁)) hrp_nn]
      · push Not at hNj_small
        have hNj1 : 1 ≤ N_j := Nat.succ_le_of_lt (lt_of_le_of_lt (Nat.zero_le _) hNj_small)
        have hNj_le_L1 : N_j ≤ L₁ := by dsimp only [N_j, L_cut]; omega
        have hL1Nj_le : L₁ + N_j ≤ 2 * L₁ := by omega
        have hτ_ge1 : (1 : ℝ) ≤ (T : ℝ) ^ 2 := one_le_pow₀ (by exact_mod_cast hT1)
        have hν_ge : ν₀ ≤ Nat.log q (L₁ + N_j) + 1 :=
          le_trans hν_L1 (Nat.add_le_add_right (Nat.log_mono_right (by omega)) 1)
        have hM_lb : ((L₁ + N_j : ℕ) : ℝ) ≤ 4 * ((T : ℝ) ^ 2) * (ΔK : ℝ) := by
          have hnat : L₁ + N_j ≤ 4 * T * T * ΔK := by
            calc L₁ + N_j ≤ 2 * L₁ := hL1Nj_le
              _ ≤ 2 * K₁ := Nat.mul_le_mul_left 2 hLK
              _ ≤ 2 * (2 * T * T * ΔK) := Nat.mul_le_mul_left 2 hK1_le_2T2ΔK
              _ = 4 * T * T * ΔK := by ring
          have hR : ((L₁ + N_j : ℕ) : ℝ) ≤ ((4 * T * T * ΔK : ℕ) : ℝ) := by exact_mod_cast hnat
          calc ((L₁ + N_j : ℕ) : ℝ) ≤ ((4 * T * T * ΔK : ℕ) : ℝ) := hR
            _ = 4 * ((T : ℝ) ^ 2) * (ΔK : ℝ) := by push_cast; ring
        have hN_lb : ((L₁ + N_j : ℕ) : ℝ) ≤ 4 * ((T : ℝ) ^ 2) * (N_j : ℝ) := by
          have hL1_le_2TNj : L₁ ≤ 2 * T * N_j := by
            have h1 := Nat.div_add_mod L₁ T
            have h2 : L₁ % T < T := Nat.mod_lt L₁ (by omega)
            have h3 : T * (L₁ / T) ≤ T * N_j := Nat.mul_le_mul_left T (le_of_lt hNj_small)
            have h4 : T ≤ T * N_j := Nat.le_mul_of_pos_right T hNj1
            calc L₁ = T * (L₁ / T) + L₁ % T := h1.symm
              _ ≤ T * N_j + T := Nat.add_le_add h3 (le_of_lt h2)
              _ ≤ T * N_j + T * N_j := Nat.add_le_add_left h4 _
              _ = 2 * T * N_j := by ring
          have hnat : L₁ + N_j ≤ 4 * T * T * N_j := by
            have hTge : T * N_j ≤ T * T * N_j := by
              calc T * N_j = 1 * (T * N_j) := (one_mul _).symm
                _ ≤ T * (T * N_j) := Nat.mul_le_mul_right _ hT1
                _ = T * T * N_j := by ring
            have h1 : L₁ + N_j ≤ 2 * L₁ := hL1Nj_le
            calc L₁ + N_j ≤ 2 * L₁ := h1
              _ ≤ 2 * (2 * T * N_j) := Nat.mul_le_mul_left 2 hL1_le_2TNj
              _ = 4 * (T * N_j) := by ring
              _ ≤ 4 * (T * T * N_j) := Nat.mul_le_mul_left 4 hTge
              _ = 4 * T * T * N_j := by ring
          have hR : ((L₁ + N_j : ℕ) : ℝ) ≤ ((4 * T * T * N_j : ℕ) : ℝ) := by exact_mod_cast hnat
          calc ((L₁ + N_j : ℕ) : ℝ) ≤ ((4 * T * T * N_j : ℕ) : ℝ) := hR
            _ = 4 * ((T : ℝ) ^ 2) * (N_j : ℝ) := by push_cast; ring
        have hτ_ub : ((T : ℝ) ^ 2) ≤ (q : ℝ) ^ (2 * β_rect * ((Nat.log q (L₁ + N_j) + 1 : ℕ) : ℝ)) := by
          refine le_trans hT_sq (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ q)) ?_)
          have hlog : ((Nat.log q L₁ + 1 : ℕ) : ℝ) ≤ ((Nat.log q (L₁ + N_j) + 1 : ℕ) : ℝ) := by
            exact_mod_cast Nat.add_le_add_right (Nat.log_mono_right (by omega)) 1
          exact mul_le_mul_of_nonneg_left hlog (by linarith)
        have hr := hrect k_lo ΔK L₁ N_j ((T : ℝ) ^ 2) hΔK_pos hL1 hNj1 hτ_ge1 hν_ge hM_lb hN_lb hτ_ub
        rw [hrect_eq, hrect_l]
        have hrpow_le : ((L₁ + N_j : ℕ) : ℝ) ^ (-β_rect) ≤ (L₁ : ℝ) ^ (-β_rect) := by
          rw [Real.rpow_neg (Nat.cast_nonneg _), Real.rpow_neg (Nat.cast_nonneg L₁)]
          exact inv_anti₀ (Real.rpow_pos_of_pos hL1pos β_rect)
            (Real.rpow_le_rpow (le_of_lt hL1pos) (by exact_mod_cast (by omega : L₁ ≤ L₁ + N_j)) (le_of_lt hβ_pos))
        have h1 : (ΔK : ℝ) * (N_j : ℝ) * ((L₁ + N_j : ℕ) : ℝ) ^ (-β_rect) ≤
            (ΔK : ℝ) * (L₁ : ℝ) * (L₁ : ℝ) ^ (-β_rect) :=
          mul_le_mul (mul_le_mul_of_nonneg_left (by exact_mod_cast hNj_le_L1) (Nat.cast_nonneg ΔK))
            hrpow_le (Real.rpow_nonneg (Nat.cast_nonneg _) _) (by positivity)
        have hnn : 0 ≤ (ΔK : ℝ) * ((L₁ / T : ℕ) : ℝ) := by positivity
        linarith
    exact le_trans (norm_add_le _ _) (by linarith)

  have hsum_j :
      ‖∑ j ∈ range T, ∑ k ∈ Finset.Ico (K₁ + j * ΔK) (K₁ + (j + 1) * ΔK),
        ∑ l ∈ (Finset.Ico L₁ L₂).filter (fun l => k * l ≤ N), a k * b l * fDigit q α (k * l)‖ ≤
      2 * (N : ℝ) / (T : ℝ) + (N : ℝ) * (L₁ : ℝ) ^ (-β_rect) := by
    have h1 := le_trans (norm_sum_le _ _) (Finset.sum_le_sum hj_bd)
    simp_rw [Finset.sum_add_distrib] at h1

    have htele : ∑ j ∈ range T, ((N / (K₁ + j * ΔK) - N / (K₁ + (j + 1) * ΔK) : ℕ) : ℝ) ≤ (N : ℝ) / (K₁ : ℝ) := by
      have hnat : ∀ m : ℕ, ∑ j ∈ range m, (N / (K₁ + j * ΔK) - N / (K₁ + (j + 1) * ΔK)) =
          N / K₁ - N / (K₁ + m * ΔK) := by
        intro m
        induction m with
        | zero => simp
        | succ m ih =>
          rw [Finset.sum_range_succ, ih]
          have hmono1 : N / (K₁ + (m + 1) * ΔK) ≤ N / (K₁ + m * ΔK) :=
            Nat.div_le_div_left (by nlinarith) (by omega)
          have hmono2 : N / (K₁ + m * ΔK) ≤ N / K₁ :=
            Nat.div_le_div_left (by omega) (by omega)
          omega
      have hcast : ∑ j ∈ range T, ((N / (K₁ + j * ΔK) - N / (K₁ + (j + 1) * ΔK) : ℕ) : ℝ) =
          ((N / K₁ - N / (K₁ + T * ΔK) : ℕ) : ℝ) := by
        rw [← Nat.cast_sum, hnat T]
      rw [hcast]
      have hle : N / K₁ - N / (K₁ + T * ΔK) ≤ N / K₁ := Nat.sub_le _ _
      calc ((N / K₁ - N / (K₁ + T * ΔK) : ℕ) : ℝ)
          ≤ ((N / K₁ : ℕ) : ℝ) := by exact_mod_cast hle
        _ ≤ (N : ℝ) / (K₁ : ℝ) := by
            rw [le_div_iff₀ (by exact_mod_cast (by omega : 0 < K₁) : (0 : ℝ) < (K₁ : ℝ))]
            exact_mod_cast (by rw [mul_comm]; exact Nat.mul_div_le N K₁)
    have hterm1 :
        ∑ j ∈ range T, (ΔK : ℝ) * ((N / (K₁ + j * ΔK) - N / (K₁ + (j + 1) * ΔK) : ℕ) : ℝ) ≤
        (N : ℝ) / (T : ℝ) := by
      rw [← Finset.mul_sum]
      calc (ΔK : ℝ) * ∑ j ∈ range T, ((N / (K₁ + j * ΔK) - N / (K₁ + (j + 1) * ΔK) : ℕ) : ℝ)
          ≤ (ΔK : ℝ) * ((N : ℝ) / (K₁ : ℝ)) := mul_le_mul_of_nonneg_left htele (Nat.cast_nonneg ΔK)
        _ ≤ (N : ℝ) / (T : ℝ) := by
            have hK1pos : (0 : ℝ) < (K₁ : ℝ) := by exact_mod_cast (by omega : 0 < K₁)
            rw [show (ΔK : ℝ) * ((N : ℝ) / (K₁ : ℝ)) = (ΔK : ℝ) * (N : ℝ) / (K₁ : ℝ) by ring,
              div_le_div_iff₀ hK1pos hTpos]
            have hnat : ΔK * T ≤ K₁ := le_trans (by rw [mul_comm]; exact hTΔK_le) hK_le
            have hR : (ΔK : ℝ) * (T : ℝ) ≤ (K₁ : ℝ) := by exact_mod_cast hnat
            nlinarith
    have hterm2 : ∑ _j ∈ range T, (ΔK : ℝ) * ((L₁ / T : ℕ) : ℝ) ≤ (N : ℝ) / (T : ℝ) := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, le_div_iff₀ hTpos]
      have hnat : T * ΔK * (L₁ / T) * T ≤ N := by
        calc T * ΔK * (L₁ / T) * T = (T * ΔK) * (T * (L₁ / T)) := by ring
          _ ≤ K₁ * L₁ := Nat.mul_le_mul (le_trans hTΔK_le hK_le) (Nat.mul_div_le L₁ T)
          _ ≤ N := hgtN
      have hR : ((T * ΔK * (L₁ / T) * T : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast hnat
      push_cast at hR; linarith
    have hterm3 : ∑ _j ∈ range T, (ΔK : ℝ) * (L₁ : ℝ) * (L₁ : ℝ) ^ (-β_rect) ≤ (N : ℝ) * (L₁ : ℝ) ^ (-β_rect) := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      have hnat : T * ΔK * L₁ ≤ N := by
        calc T * ΔK * L₁ ≤ K₁ * L₁ := Nat.mul_le_mul_right L₁ (le_trans hTΔK_le hK_le)
          _ ≤ N := hgtN
      have hR : (T : ℝ) * ((ΔK : ℝ) * (L₁ : ℝ)) ≤ (N : ℝ) := by
        have : ((T * ΔK * L₁ : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast hnat
        push_cast at this; linarith
      have hrp_nn : 0 ≤ (L₁ : ℝ) ^ (-β_rect) := Real.rpow_nonneg (Nat.cast_nonneg L₁) _
      calc (T : ℝ) * ((ΔK : ℝ) * (L₁ : ℝ) * (L₁ : ℝ) ^ (-β_rect))
          = ((T : ℝ) * ((ΔK : ℝ) * (L₁ : ℝ))) * (L₁ : ℝ) ^ (-β_rect) := by ring
        _ ≤ (N : ℝ) * (L₁ : ℝ) ^ (-β_rect) := mul_le_mul_of_nonneg_right hR hrp_nn
    have h2NT : (N : ℝ) / (T : ℝ) + (N : ℝ) / (T : ℝ) = 2 * (N : ℝ) / (T : ℝ) := by ring
    linarith only [h1, hterm1, hterm2, hterm3, h2NT]
  rw [hsplit_k]
  have htri := norm_add_le
    (∑ j ∈ range T, ∑ k ∈ Finset.Ico (K₁ + j * ΔK) (K₁ + (j + 1) * ΔK),
      ∑ l ∈ (Finset.Ico L₁ L₂).filter (fun l => k * l ≤ N), a k * b l * fDigit q α (k * l))
    (∑ k ∈ Finset.Ico (K₁ + T * ΔK) K₂,
      ∑ l ∈ (Finset.Ico L₁ L₂).filter (fun l => k * l ≤ N), a k * b l * fDigit q α (k * l))
  have h24 : 2 * (N : ℝ) / (T : ℝ) ≤ 4 * (N : ℝ) / (T : ℝ) := by
    have : 0 ≤ (N : ℝ) / (T : ℝ) := by positivity
    have h1 : 2 * (N : ℝ) / (T : ℝ) = 2 * ((N : ℝ) / (T : ℝ)) := by ring
    have h2 : 4 * (N : ℝ) / (T : ℝ) = 4 * ((N : ℝ) / (T : ℝ)) := by ring
    linarith
  linarith only [htri, hsum_j, hrem_bd, h24, hterm_nn2, hterm_nn3]

end
end UniformTM
