import Mathlib
import Conjectures.Goldbach.ThueMorseUniformMangoldtTwist.Rect
import Conjectures.Goldbach.ThueMorseUniformMangoldtTwist.Box

/- Adapted from MauduitRivat2010SumOfDigitsPrimesGelfond in goldbach-proofs,
   Apache-2.0, revision c16c29f20. Uniform linear twist and explicit binary rates. -/
open scoped BigOperators
open Finset
namespace UniformTM
noncomputable section

theorem type2_hyperbola_bound {q : ℕ} (hq : 2 ≤ q) (hq2 : q = 2)
    {θ₀ : ℝ} (hθ₀_pos : 0 < θ₀) (hθ₀_le : θ₀ ≤ 1 / 4) :
    ∃ (σ₂ : ℝ) (N₀ : ℕ), σ₂ = (1/320) * θ₀ * 9 / 10 ∧ 0 < σ₂ ∧ σ₂ ≤ 1 / 64 ∧
      ∀ (α : ℝ) (a b : ℕ → ℂ), (∀ k, ‖a k‖ ≤ 1) → (∀ l, ‖b l‖ ≤ 1) →
      ∀ (N U V : ℕ), N₀ ≤ N →
        (N : ℝ) ^ θ₀ / 2 ≤ (U : ℝ) → (N : ℝ) ^ θ₀ / 2 ≤ (V : ℝ) →
        1 ≤ U → 1 ≤ V → U * V ≤ N →
        ‖∑ k ∈ Finset.Ioc U (N / V), a k * ∑ l ∈ Finset.Ioc V (N / k), b l * fDigit q α (k * l)‖ ≤
          (N : ℝ) ^ (1 - σ₂) := by

  rcases type2_rect_power_saving hq hq2 with ⟨β_rect, ν₀, hβeq, hβ_pos, hβ_le, hrect⟩
  set σ₂ : ℝ := β_rect * θ₀ * 9 / 10
  have hσ₂_pos : 0 < σ₂ := by positivity
  have hσ₂_le : σ₂ ≤ 1 / 64 := by dsimp only [σ₂]; rw [hβeq]; linarith only [hθ₀_le]

  have h2ge2 : (2 : ℕ) ≤ 2 := le_rfl
  rcases exists_rpow_ge h2ge2 (2 * ((q ^ ν₀ : ℕ) : ℝ)) θ₀ hθ₀_pos with ⟨m₁, hm₁⟩
  rcases exists_rpow_ge h2ge2 (4 : ℝ) (β_rect * θ₀ * 19 / 20) (by positivity) with ⟨m₂, hm₂⟩
  rcases exists_rpow_ge h2ge2 (4 : ℝ) (β_rect * θ₀ / 10) (by positivity) with ⟨m₃, hm₃⟩
  rcases exists_poly_mul_rpow_le h2ge2 (30 : ℝ) (σ₂ / 18) (by positivity) 2 with ⟨m₄, hm₄⟩
  set m₀ : ℕ := max 4 (max m₁ (max m₂ (max m₃ m₄)))
  refine ⟨σ₂, 2 ^ m₀, by rw [← hβeq], hσ₂_pos, hσ₂_le, ?_⟩
  intro α a b ha hb N U V hN_ge hU_lb hV_lb hU1 hV1 hUVN
  have hN1 : 1 ≤ N := le_trans (Nat.one_le_pow m₀ 2 (by norm_num)) hN_ge
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  have hNnn : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
  have hNge1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
  set J := Nat.log 2 N
  have hJ_ge_m0 : m₀ ≤ J := by
    have h1 : Nat.log 2 (2 ^ m₀) ≤ Nat.log 2 N := Nat.log_mono_right hN_ge
    rwa [Nat.log_pow (by norm_num) m₀] at h1
  have h2J_le_N : ((2 ^ J : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast Nat.pow_log_le_self 2 (by omega)
  have h2J_rpow : (2 : ℝ) ^ (J : ℝ) ≤ (N : ℝ) := by rw [Real.rpow_natCast]; exact_mod_cast Nat.pow_log_le_self 2 (by omega)
  have hN_rpow_ge : ∀ c : ℝ, 0 ≤ c → (2 : ℝ) ^ (c * (J : ℝ)) ≤ (N : ℝ) ^ c := by
    intro c hc
    calc (2 : ℝ) ^ (c * (J : ℝ)) = ((2 : ℝ) ^ (J : ℝ)) ^ c := by
          rw [← Real.rpow_mul (by norm_num)]; congr 1; ring
      _ ≤ (N : ℝ) ^ c := Real.rpow_le_rpow (by positivity) h2J_rpow hc

  set T : ℕ := Nat.floor ((N : ℝ) ^ (19 / 18 * σ₂))
  have hN2s_ge4 : (4 : ℝ) ≤ (N : ℝ) ^ (19 / 18 * σ₂) := by
    have h1 : (4 : ℝ) ≤ (2 : ℝ) ^ ((β_rect * θ₀ * 19 / 20) * (J : ℝ)) :=
      hm₂ J (le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hJ_ge_m0)
    have h2 : β_rect * θ₀ * 19 / 20 = 19 / 18 * σ₂ := by dsimp only [σ₂]; ring
    rw [h2] at h1
    exact le_trans h1 (hN_rpow_ge (19 / 18 * σ₂) (by positivity))
  have hT_ge2 : 2 ≤ T := by
    have : (2 : ℝ) ≤ (N : ℝ) ^ (19 / 18 * σ₂) := by linarith
    exact Nat.le_floor this
  have hT1 : 1 ≤ T := by omega
  have hT_le : (T : ℝ) ≤ (N : ℝ) ^ (19 / 18 * σ₂) := Nat.floor_le (by positivity)
  have hT_ge : (N : ℝ) ^ (19 / 18 * σ₂) / 2 ≤ (T : ℝ) := by
    have h1 : (N : ℝ) ^ (19 / 18 * σ₂) - 1 < (T : ℝ) := Nat.sub_one_lt_floor _
    linarith

  have hrew :
      ∑ k ∈ Finset.Ioc U (N / V), a k * ∑ l ∈ Finset.Ioc V (N / k), b l * fDigit q α (k * l) =
      ∑ k ∈ Finset.Ico (U + 1) (N / V + 1),
        ∑ l ∈ (Finset.Ico (V + 1) (N / U + 1)).filter (fun l => k * l ≤ N),
          a k * b l * fDigit q α (k * l) := by
    have hI1 : Finset.Ioc U (N / V) = Finset.Ico (U + 1) (N / V + 1) := by
      ext k; simp only [Finset.mem_Ioc, Finset.mem_Ico]; omega
    rw [hI1]
    refine Finset.sum_congr rfl fun k hk => ?_
    simp only [Finset.mem_Ico] at hk
    rw [Finset.mul_sum]
    refine Finset.sum_congr ?_ (fun _ _ => by ring)
    ext l; simp only [Finset.mem_Ioc, Finset.mem_filter, Finset.mem_Ico]
    constructor
    · rintro ⟨hlV, hlk⟩
      have hkl : k * l ≤ N := by
        calc k * l ≤ k * (N / k) := Nat.mul_le_mul_left k hlk
          _ ≤ N := Nat.mul_div_le N k
      have hlU : l ≤ N / U := le_trans hlk (Nat.div_le_div_left (by omega) (by omega))
      omega
    · rintro ⟨⟨hlV, _⟩, hkl⟩
      have hlk : l ≤ N / k := (Nat.le_div_iff_mul_le (by omega)).mpr (by rw [mul_comm]; exact hkl)
      omega
  rw [hrew]

  have hdyad_part : ∀ (A B : ℕ) (g : ℕ → ℂ), 1 ≤ A → B ≤ N + 1 →
      ∑ x ∈ Finset.Ico A B, g x =
      ∑ i ∈ range (J + 1), ∑ x ∈ Finset.Ico (max A (2 ^ i)) (min B (2 ^ (i + 1))), g x := by
    intro A B g hA hB
    rw [← Finset.sum_biUnion]
    · refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext x; simp only [Finset.mem_Ico, Finset.mem_biUnion, Finset.mem_range]
      constructor
      · intro hx
        refine ⟨Nat.log 2 x, ?_, ?_, ?_⟩
        · have : Nat.log 2 x ≤ Nat.log 2 N := Nat.log_mono_right (by omega)
          omega
        · exact max_le hx.1 (Nat.pow_log_le_self 2 (by omega))
        · exact lt_min hx.2 (Nat.lt_pow_succ_log_self (by norm_num) x)
      · rintro ⟨i, _, hx1, hx2⟩
        exact ⟨le_trans (le_max_left _ _) hx1, lt_of_lt_of_le hx2 (min_le_left _ _)⟩
    · intro i₁ _ i₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      simp only [Finset.mem_Ico] at hx1 hx2
      have h1 : 2 ^ i₁ ≤ x ∧ x < 2 ^ (i₁ + 1) :=
        ⟨le_trans (le_max_right _ _) hx1.1, lt_of_lt_of_le hx1.2 (min_le_right _ _)⟩
      have h2 : 2 ^ i₂ ≤ x ∧ x < 2 ^ (i₂ + 1) :=
        ⟨le_trans (le_max_right _ _) hx2.1, lt_of_lt_of_le hx2.2 (min_le_right _ _)⟩
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have : 2 ^ (i₁ + 1) ≤ 2 ^ i₂ := Nat.pow_le_pow_right (by norm_num) hlt
        omega
      · have : 2 ^ (i₂ + 1) ≤ 2 ^ i₁ := Nat.pow_le_pow_right (by norm_num) hgt
        omega
  have hbox_decomp :
      ∑ k ∈ Finset.Ico (U + 1) (N / V + 1),
        ∑ l ∈ (Finset.Ico (V + 1) (N / U + 1)).filter (fun l => k * l ≤ N), a k * b l * fDigit q α (k * l) =
      ∑ i ∈ range (J + 1), ∑ j ∈ range (J + 1),
        ∑ k ∈ Finset.Ico (max (U + 1) (2 ^ i)) (min (N / V + 1) (2 ^ (i + 1))),
          ∑ l ∈ (Finset.Ico (max (V + 1) (2 ^ j)) (min (N / U + 1) (2 ^ (j + 1)))).filter (fun l => k * l ≤ N),
            a k * b l * fDigit q α (k * l) := by
    rw [hdyad_part (U + 1) (N / V + 1) _ (by omega) (by have := Nat.div_le_self N V; omega)]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hinner : ∀ k,
        ∑ l ∈ (Finset.Ico (V + 1) (N / U + 1)).filter (fun l => k * l ≤ N), a k * b l * fDigit q α (k * l) =
        ∑ j ∈ range (J + 1),
          ∑ l ∈ (Finset.Ico (max (V + 1) (2 ^ j)) (min (N / U + 1) (2 ^ (j + 1)))).filter (fun l => k * l ≤ N),
            a k * b l * fDigit q α (k * l) := by
      intro k
      rw [Finset.sum_filter,
        hdyad_part (V + 1) (N / U + 1) _ (by omega) (by have := Nat.div_le_self N U; omega)]
      exact Finset.sum_congr rfl fun j _ => (Finset.sum_filter _ _).symm
    simp_rw [hinner]
    exact Finset.sum_comm
  rw [hbox_decomp]

  have hM_good : ∀ M : ℕ, (N : ℝ) ^ θ₀ / 2 ≤ (M : ℝ) →
      ν₀ ≤ Nat.log q M + 1 ∧ ((T : ℝ) ^ 2) ≤ (q : ℝ) ^ (2 * β_rect * ((Nat.log q M + 1 : ℕ) : ℝ)) := by
    intro M hM_lb
    have hM_ge_qnu : q ^ ν₀ ≤ M := by
      have h1 : 2 * ((q ^ ν₀ : ℕ) : ℝ) ≤ (2 : ℝ) ^ (θ₀ * (J : ℝ)) :=
        hm₁ J (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hJ_ge_m0)
      have h2 : 2 * ((q ^ ν₀ : ℕ) : ℝ) ≤ (N : ℝ) ^ θ₀ := le_trans h1 (hN_rpow_ge θ₀ (le_of_lt hθ₀_pos))
      have h3 : ((q ^ ν₀ : ℕ) : ℝ) ≤ (M : ℝ) := by linarith
      exact_mod_cast h3
    constructor
    · have h1 : Nat.log q (q ^ ν₀) ≤ Nat.log q M := Nat.log_mono_right hM_ge_qnu
      rw [Nat.log_pow (by omega) ν₀] at h1; omega
    · have hM_lt : (M : ℝ) ≤ (q : ℝ) ^ ((Nat.log q M + 1 : ℕ) : ℝ) := by
        rw [Real.rpow_natCast]; exact_mod_cast le_of_lt (Nat.lt_pow_succ_log_self (by omega) M)
      have hTsq_le : (T : ℝ) ^ 2 ≤ (N : ℝ) ^ (19 / 9 * σ₂) := by
        have hsq := pow_le_pow_left₀ (Nat.cast_nonneg T) hT_le 2
        have hr : ((N : ℝ) ^ (19 / 18 * σ₂)) ^ 2 = (N : ℝ) ^ (19 / 9 * σ₂) := by
          rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hNnn]; congr 1; push_cast; ring
        rwa [hr] at hsq
      have h4le : (4 : ℝ) ≤ (N : ℝ) ^ (β_rect * θ₀ / 10) :=
        le_trans (hm₃ J (le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _)
          (le_trans (le_max_right _ _) (le_max_right _ _)))) hJ_ge_m0)) (hN_rpow_ge _ (by positivity))
      have hN4s_le : (N : ℝ) ^ (19 / 9 * σ₂) ≤ ((N : ℝ) ^ θ₀ / 2) ^ (2 * β_rect) := by
        have h2pow : (2 : ℝ) ^ (2 * β_rect) ≤ (4 : ℝ) := by
          have : (2 : ℝ) ^ (2 * β_rect) ≤ (2 : ℝ) ^ (2 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
          norm_num at this; exact this
        rw [Real.div_rpow (by positivity) (by norm_num), ← Real.rpow_mul hNnn, le_div_iff₀ (by positivity)]
        calc (N : ℝ) ^ (19 / 9 * σ₂) * (2 : ℝ) ^ (2 * β_rect)
            ≤ (N : ℝ) ^ (19 / 9 * σ₂) * (N : ℝ) ^ (β_rect * θ₀ / 10) :=
              mul_le_mul_of_nonneg_left (le_trans h2pow h4le) (by positivity)
          _ = (N : ℝ) ^ (19 / 9 * σ₂ + β_rect * θ₀ / 10) := (Real.rpow_add hNpos _ _).symm
          _ ≤ (N : ℝ) ^ (θ₀ * (2 * β_rect)) :=
              Real.rpow_le_rpow_of_exponent_le hNge1 (by dsimp only [σ₂]; exact le_of_eq (by ring))
      calc (T : ℝ) ^ 2 ≤ ((N : ℝ) ^ θ₀ / 2) ^ (2 * β_rect) := le_trans hTsq_le hN4s_le
        _ ≤ (M : ℝ) ^ (2 * β_rect) := Real.rpow_le_rpow (by positivity) hM_lb (by positivity)
        _ ≤ ((q : ℝ) ^ ((Nat.log q M + 1 : ℕ) : ℝ)) ^ (2 * β_rect) :=
            Real.rpow_le_rpow (Nat.cast_nonneg M) hM_lt (by positivity)
        _ = (q : ℝ) ^ (2 * β_rect * ((Nat.log q M + 1 : ℕ) : ℝ)) := by
            rw [← Real.rpow_mul (Nat.cast_nonneg q)]; congr 1; ring

  have hbox_bd : ∀ i ∈ range (J + 1), ∀ j ∈ range (J + 1),
      ‖∑ k ∈ Finset.Ico (max (U + 1) (2 ^ i)) (min (N / V + 1) (2 ^ (i + 1))),
        ∑ l ∈ (Finset.Ico (max (V + 1) (2 ^ j)) (min (N / U + 1) (2 ^ (j + 1)))).filter (fun l => k * l ≤ N),
          a k * b l * fDigit q α (k * l)‖ ≤
      30 * (N : ℝ) ^ (1 - 19 / 18 * σ₂) := by
    intro i _ j _
    set K₁ := max (U + 1) (2 ^ i)
    set K₂ := min (N / V + 1) (2 ^ (i + 1))
    set L₁ := max (V + 1) (2 ^ j)
    set L₂ := min (N / U + 1) (2 ^ (j + 1))
    have hK1_lb : (N : ℝ) ^ θ₀ / 2 ≤ (K₁ : ℝ) :=
      le_trans hU_lb (by exact_mod_cast (by omega : U ≤ K₁))
    have hL1_lb : (N : ℝ) ^ θ₀ / 2 ≤ (L₁ : ℝ) :=
      le_trans hV_lb (by exact_mod_cast (by omega : V ≤ L₁))
    have hK2_le : K₂ ≤ 2 * K₁ := by
      have : 2 ^ (i + 1) = 2 * 2 ^ i := by rw [pow_succ, mul_comm]
      have : K₂ ≤ 2 ^ (i + 1) := min_le_right _ _
      have : 2 ^ i ≤ K₁ := le_max_right _ _
      omega
    have hL2_le : L₂ ≤ 2 * L₁ := by
      have : 2 ^ (j + 1) = 2 * 2 ^ j := by rw [pow_succ, mul_comm]
      have : L₂ ≤ 2 ^ (j + 1) := min_le_right _ _
      have : 2 ^ j ≤ L₁ := le_max_right _ _
      omega

    have hcomb_M : ∀ M : ℕ, (N : ℝ) ^ θ₀ / 2 ≤ (M : ℝ) →
        4 * (N : ℝ) / (T : ℝ) + 4 * (T : ℝ) * Real.sqrt (N : ℝ) +
        4 * (T : ℝ) * ((N : ℝ) / (M : ℝ)) + (N : ℝ) * (M : ℝ) ^ (-β_rect) ≤
        30 * (N : ℝ) ^ (1 - 19 / 18 * σ₂) := by
      intro M hM_lb
      have hMpos : (0 : ℝ) < (M : ℝ) := lt_of_lt_of_le (by positivity) hM_lb
      have ht1 : 4 * (N : ℝ) / (T : ℝ) ≤ 8 * (N : ℝ) ^ (1 - 19 / 18 * σ₂) := by
        have h1 : 4 * (N : ℝ) / (T : ℝ) ≤ 8 * (N : ℝ) / (N : ℝ) ^ (19 / 18 * σ₂) := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith only [hT_ge, hNpos]
        have h2 : 8 * (N : ℝ) / (N : ℝ) ^ (19 / 18 * σ₂) = 8 * (N : ℝ) ^ (1 - 19 / 18 * σ₂) := by
          rw [sub_eq_add_neg, Real.rpow_add hNpos, Real.rpow_one, Real.rpow_neg hNnn, div_eq_mul_inv]; ring
        exact h1.trans_eq h2
      have ht2 : 4 * (T : ℝ) * Real.sqrt (N : ℝ) ≤ 4 * (N : ℝ) ^ (1 - 19 / 18 * σ₂) := by
        rw [Real.sqrt_eq_rpow]
        calc 4 * (T : ℝ) * (N : ℝ) ^ ((1 : ℝ) / 2)
            ≤ 4 * (N : ℝ) ^ (19 / 18 * σ₂) * (N : ℝ) ^ ((1 : ℝ) / 2) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hT_le (by norm_num)) (by positivity)
          _ = 4 * (N : ℝ) ^ (19 / 18 * σ₂ + 1 / 2) := by rw [mul_assoc, ← Real.rpow_add hNpos]
          _ ≤ 4 * (N : ℝ) ^ (1 - 19 / 18 * σ₂) :=
              mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hNge1 (by linarith only [hσ₂_le])) (by norm_num)
      have ht3 : 4 * (T : ℝ) * ((N : ℝ) / (M : ℝ)) ≤ 8 * (N : ℝ) ^ (1 - 19 / 18 * σ₂) := by
        have hinv : (N : ℝ) / (M : ℝ) ≤ 2 * (N : ℝ) ^ (1 - θ₀) := by
          rw [div_le_iff₀ hMpos]
          have h1 : (N : ℝ) = 2 * (N : ℝ) ^ (1 - θ₀) * ((N : ℝ) ^ θ₀ / 2) := by
            rw [show 2 * (N : ℝ) ^ (1 - θ₀) * ((N : ℝ) ^ θ₀ / 2) = (N : ℝ) ^ (1 - θ₀) * (N : ℝ) ^ θ₀ by ring,
              ← Real.rpow_add hNpos, sub_add_cancel, Real.rpow_one]
          conv_lhs => rw [h1]
          exact mul_le_mul_of_nonneg_left hM_lb (by positivity)
        calc 4 * (T : ℝ) * ((N : ℝ) / (M : ℝ))
            ≤ 4 * (N : ℝ) ^ (19 / 18 * σ₂) * (2 * (N : ℝ) ^ (1 - θ₀)) :=
              mul_le_mul (mul_le_mul_of_nonneg_left hT_le (by norm_num)) hinv (by positivity) (by positivity)
          _ = 8 * (N : ℝ) ^ (19 / 18 * σ₂ + (1 - θ₀)) := by
              rw [show 4 * (N : ℝ) ^ (19 / 18 * σ₂) * (2 * (N : ℝ) ^ (1 - θ₀)) =
                8 * ((N : ℝ) ^ (19 / 18 * σ₂) * (N : ℝ) ^ (1 - θ₀)) by ring, ← Real.rpow_add hNpos]
          _ ≤ 8 * (N : ℝ) ^ (1 - 19 / 18 * σ₂) := by
              refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hNge1 ?_) (by norm_num)
              dsimp only [σ₂]; rw [hβeq]; linarith only [hθ₀_pos]
      have ht4 : (N : ℝ) * (M : ℝ) ^ (-β_rect) ≤ 2 * (N : ℝ) ^ (1 - 19 / 18 * σ₂) := by
        have hbase_pos : 0 < (N : ℝ) ^ θ₀ / 2 := by positivity
        have h1 : (M : ℝ) ^ (-β_rect) ≤ ((N : ℝ) ^ θ₀ / 2) ^ (-β_rect) := by
          rw [Real.rpow_neg (Nat.cast_nonneg M), Real.rpow_neg (le_of_lt hbase_pos)]
          exact inv_anti₀ (Real.rpow_pos_of_pos hbase_pos β_rect)
            (Real.rpow_le_rpow (le_of_lt hbase_pos) hM_lb (le_of_lt hβ_pos))
        have h2 : ((N : ℝ) ^ θ₀ / 2) ^ (-β_rect) = (2 : ℝ) ^ β_rect * (N : ℝ) ^ (-(β_rect * θ₀)) := by
          rw [Real.rpow_neg (le_of_lt hbase_pos), Real.div_rpow (by positivity) (by norm_num),
            inv_div, div_eq_mul_inv, ← Real.rpow_mul hNnn, ← Real.rpow_neg hNnn]; ring_nf
        have h2le : (2 : ℝ) ^ β_rect ≤ 2 := by
          calc (2 : ℝ) ^ β_rect ≤ (2 : ℝ) ^ (1 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
            _ = 2 := Real.rpow_one 2
        calc (N : ℝ) * (M : ℝ) ^ (-β_rect)
            ≤ (N : ℝ) * ((2 : ℝ) ^ β_rect * (N : ℝ) ^ (-(β_rect * θ₀))) :=
              mul_le_mul_of_nonneg_left (by linarith) hNnn
          _ ≤ (N : ℝ) * (2 * (N : ℝ) ^ (-(β_rect * θ₀))) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h2le (by positivity)) hNnn
          _ = 2 * (N : ℝ) ^ (1 - β_rect * θ₀) := by
              rw [show (N : ℝ) * (2 * (N : ℝ) ^ (-(β_rect * θ₀))) =
                2 * ((N : ℝ) ^ (1 : ℝ) * (N : ℝ) ^ (-(β_rect * θ₀))) by rw [Real.rpow_one]; ring,
                ← Real.rpow_add hNpos, sub_eq_add_neg]
          _ ≤ 2 * (N : ℝ) ^ (1 - 19 / 18 * σ₂) := by
              refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hNge1 ?_) (by norm_num)
              dsimp only [σ₂]; rw [hβeq]; linarith only [hθ₀_pos]
      have hnn : 0 ≤ (N : ℝ) ^ (1 - 19 / 18 * σ₂) := by positivity
      linarith only [ht1, ht2, ht3, ht4, hnn]
    by_cases hLK : L₁ ≤ K₁
    · rcases hM_good L₁ hL1_lb with ⟨hν, hTs⟩
      exact le_trans (type2_dyadic_box_ordered hq α a b ha hb hβ_pos (hrect α a b ha hb)
        hN1 (by omega) hLK hK2_le hL2_le hT1 hν hTs) (hcomb_M L₁ hL1_lb)
    · push Not at hLK
      have hswap :
          ∑ k ∈ Finset.Ico K₁ K₂, ∑ l ∈ (Finset.Ico L₁ L₂).filter (fun l => k * l ≤ N),
            a k * b l * fDigit q α (k * l) =
          ∑ l ∈ Finset.Ico L₁ L₂, ∑ k ∈ (Finset.Ico K₁ K₂).filter (fun k => l * k ≤ N),
            b l * a k * fDigit q α (l * k) := by
        simp_rw [Finset.sum_filter]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun k _ => ?_
        rw [mul_comm k l]; split_ifs <;> ring
      rw [hswap]
      rcases hM_good K₁ hK1_lb with ⟨hν, hTs⟩
      exact le_trans (type2_dyadic_box_ordered hq α b a hb ha hβ_pos (hrect α b a hb ha)
        hN1 (by omega) (le_of_lt hLK) hL2_le hK2_le hT1 hν hTs) (hcomb_M K₁ hK1_lb)

  calc ‖∑ i ∈ range (J + 1), ∑ j ∈ range (J + 1),
          ∑ k ∈ Finset.Ico (max (U + 1) (2 ^ i)) (min (N / V + 1) (2 ^ (i + 1))),
            ∑ l ∈ (Finset.Ico (max (V + 1) (2 ^ j)) (min (N / U + 1) (2 ^ (j + 1)))).filter (fun l => k * l ≤ N),
              a k * b l * fDigit q α (k * l)‖
      ≤ ∑ i ∈ range (J + 1), ∑ j ∈ range (J + 1),
          ‖∑ k ∈ Finset.Ico (max (U + 1) (2 ^ i)) (min (N / V + 1) (2 ^ (i + 1))),
            ∑ l ∈ (Finset.Ico (max (V + 1) (2 ^ j)) (min (N / U + 1) (2 ^ (j + 1)))).filter (fun l => k * l ≤ N),
              a k * b l * fDigit q α (k * l)‖ :=
        le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun _ _ => norm_sum_le _ _)
    _ ≤ ∑ _i ∈ range (J + 1), ∑ _j ∈ range (J + 1), (30 * (N : ℝ) ^ (1 - 19 / 18 * σ₂)) :=
        Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun j hj => hbox_bd i hi j hj
    _ = (30 * ((J + 1 : ℕ) : ℝ) ^ 2 * (N : ℝ) ^ (-(σ₂ / 18))) * (N : ℝ) ^ (1 - σ₂) := by
        simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        have hsplit : (N : ℝ) ^ (1 - 19 / 18 * σ₂) = (N : ℝ) ^ (-(σ₂ / 18)) * (N : ℝ) ^ (1 - σ₂) := by
          rw [← Real.rpow_add hNpos]; congr 1; ring
        rw [hsplit]; ring
    _ ≤ 1 * (N : ℝ) ^ (1 - σ₂) := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        have hNneg : (N : ℝ) ^ (-(σ₂ / 18)) ≤ (2 : ℝ) ^ (-(σ₂ / 18) * (J : ℝ)) := by
          rw [Real.rpow_neg hNnn, neg_mul, Real.rpow_neg (by norm_num)]
          exact inv_anti₀ (by positivity) (hN_rpow_ge (σ₂ / 18) (by positivity))
        have hpoly := hm₄ J (le_trans (le_trans (le_max_right _ _)
          (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))) hJ_ge_m0)
        calc 30 * ((J + 1 : ℕ) : ℝ) ^ 2 * (N : ℝ) ^ (-(σ₂ / 18))
            ≤ 30 * ((J + 1 : ℕ) : ℝ) ^ 2 * (2 : ℝ) ^ (-(σ₂ / 18) * (J : ℝ)) :=
              mul_le_mul_of_nonneg_left hNneg (by positivity)
          _ ≤ 1 / 6 := hpoly
          _ ≤ 1 := by norm_num
    _ = (N : ℝ) ^ (1 - σ₂) := one_mul _

end
end UniformTM
