import Mathlib
import Conjectures.Goldbach.ThueMorseUniformMangoldtTwist.Cosets
import Conjectures.Goldbach.ThueMorseUniformMangoldtTwist.Raw

/- Adapted from MauduitRivat2010SumOfDigitsPrimesGelfond in goldbach-proofs,
   Apache-2.0, revision c16c29f20. Uniform linear twist and explicit binary rates. -/
open scoped BigOperators
open Finset
namespace UniformTM
noncomputable section

set_option maxHeartbeats 800000 in
theorem type2_rect_power_saving {q : ℕ} (hq : 2 ≤ q) (hq2 : q = 2) :
    ∃ (β_rect : ℝ) (ν₀ : ℕ), β_rect = 1 / 320 ∧ 0 < β_rect ∧ β_rect ≤ 1 / 128 ∧
      ∀ (α : ℝ) (a b : ℕ → ℂ), (∀ m, ‖a m‖ ≤ 1) → (∀ n, ‖b n‖ ≤ 1) →
      ∀ (M₁ M N₁ N : ℕ) (τ : ℝ),
        1 ≤ M → 1 ≤ N₁ → 1 ≤ N → 1 ≤ τ →
        ν₀ ≤ Nat.log q (N₁ + N) + 1 →
        ((N₁ + N : ℕ) : ℝ) ≤ 4 * τ * (M : ℝ) →
        ((N₁ + N : ℕ) : ℝ) ≤ 4 * τ * (N : ℝ) →
        τ ≤ (q : ℝ) ^ (2 * β_rect * ((Nat.log q (N₁ + N) + 1 : ℕ) : ℝ)) →
        ‖∑ m ∈ Finset.Ico M₁ (M₁ + M), ∑ n ∈ Finset.Ico N₁ (N₁ + N),
            a m * b n * fDigit q α (m * n)‖ ≤
          (M : ℝ) * (N : ℝ) * ((N₁ + N : ℕ) : ℝ) ^ (-β_rect) := by

  set δ₁ : ℝ := 1 / 6
  set η₂ : ℝ := 1 / 6
  let C₂ : ℝ := 2
  have hδ₁_pos : 0 < δ₁ := by norm_num [δ₁]
  have hη₂_pos : 0 < η₂ := by norm_num [η₂]
  have hC₂_pos : 0 < C₂ := by norm_num [C₂]
  set β : ℝ := 1 / 40
  have hβ_pos : 0 < β := by norm_num [β]
  have hβ_le16 : β ≤ 1 / 16 := by norm_num [β]
  have hβ_le_d : 6 * β ≤ δ₁ := by norm_num [β, δ₁]
  have hβ_le_de : 6 * β ≤ η₂ := by norm_num [β, η₂]
  set β_rect : ℝ := β / 8
  have hβr_pos : 0 < β_rect := by dsimp only [β_rect]; linarith
  have hβr_le : β_rect ≤ 1 / 128 := by dsimp only [β_rect]; linarith
  have hqR_ge1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (by omega : 1 ≤ q)
  have hqR_pos : (0 : ℝ) < (q : ℝ) := by positivity
  set A_tot : ℝ :=
    2 * (q : ℝ) + 1536 * (q : ℝ) + 24576 * (q : ℝ) ^ 3 * (2 * (q : ℝ) + 3) ^ 2 +
    160 * (q : ℝ) ^ 4 * (2 * (q : ℝ) + 3) + 40 * (q : ℝ) ^ 3 +
    1600 * (q : ℝ) ^ 2 * (2 * (q : ℝ) + 1) ^ (q + 1) * (2 * (q : ℝ) + 3) * (4 * C₂)
  rcases exists_rpow_ge hq (12 * (q : ℝ)) β hβ_pos with ⟨ν_H, hν_H⟩
  rcases exists_rpow_ge hq (4 * (q : ℝ)) (1 / 2) (by norm_num) with ⟨ν_M, hν_M⟩
  rcases exists_poly_mul_rpow_le hq A_tot (β / 4) (by linarith only [hβ_pos]) (q + 2) with ⟨ν_poly, hν_poly⟩
  set ν_base : ℕ := Nat.ceil (4 / β) + 4
  set ν₀ : ℕ := max ν_base (max ν_H (max ν_M ν_poly))
  refine ⟨β_rect, ν₀, by norm_num [β_rect, β], hβr_pos, hβr_le, ?_⟩
  intro α a b ha hb M₁ M N₁ N τ hM hN₁ hN hτ hν_ge hM_lb hN_lb hτ_ub

  have hL1_all : ∀ μ : ℕ, ∑ h ∈ range (q ^ μ), ‖fHat q α μ h‖ ≤
      (q:ℝ) * ((q ^ μ : ℕ):ℝ)^((1-δ₁)/2) := by
    rw [hq2]
    exact full_L1 α
  have hBoost : ∀ μ : ℕ, CosetBound q α μ η₂ := by
    rw [hq2]
    exact coset_L1 α
  have hL2_all : ∀ (μ w h₀ : ℕ), w ∣ q ^ μ → 1 ≤ w →
      ∑ x ∈ (range (q ^ μ)).filter (fun x => x % w = h₀ % w),
        ‖fHat q α μ (x : ℤ)‖ ^ 2 ≤ C₂ * (w : ℝ) ^ (-η₂) := by

    rw [hq2]
    exact coset_l2 α
  set ν : ℕ := Nat.log q (N₁ + N) + 1
  have hν_base : ν_base ≤ ν := le_trans (le_max_left _ _) hν_ge
  have hν_H' : ν_H ≤ ν := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hν_ge
  have hν_M' : ν_M ≤ ν := le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _)) hν_ge
  have hν_poly' : ν_poly ≤ ν := le_trans (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_right _ _)) hν_ge
  have hν1 : 1 ≤ ν := by omega
  have hNsum_pos : 0 < N₁ + N := by omega
  have hNsum_lt : N₁ + N < q ^ ν := Nat.lt_pow_succ_log_self (by omega) (N₁ + N)
  have hNsum_ge : q ^ (ν - 1) ≤ N₁ + N := by
    have : ν - 1 = Nat.log q (N₁ + N) := by omega
    rw [this]; exact Nat.pow_log_le_self q (by omega)
  set ρ : ℕ := Nat.floor (β * (ν : ℝ))
  have hβν_ge4 : 4 ≤ β * (ν : ℝ) := by
    have h1 : (4 / β : ℝ) ≤ (ν : ℝ) :=
      le_trans (Nat.le_ceil (4 / β)) (by exact_mod_cast (by omega : Nat.ceil (4 / β) ≤ ν))
    have h2 := mul_le_mul_of_nonneg_left h1 (le_of_lt hβ_pos)
    rwa [mul_div_cancel₀ _ (ne_of_gt hβ_pos)] at h2
  have hρ_le : (ρ : ℝ) ≤ β * (ν : ℝ) := Nat.floor_le (by linarith only [hβν_ge4])
  have hρ_ge : β * (ν : ℝ) - 1 ≤ (ρ : ℝ) := le_of_lt (Nat.sub_one_lt_floor _)
  have hρ1 : 1 ≤ ρ := by
    have : (1 : ℝ) ≤ (ρ : ℝ) := by linarith only [hρ_ge,hβν_ge4]
    exact_mod_cast this
  set lam : ℕ := ν + ρ + ρ
  set Q : ℕ := q ^ lam
  set R : ℕ := q ^ ρ
  set H : ℕ := q ^ ρ / 6
  set Δ : ℝ := 1 / ((q ^ ρ : ℕ) : ℝ)
  set D : ℝ := (Q : ℝ) ^ (δ₁ / 2)
  have hQ_eq : (Q : ℝ) = (q : ℝ) ^ (lam : ℝ) := by
    simp only [Q, Nat.cast_pow]; rw [Real.rpow_natCast]
  have hR_eq : (R : ℝ) = (q : ℝ) ^ (ρ : ℝ) := by
    simp only [R, Nat.cast_pow]; rw [Real.rpow_natCast]
  have hR_ge : (q : ℝ) ^ (β * (ν : ℝ)) / (q : ℝ) ≤ (R : ℝ) := by
    rw [hR_eq, div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add hqR_pos]
    exact Real.rpow_le_rpow_of_exponent_le hqR_ge1 (by linarith only [hρ_ge])
  have hR_le : (R : ℝ) ≤ (q : ℝ) ^ (β * (ν : ℝ)) := by
    rw [hR_eq]; exact Real.rpow_le_rpow_of_exponent_le hqR_ge1 hρ_le
  have hR_ge12 : 12 ≤ R := by
    have h1 : (12 : ℝ) ≤ (R : ℝ) := by
      have h2 := hν_H ν hν_H'
      have h3 : (12 : ℝ) ≤ (q : ℝ) ^ (β * (ν : ℝ)) / (q : ℝ) := by
        rw [le_div_iff₀ hqR_pos]; linarith only [h2]
      linarith only [h3,hR_ge]
    exact_mod_cast h1
  have hH1 : 1 ≤ H := by dsimp only [H]; omega
  have hH_ge : (R : ℝ) / 12 ≤ (H : ℝ) := by
    have h1 : R ≤ 12 * H := by dsimp only [H, R]; omega
    have h2 : (R : ℝ) ≤ 12 * (H : ℝ) := by exact_mod_cast h1
    linarith only [h2]
  have hH_inv : 1 / (H : ℝ) ≤ 12 * (q : ℝ) * (q : ℝ) ^ (-β * (ν : ℝ)) := by
    have hRpos : (0 : ℝ) < (R : ℝ) := by positivity
    have hHpos : (0 : ℝ) < (H : ℝ) := by positivity
    have h1 : 1 / (H : ℝ) ≤ 12 / (R : ℝ) := by
      rw [div_le_div_iff₀ hHpos hRpos]; linarith only [hH_ge]
    have h2 : 12 / (R : ℝ) ≤ 12 * (q : ℝ) / (q : ℝ) ^ (β * (ν : ℝ)) := by
      rw [div_le_div_iff₀ hRpos (Real.rpow_pos_of_pos hqR_pos _)]
      have h3 := mul_le_mul_of_nonneg_left hR_ge (by positivity : (0 : ℝ) ≤ 12 * (q : ℝ))
      have h4 : 12 * (q : ℝ) * ((q : ℝ) ^ (β * (ν : ℝ)) / (q : ℝ)) = 12 * (q : ℝ) ^ (β * (ν : ℝ)) := by
        field_simp [ne_of_gt hqR_pos]
      linarith only [h3,h4]
    have h3 : 12 * (q : ℝ) / (q : ℝ) ^ (β * (ν : ℝ)) = 12 * (q : ℝ) * (q : ℝ) ^ (-β * (ν : ℝ)) := by
      rw [div_eq_mul_inv, ← Real.rpow_neg (Nat.cast_nonneg q), neg_mul]
    linarith only [h1,h2,h3]
  have hR_inv : 1 / (R : ℝ) ≤ (q : ℝ) * (q : ℝ) ^ (-β * (ν : ℝ)) := by
    have hRpos : (0 : ℝ) < (R : ℝ) := by positivity
    have h1 : 1 / (R : ℝ) ≤ (q : ℝ) / (q : ℝ) ^ (β * (ν : ℝ)) := by
      rw [div_le_div_iff₀ hRpos (Real.rpow_pos_of_pos hqR_pos _)]
      have h2 := mul_le_mul_of_nonneg_left hR_ge (le_of_lt hqR_pos)
      rw [mul_div_cancel₀ _ (ne_of_gt hqR_pos)] at h2; linarith only [h2]
    have h2 : (q : ℝ) / (q : ℝ) ^ (β * (ν : ℝ)) = (q : ℝ) * (q : ℝ) ^ (-β * (ν : ℝ)) := by
      rw [div_eq_mul_inv, ← Real.rpow_neg (Nat.cast_nonneg q), neg_mul]
    linarith only [h1,h2]
  have hτ_le : τ ≤ (q : ℝ) ^ ((β / 4) * (ν : ℝ)) := by
    have : 2 * β_rect = β / 4 := by dsimp only [β_rect]; ring
    rwa [this] at hτ_ub
  have hM_inv : 1 / (M : ℝ) ≤ 4 * (q : ℝ) * (q : ℝ) ^ ((β / 4 - 1) * (ν : ℝ)) := by
    have hqnu : (q : ℝ) ^ (ν : ℝ) / (q : ℝ) ≤ ((N₁ + N : ℕ) : ℝ) := by
      have h1 : ((q ^ (ν - 1) : ℕ) : ℝ) ≤ ((N₁ + N : ℕ) : ℝ) := by exact_mod_cast hNsum_ge
      have h2 : ((q ^ (ν - 1) : ℕ) : ℝ) = (q : ℝ) ^ (ν : ℝ) / (q : ℝ) := by
        rw [Nat.cast_pow, ← Real.rpow_natCast, div_eq_mul_inv, ← Real.rpow_neg_one,
          ← Real.rpow_add hqR_pos, Nat.cast_sub hν1, Nat.cast_one]; ring_nf
      linarith only [h1,h2]
    have hM_ge : (q : ℝ) ^ ((1 - β / 4) * (ν : ℝ)) / (4 * (q : ℝ)) ≤ (M : ℝ) := by
      have h1 : (q : ℝ) ^ (ν : ℝ) / (q : ℝ) ≤ 4 * (q : ℝ) ^ ((β / 4) * (ν : ℝ)) * (M : ℝ) := by
        have h2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hτ_le (by norm_num : (0 : ℝ) ≤ 4))
          (Nat.cast_nonneg M)
        linarith only [hqnu,hM_lb,h2]
      rw [div_le_iff₀ (by positivity : (0 : ℝ) < 4 * (q : ℝ))]
      have h3 : (q : ℝ) ^ ((1 - β / 4) * (ν : ℝ)) = (q : ℝ) ^ (ν : ℝ) / (q : ℝ) ^ ((β / 4) * (ν : ℝ)) := by
        rw [← Real.rpow_sub hqR_pos]; congr 1; ring
      rw [h3, div_le_iff₀ (Real.rpow_pos_of_pos hqR_pos _)]
      have h4 := mul_le_mul_of_nonneg_left h1 (le_of_lt hqR_pos)
      rw [mul_div_cancel₀ _ (ne_of_gt hqR_pos)] at h4
      linarith only [h4]
    have hMpos : (0 : ℝ) < (M : ℝ) := by positivity
    rw [div_le_iff₀ hMpos]
    have h5 := mul_le_mul_of_nonneg_left hM_ge (by positivity : (0 : ℝ) ≤ 4 * (q : ℝ) * (q : ℝ) ^ ((β / 4 - 1) * (ν : ℝ)))
    have h6 : 4 * (q : ℝ) * (q : ℝ) ^ ((β / 4 - 1) * (ν : ℝ)) * ((q : ℝ) ^ ((1 - β / 4) * (ν : ℝ)) / (4 * (q : ℝ))) = 1 := by
      have hmul : (q : ℝ) ^ ((β / 4 - 1) * (ν : ℝ)) * (q : ℝ) ^ ((1 - β / 4) * (ν : ℝ)) = 1 := by
        rw [← Real.rpow_add hqR_pos, show (β / 4 - 1) * (ν : ℝ) + (1 - β / 4) * (ν : ℝ) = 0 by ring, Real.rpow_zero]
      calc 4 * (q : ℝ) * (q : ℝ) ^ ((β / 4 - 1) * (ν : ℝ)) * ((q : ℝ) ^ ((1 - β / 4) * (ν : ℝ)) / (4 * (q : ℝ)))
          = (q : ℝ) ^ ((β / 4 - 1) * (ν : ℝ)) * (q : ℝ) ^ ((1 - β / 4) * (ν : ℝ)) := by
            field_simp [ne_of_gt hqR_pos]
        _ = 1 := hmul
    linarith only [h5,h6]
  have hRM : R ≤ M := by
    have hRM_R : (R : ℝ) ≤ (M : ℝ) := by
      have h1 : 4 * (q : ℝ) ≤ (q : ℝ) ^ ((1 / 2 : ℝ) * (ν : ℝ)) := hν_M ν hν_M'
      have h2 : (R : ℝ) / (M : ℝ) ≤ 1 := by
        calc (R : ℝ) / (M : ℝ) = (R : ℝ) * (1 / (M : ℝ)) := by ring
          _ ≤ (q : ℝ) ^ (β * (ν : ℝ)) * (4 * (q : ℝ) * (q : ℝ) ^ ((β / 4 - 1) * (ν : ℝ))) :=
                mul_le_mul hR_le hM_inv (by positivity) (by positivity)
          _ = 4 * (q : ℝ) * (q : ℝ) ^ ((5 / 4 * β - 1) * (ν : ℝ)) := by
                rw [show (q : ℝ) ^ (β * (ν : ℝ)) * (4 * (q : ℝ) * (q : ℝ) ^ ((β / 4 - 1) * (ν : ℝ))) =
                  4 * (q : ℝ) * ((q : ℝ) ^ (β * (ν : ℝ)) * (q : ℝ) ^ ((β / 4 - 1) * (ν : ℝ))) by ring,
                  ← Real.rpow_add hqR_pos]; congr 2; ring
          _ ≤ (q : ℝ) ^ ((1 / 2 : ℝ) * (ν : ℝ)) * (q : ℝ) ^ ((-1 / 2 : ℝ) * (ν : ℝ)) := by
                refine mul_le_mul h1 ?_ (by positivity) (by positivity)
                exact Real.rpow_le_rpow_of_exponent_le hqR_ge1
                  (mul_le_mul_of_nonneg_right (by linarith only [hβ_le16]) (Nat.cast_nonneg ν))
          _ = 1 := by
                rw [← Real.rpow_add hqR_pos,
                  show (1 / 2 : ℝ) * (ν : ℝ) + (-1 / 2 : ℝ) * (ν : ℝ) = 0 by ring, Real.rpow_zero]
      have hMpos : (0 : ℝ) < (M : ℝ) := by positivity
      rwa [div_le_one hMpos] at h2
    exact_mod_cast hRM_R

  have hΔ : Δ ≤ 1 / (6 * (H : ℝ)) := by
    have h6H : 6 * H ≤ q ^ ρ := Nat.mul_div_le (q ^ ρ) 6
    exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast h6H)
  have h2HN : 2 * H * (N₁ + N) < Q := by
    have h2H_lt : 2 * H < q ^ ρ := by dsimp only [H]; omega
    have h1 : 2 * H * (N₁ + N) < q ^ ρ * q ^ ν := Nat.mul_lt_mul_of_lt_of_lt h2H_lt hNsum_lt
    have h2 : q ^ ρ * q ^ ν ≤ Q := by
      dsimp only [Q, lam]
      rw [← pow_add]
      exact Nat.pow_le_pow_right (by omega) (by omega)
    omega
  have hRN : ((R * (N₁ + N) : ℕ) : ℝ) ≤ (Q : ℝ) * Δ := by
    have hQΔ : (Q : ℝ) * Δ = ((q ^ (ν + ρ) : ℕ) : ℝ) := by
      dsimp only [Q, Δ, lam]
      rw [pow_add, Nat.cast_mul]
      have hne : ((q ^ ρ : ℕ) : ℝ) ≠ 0 := by positivity
      field_simp [hne]
    rw [hQΔ]
    have hnat : R * (N₁ + N) ≤ q ^ (ν + ρ) := by
      dsimp only [R]; rw [add_comm ν ρ, pow_add]
      exact Nat.mul_le_mul_left (q ^ ρ) (le_of_lt hNsum_lt)
    exact_mod_cast hnat
  have hNQ : N ≤ Q := by
    have h1 : N ≤ q ^ ν := by omega
    exact le_trans h1 (Nat.pow_le_pow_right (by omega) (by omega))

  have hraw := type2_rect_raw_bound hq α a b ha hb (M₁ := M₁) (D := D) hM hN₁ hN
    (pow_pos (by omega : 0 < q) ρ) hRM hH1 hΔ h2HN hRN hNQ (le_of_lt hC₂_pos) hη₂_pos
    (Real.rpow_pos_of_pos (by positivity) (δ₁ / 2)) (hL1_all lam) (hBoost lam) (hL2_all lam)

  set Uν : ℝ := ((ν + 1 : ℕ) : ℝ)
  have hUν_ge1 : 1 ≤ Uν := by dsimp only [Uν]; exact_mod_cast (by omega : 1 ≤ ν + 1)
  have hlam_le : lam ≤ 2 * ν := by
    have h1 : (2 * ρ : ℝ) ≤ (ν : ℝ) := by dsimp only [β] at hρ_le; linarith only [hρ_le, Nat.cast_nonneg (α := ℝ) ν]
    have h2 : 2 * ρ ≤ ν := by exact_mod_cast h1
    omega
  have hQN_le : (Q : ℝ) / (N : ℝ) ≤ 4 * (q : ℝ) * (q : ℝ) ^ ((9 / 4 * β) * (ν : ℝ)) := by
    have h1 : (Q : ℝ) = (q : ℝ) * ((q ^ (ν - 1) : ℕ) : ℝ) * ((q ^ ρ : ℕ) : ℝ) ^ 2 := by
      dsimp only [Q, lam]
      have : ν + ρ + ρ = 1 + (ν - 1) + (ρ + ρ) := by omega
      rw [this, pow_add, pow_add, pow_one, pow_add, sq]; push_cast; ring
    have h2 : ((q ^ (ν - 1) : ℕ) : ℝ) ≤ 4 * τ * (N : ℝ) := le_trans (by exact_mod_cast hNsum_ge) hN_lb
    have h3 : ((q ^ ρ : ℕ) : ℝ) ^ 2 ≤ (q : ℝ) ^ ((2 * β) * (ν : ℝ)) := by
      have hsq := pow_le_pow_left₀ (by positivity) hR_le 2
      have heq : ((q : ℝ) ^ (β * (ν : ℝ))) ^ 2 = (q : ℝ) ^ ((2 * β) * (ν : ℝ)) := by
        rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (Nat.cast_nonneg q)]; congr 1; push_cast; ring
      rwa [heq] at hsq
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < (N : ℝ)), h1]
    calc (q : ℝ) * ((q ^ (ν - 1) : ℕ) : ℝ) * ((q ^ ρ : ℕ) : ℝ) ^ 2
        ≤ (q : ℝ) * (4 * τ * (N : ℝ)) * (q : ℝ) ^ ((2 * β) * (ν : ℝ)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left h2 (le_of_lt hqR_pos)) h3 (by positivity) (by positivity)
      _ ≤ (q : ℝ) * (4 * (q : ℝ) ^ ((β / 4) * (ν : ℝ)) * (N : ℝ)) * (q : ℝ) ^ ((2 * β) * (ν : ℝ)) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          refine mul_le_mul_of_nonneg_left ?_ (le_of_lt hqR_pos)
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hτ_le (by norm_num)) (Nat.cast_nonneg N)
      _ = 4 * (q : ℝ) * (q : ℝ) ^ ((9 / 4 * β) * (ν : ℝ)) * (N : ℝ) := by
          rw [show (q : ℝ) * (4 * (q : ℝ) ^ ((β / 4) * (ν : ℝ)) * (N : ℝ)) * (q : ℝ) ^ ((2 * β) * (ν : ℝ)) =
            4 * (q : ℝ) * ((q : ℝ) ^ ((β / 4) * (ν : ℝ)) * (q : ℝ) ^ ((2 * β) * (ν : ℝ))) * (N : ℝ) by ring,
            ← Real.rpow_add hqR_pos,
            show (β / 4) * (ν : ℝ) + (2 * β) * (ν : ℝ) = (9 / 4 * β) * (ν : ℝ) by ring]
  have hKQM_le : (((M / Q + 1 : ℕ) : ℝ) * (Q : ℝ)) / (M : ℝ) ≤ 5 * (q : ℝ) * (q : ℝ) ^ ((9 / 4 * β) * (ν : ℝ)) := by
    have h1 : (((M / Q + 1 : ℕ) : ℝ) * (Q : ℝ)) / (M : ℝ) ≤ 1 + (Q : ℝ) / (M : ℝ) := by
      have hMQ : ((M / Q : ℕ) : ℝ) * (Q : ℝ) ≤ (M : ℝ) := by exact_mod_cast (by rw [mul_comm]; exact Nat.mul_div_le M Q)
      rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_div]
      refine add_le_add ?_ le_rfl
      rw [div_le_one (by positivity : (0 : ℝ) < (M : ℝ))]; exact hMQ
    have hQM_le : (Q : ℝ) / (M : ℝ) ≤ 4 * (q : ℝ) * (q : ℝ) ^ ((9 / 4 * β) * (ν : ℝ)) := by
      have h1' : (Q : ℝ) = (q : ℝ) * ((q ^ (ν - 1) : ℕ) : ℝ) * ((q ^ ρ : ℕ) : ℝ) ^ 2 := by
        dsimp only [Q, lam]
        have : ν + ρ + ρ = 1 + (ν - 1) + (ρ + ρ) := by omega
        rw [this, pow_add, pow_add, pow_one, pow_add, sq]; push_cast; ring
      have h2' : ((q ^ (ν - 1) : ℕ) : ℝ) ≤ 4 * τ * (M : ℝ) := le_trans (by exact_mod_cast hNsum_ge) hM_lb
      have h3' : ((q ^ ρ : ℕ) : ℝ) ^ 2 ≤ (q : ℝ) ^ ((2 * β) * (ν : ℝ)) := by
        have hsq := pow_le_pow_left₀ (by positivity) hR_le 2
        have heq : ((q : ℝ) ^ (β * (ν : ℝ))) ^ 2 = (q : ℝ) ^ ((2 * β) * (ν : ℝ)) := by
          rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (Nat.cast_nonneg q)]; congr 1; push_cast; ring
        rwa [heq] at hsq
      rw [div_le_iff₀ (by positivity : (0 : ℝ) < (M : ℝ)), h1']
      calc (q : ℝ) * ((q ^ (ν - 1) : ℕ) : ℝ) * ((q ^ ρ : ℕ) : ℝ) ^ 2
          ≤ (q : ℝ) * (4 * τ * (M : ℝ)) * (q : ℝ) ^ ((2 * β) * (ν : ℝ)) :=
            mul_le_mul (mul_le_mul_of_nonneg_left h2' (le_of_lt hqR_pos)) h3' (by positivity) (by positivity)
        _ ≤ (q : ℝ) * (4 * (q : ℝ) ^ ((β / 4) * (ν : ℝ)) * (M : ℝ)) * (q : ℝ) ^ ((2 * β) * (ν : ℝ)) := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            refine mul_le_mul_of_nonneg_left ?_ (le_of_lt hqR_pos)
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hτ_le (by norm_num)) (Nat.cast_nonneg M)
        _ = 4 * (q : ℝ) * (q : ℝ) ^ ((9 / 4 * β) * (ν : ℝ)) * (M : ℝ) := by
            rw [show (q : ℝ) * (4 * (q : ℝ) ^ ((β / 4) * (ν : ℝ)) * (M : ℝ)) * (q : ℝ) ^ ((2 * β) * (ν : ℝ)) =
              4 * (q : ℝ) * ((q : ℝ) ^ ((β / 4) * (ν : ℝ)) * (q : ℝ) ^ ((2 * β) * (ν : ℝ))) * (M : ℝ) by ring,
              ← Real.rpow_add hqR_pos,
              show (β / 4) * (ν : ℝ) + (2 * β) * (ν : ℝ) = (9 / 4 * β) * (ν : ℝ) by ring]
    have hge1 : 1 ≤ (q : ℝ) * (q : ℝ) ^ ((9 / 4 * β) * (ν : ℝ)) :=
      one_le_mul_of_one_le_of_one_le hqR_ge1 (Real.one_le_rpow hqR_ge1 (by positivity))
    linarith
  have hlogQ_le : 3 + Real.log (Q : ℝ) ≤ (2 * (q : ℝ) + 3) * Uν := by
    have hlogq : Real.log (q : ℝ) ≤ (q : ℝ) := le_trans (Real.log_le_sub_one_of_pos hqR_pos) (by linarith)
    have h1 : Real.log (Q : ℝ) ≤ (2 * (q : ℝ)) * (ν : ℝ) := by
      rw [hQ_eq, Real.log_rpow hqR_pos]
      have hlamR : (lam : ℝ) ≤ 2 * (ν : ℝ) := by exact_mod_cast hlam_le
      nlinarith only [hlamR, hlogq, Real.log_nonneg hqR_ge1, show (0 : ℝ) ≤ (ν : ℝ) by positivity]
    have hνU : (ν : ℝ) ≤ Uν := by dsimp only [Uν]; exact_mod_cast Nat.le_succ ν
    nlinarith only [h1, hνU, hUν_ge1, hqR_ge1]
  have hJ_le : ((Nat.log 2 (Q + 1) + 2 : ℕ) : ℝ) ≤ (2 * (q : ℝ) + 3) * Uν := by
    have hq_pow : q ≤ 2 ^ q := le_of_lt Nat.lt_two_pow_self
    have hQ1_lt : Q + 1 < 2 ^ (q * lam + 1) := by
      have h1 : Q ≤ (2 ^ q) ^ lam := Nat.pow_le_pow_left hq_pow lam
      rw [← pow_mul] at h1
      have hqlam_pos : 1 ≤ q * lam := by
        have hlam1 : 1 ≤ lam := by omega
        exact Nat.mul_pos (by omega) hlam1
      have h2 : 2 ≤ 2 ^ (q * lam) := le_trans (by norm_num : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by norm_num) hqlam_pos)
      rw [pow_succ]; omega
    have hlog2 : Nat.log 2 (Q + 1) ≤ q * lam := by
      have hlt : Nat.log 2 (Q + 1) < q * lam + 1 := (Nat.log_lt_iff_lt_pow (by norm_num) (by omega)).mpr hQ1_lt
      omega
    have hnat : Nat.log 2 (Q + 1) + 2 ≤ (2 * q + 3) * (ν + 1) := by
      have h1 : q * lam ≤ q * (2 * ν) := Nat.mul_le_mul_left q hlam_le
      have h2 : (2 * q + 3) * (ν + 1) = q * (2 * ν) + 2 * q + 3 * ν + 3 := by ring
      omega
    dsimp only [Uν]
    have hR : ((Nat.log 2 (Q + 1) + 2 : ℕ) : ℝ) ≤ (((2 * q + 3) * (ν + 1) : ℕ) : ℝ) := by exact_mod_cast hnat
    push_cast at hR ⊢; exact hR
  have hlam_pow : ((lam * q + 1 : ℕ) : ℝ) ^ (q + 1) ≤ (2 * (q : ℝ) + 1) ^ (q + 1) * Uν ^ (q + 1) := by
    rw [← mul_pow]
    refine pow_le_pow_left₀ (by positivity) ?_ (q + 1)
    have h1 : lam * q + 1 ≤ (2 * q + 1) * (ν + 1) := by
      have h2 : lam * q ≤ (2 * ν) * q := Nat.mul_le_mul_right q hlam_le
      have h3 : (2 * q + 1) * (ν + 1) = (2 * ν) * q + 2 * q + ν + 1 := by ring
      omega
    dsimp only [Uν]
    have hR : ((lam * q + 1 : ℕ) : ℝ) ≤ (((2 * q + 1) * (ν + 1) : ℕ) : ℝ) := by exact_mod_cast h1
    push_cast at hR ⊢; exact hR

  have hmaster : A_tot * Uν ^ (q + 2) * (q : ℝ) ^ (-(3 / 4 * β) * (ν : ℝ)) ≤
      (1 / 6) * (q : ℝ) ^ (-(β / 2) * (ν : ℝ)) := by
    have hsplit : (q : ℝ) ^ (-(3 / 4 * β) * (ν : ℝ)) =
        (q : ℝ) ^ (-(β / 4) * (ν : ℝ)) * (q : ℝ) ^ (-(β / 2) * (ν : ℝ)) := by
      rw [← Real.rpow_add hqR_pos]; congr 1; ring
    rw [hsplit, ← mul_assoc]
    have hpoly := hν_poly ν hν_poly'
    have hneg : -(β / 4) * (ν : ℝ) = -(β / 4) * (ν : ℝ) := rfl
    exact mul_le_mul_of_nonneg_right hpoly (Real.rpow_nonneg (Nat.cast_nonneg q) _)
  have hU_pow : ∀ k ≤ q + 2, Uν ^ k ≤ Uν ^ (q + 2) := fun k hk => pow_le_pow_right₀ hUν_ge1 hk
  have hE_le : ∀ E : ℝ, 3 / 4 * β ≤ E → (q : ℝ) ^ (-E * (ν : ℝ)) ≤ (q : ℝ) ^ (-(3 / 4 * β) * (ν : ℝ)) :=
    fun E hE => Real.rpow_le_rpow_of_exponent_le hqR_ge1
      (mul_le_mul_of_nonneg_right (by linarith only [hE]) (Nat.cast_nonneg ν))
  have hAtot_pos : 0 < A_tot := by dsimp only [A_tot]; positivity

  have hbracket :
      2 / (R : ℝ) +
      8 * ((M / Q + 1 : ℕ) : ℝ) * (Q : ℝ) * (q : ℝ) ^ 2 * (3 + Real.log (Q : ℝ)) * (Q : ℝ) ^ (1 - δ₁) /
          ((M : ℝ) * (N : ℝ)) +
      8 * ((M / Q + 1 : ℕ) : ℝ) * D * (N : ℝ) * (q : ℝ) ^ 2 * (Q : ℝ) ^ (1 - δ₁) /
          ((M : ℝ) * (N : ℝ)) +
      8 * ((M / Q + 1 : ℕ) : ℝ) * ((lam * q + 1 : ℕ) : ℝ) ^ (q + 1) *
          (10 * ((Nat.log 2 (Q + 1) + 2 : ℕ) : ℝ) * (4 * C₂) * (Q : ℝ) ^ 2 * ((Q:ℝ) / (R : ℝ)) ^ (-η₂)) /
          ((M : ℝ) * (N : ℝ)) +
      32 * (4 * (M : ℝ) * (N : ℝ) / (H : ℝ)) / ((M : ℝ) * (N : ℝ)) +
      32 * (4 * ((Q : ℝ) / (H : ℝ)) * (1 + Real.log (H : ℝ)) * (1 + Real.log ((N₁ + N : ℕ) : ℝ))) /
          ((M : ℝ) * (N : ℝ)) ≤
      (q : ℝ) ^ (-(β / 2) * (ν : ℝ)) := by
    have hA1 : (0 : ℝ) ≤ 2 * (q : ℝ) := by positivity
    have hA2 : (0 : ℝ) ≤ 1536 * (q : ℝ) := by positivity
    have hA3 : (0 : ℝ) ≤ 24576 * (q : ℝ) ^ 3 * (2 * (q : ℝ) + 3) ^ 2 := by positivity
    have hA4 : (0 : ℝ) ≤ 160 * (q : ℝ) ^ 4 * (2 * (q : ℝ) + 3) := by positivity
    have hA5 : (0 : ℝ) ≤ 40 * (q : ℝ) ^ 3 := by positivity
    have hA6 : (0 : ℝ) ≤ 1600 * (q : ℝ) ^ 2 * (2 * (q : ℝ) + 1) ^ (q + 1) * (2 * (q : ℝ) + 3) * (4 * C₂) := by positivity
    have hT1 : 2 / (R : ℝ) ≤ (1 / 6) * (q : ℝ) ^ (-(β / 2) * (ν : ℝ)) := by
      have h1 : 2 / (R : ℝ) ≤ (2 * (q : ℝ)) * (q : ℝ) ^ (-β * (ν : ℝ)) := by
        calc 2 / (R : ℝ) = 2 * (1 / (R : ℝ)) := by ring
          _ ≤ 2 * ((q : ℝ) * (q : ℝ) ^ (-β * (ν : ℝ))) := mul_le_mul_of_nonneg_left hR_inv (by norm_num)
          _ = (2 * (q : ℝ)) * (q : ℝ) ^ (-β * (ν : ℝ)) := by ring
      have h2 : 2 * (q : ℝ) ≤ A_tot := by dsimp only [A_tot]; linarith only [hA2, hA3, hA4, hA5, hA6]
      have h3 : (1 : ℝ) ≤ Uν ^ (q + 2) := one_le_pow₀ hUν_ge1
      calc 2 / (R : ℝ) ≤ (2 * (q : ℝ)) * (q : ℝ) ^ (-β * (ν : ℝ)) := h1
        _ ≤ (A_tot * Uν ^ (q + 2)) * (q : ℝ) ^ (-(3 / 4 * β) * (ν : ℝ)) :=
            mul_le_mul (by nlinarith only [h2, h3, hAtot_pos]) (hE_le β (by linarith)) (by positivity) (by positivity)
        _ ≤ _ := hmaster
    have hT5 : 32 * (4 * (M : ℝ) * (N : ℝ) / (H : ℝ)) / ((M : ℝ) * (N : ℝ)) ≤
        (1 / 6) * (q : ℝ) ^ (-(β / 2) * (ν : ℝ)) := by
      have heq : 32 * (4 * (M : ℝ) * (N : ℝ) / (H : ℝ)) / ((M : ℝ) * (N : ℝ)) = 128 * (1 / (H : ℝ)) := by
        field_simp [show (M : ℝ) ≠ 0 by positivity, show (N : ℝ) ≠ 0 by positivity]; ring
      rw [heq]
      have h1 : 128 * (1 / (H : ℝ)) ≤ (1536 * (q : ℝ)) * (q : ℝ) ^ (-β * (ν : ℝ)) := by
        calc 128 * (1 / (H : ℝ)) ≤ 128 * (12 * (q : ℝ) * (q : ℝ) ^ (-β * (ν : ℝ))) :=
              mul_le_mul_of_nonneg_left hH_inv (by norm_num)
          _ = (1536 * (q : ℝ)) * (q : ℝ) ^ (-β * (ν : ℝ)) := by ring
      have h2 : 1536 * (q : ℝ) ≤ A_tot := by dsimp only [A_tot]; linarith only [hA1, hA3, hA4, hA5, hA6]
      have h3 : (1 : ℝ) ≤ Uν ^ (q + 2) := one_le_pow₀ hUν_ge1
      calc 128 * (1 / (H : ℝ)) ≤ (1536 * (q : ℝ)) * (q : ℝ) ^ (-β * (ν : ℝ)) := h1
        _ ≤ (A_tot * Uν ^ (q + 2)) * (q : ℝ) ^ (-(3 / 4 * β) * (ν : ℝ)) :=
            mul_le_mul (by nlinarith only [h2, h3, hAtot_pos]) (hE_le β (by linarith)) (by positivity) (by positivity)
        _ ≤ _ := hmaster
    have hT6 : 32 * (4 * ((Q : ℝ) / (H : ℝ)) * (1 + Real.log (H : ℝ)) * (1 + Real.log ((N₁ + N : ℕ) : ℝ))) /
        ((M : ℝ) * (N : ℝ)) ≤ (1 / 6) * (q : ℝ) ^ (-(β / 2) * (ν : ℝ)) := by
      have hlogH : 1 + Real.log (H : ℝ) ≤ (2 * (q : ℝ) + 3) * Uν := by
        have hHQ : (H : ℝ) ≤ (Q : ℝ) := by
          have : H ≤ Q := le_trans (Nat.div_le_self _ _) (Nat.pow_le_pow_right (by omega) (by omega))
          exact_mod_cast this
        linarith only [hlogQ_le, Real.log_le_log (by positivity : (0 : ℝ) < (H : ℝ)) hHQ]
      have hlogN : 1 + Real.log ((N₁ + N : ℕ) : ℝ) ≤ (2 * (q : ℝ) + 3) * Uν := by
        have hNQ' : ((N₁ + N : ℕ) : ℝ) ≤ (Q : ℝ) := by
          have : N₁ + N ≤ Q := le_trans (le_of_lt hNsum_lt) (Nat.pow_le_pow_right (by omega) (by omega))
          exact_mod_cast this
        linarith only [hlogQ_le, Real.log_le_log (by exact_mod_cast hNsum_pos) hNQ']
      have heq : 32 * (4 * ((Q : ℝ) / (H : ℝ)) * (1 + Real.log (H : ℝ)) * (1 + Real.log ((N₁ + N : ℕ) : ℝ))) /
          ((M : ℝ) * (N : ℝ)) =
          128 * (1 / (H : ℝ)) * ((Q : ℝ) / (N : ℝ)) * (1 / (M : ℝ)) *
            ((1 + Real.log (H : ℝ)) * (1 + Real.log ((N₁ + N : ℕ) : ℝ))) := by ring
      rw [heq]
      have hlog_prod : (1 + Real.log (H : ℝ)) * (1 + Real.log ((N₁ + N : ℕ) : ℝ)) ≤
          (2 * (q : ℝ) + 3) ^ 2 * Uν ^ 2 := by
        have hnn1 : 0 ≤ 1 + Real.log (H : ℝ) := by linarith only [Real.log_nonneg (show (1 : ℝ) ≤ (H : ℝ) by exact_mod_cast hH1)]
        have hnn2 : 0 ≤ 1 + Real.log ((N₁ + N : ℕ) : ℝ) := by
          linarith only [Real.log_nonneg (show (1 : ℝ) ≤ ((N₁ + N : ℕ) : ℝ) by exact_mod_cast hNsum_pos)]
        calc _ ≤ ((2 * (q : ℝ) + 3) * Uν) * ((2 * (q : ℝ) + 3) * Uν) :=
              mul_le_mul hlogH hlogN hnn2 (by positivity)
          _ = _ := by ring
      have hfac1 : 128 * (1 / (H : ℝ)) * ((Q : ℝ) / (N : ℝ)) * (1 / (M : ℝ)) ≤
          24576 * (q : ℝ) ^ 3 * (q : ℝ) ^ (-(1 - 3 / 2 * β) * (ν : ℝ)) := by
        have h1 : 128 * (1 / (H : ℝ)) * ((Q : ℝ) / (N : ℝ)) * (1 / (M : ℝ)) ≤
            128 * (12 * (q : ℝ) * (q : ℝ) ^ (-β * (ν : ℝ))) *
            (4 * (q : ℝ) * (q : ℝ) ^ ((9 / 4 * β) * (ν : ℝ))) *
            (4 * (q : ℝ) * (q : ℝ) ^ ((β / 4 - 1) * (ν : ℝ))) :=
          mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hH_inv (by norm_num)) hQN_le (by positivity) (by positivity))
            hM_inv (by positivity) (by positivity)
        have h2 : 128 * (12 * (q : ℝ) * (q : ℝ) ^ (-β * (ν : ℝ))) *
            (4 * (q : ℝ) * (q : ℝ) ^ ((9 / 4 * β) * (ν : ℝ))) *
            (4 * (q : ℝ) * (q : ℝ) ^ ((β / 4 - 1) * (ν : ℝ))) =
            24576 * (q : ℝ) ^ 3 * (q : ℝ) ^ (-(1 - 3 / 2 * β) * (ν : ℝ)) := by
          have hr : (q : ℝ) ^ (-β * (ν : ℝ)) * (q : ℝ) ^ ((9 / 4 * β) * (ν : ℝ)) *
              (q : ℝ) ^ ((β / 4 - 1) * (ν : ℝ)) = (q : ℝ) ^ (-(1 - 3 / 2 * β) * (ν : ℝ)) := by
            rw [← Real.rpow_add hqR_pos, ← Real.rpow_add hqR_pos]; congr 1; ring
          calc _ = 24576 * (q : ℝ) ^ 3 * ((q : ℝ) ^ (-β * (ν : ℝ)) * (q : ℝ) ^ ((9 / 4 * β) * (ν : ℝ)) *
                (q : ℝ) ^ ((β / 4 - 1) * (ν : ℝ))) := by ring
            _ = _ := by rw [hr]
        exact h1.trans_eq h2
      have hcoef : 24576 * (q : ℝ) ^ 3 * (2 * (q : ℝ) + 3) ^ 2 ≤ A_tot := by
        dsimp only [A_tot]; linarith only [hA1, hA2, hA4, hA5, hA6]
      calc _ ≤ (24576 * (q : ℝ) ^ 3 * (q : ℝ) ^ (-(1 - 3 / 2 * β) * (ν : ℝ))) *
                ((2 * (q : ℝ) + 3) ^ 2 * Uν ^ 2) :=
              mul_le_mul hfac1 hlog_prod (by
                have h1 := Real.log_nonneg (show (1 : ℝ) ≤ (H : ℝ) by exact_mod_cast hH1)
                have h2 := Real.log_nonneg (show (1 : ℝ) ≤ ((N₁ + N : ℕ) : ℝ) by exact_mod_cast hNsum_pos)
                positivity) (by positivity)
        _ = (24576 * (q : ℝ) ^ 3 * (2 * (q : ℝ) + 3) ^ 2) * Uν ^ 2 * (q : ℝ) ^ (-(1 - 3 / 2 * β) * (ν : ℝ)) := by ring
        _ ≤ A_tot * Uν ^ (q + 2) * (q : ℝ) ^ (-(3 / 4 * β) * (ν : ℝ)) :=
              mul_le_mul (mul_le_mul hcoef (hU_pow 2 (by omega)) (by positivity) (le_of_lt hAtot_pos))
                (hE_le (1 - 3 / 2 * β) (by linarith only [hβ_le16])) (by positivity) (by positivity)
        _ ≤ _ := hmaster
    have hT2 :
        8 * ((M / Q + 1 : ℕ) : ℝ) * (Q : ℝ) * (q : ℝ) ^ 2 * (3 + Real.log (Q : ℝ)) * (Q : ℝ) ^ (1 - δ₁) /
          ((M : ℝ) * (N : ℝ)) ≤ (1 / 6) * (q : ℝ) ^ (-(β / 2) * (ν : ℝ)) := by
      have hQsplit : (Q : ℝ) ^ (1 - δ₁) = (Q : ℝ) * (Q : ℝ) ^ (-δ₁) := by
        rw [sub_eq_add_neg, Real.rpow_add (by positivity : (0 : ℝ) < (Q : ℝ)), Real.rpow_one]
      have hQneg : (Q : ℝ) ^ (-δ₁) ≤ (q : ℝ) ^ (-δ₁ * (ν : ℝ)) := by
        rw [hQ_eq, ← Real.rpow_mul (Nat.cast_nonneg q)]
        exact Real.rpow_le_rpow_of_exponent_le hqR_ge1
          (by have : (ν : ℝ) ≤ (lam : ℝ) := by exact_mod_cast (by omega : ν ≤ lam)
              nlinarith only [this, hδ₁_pos])
      have heq : 8 * ((M / Q + 1 : ℕ) : ℝ) * (Q : ℝ) * (q : ℝ) ^ 2 * (3 + Real.log (Q : ℝ)) * (Q : ℝ) ^ (1 - δ₁) /
            ((M : ℝ) * (N : ℝ)) =
          8 * ((((M / Q + 1 : ℕ) : ℝ) * (Q : ℝ)) / (M : ℝ)) * ((Q : ℝ) / (N : ℝ)) * (q : ℝ) ^ 2 *
            (3 + Real.log (Q : ℝ)) * (Q : ℝ) ^ (-δ₁) := by rw [hQsplit]; ring
      rw [heq]
      have hfac : 8 * ((((M / Q + 1 : ℕ) : ℝ) * (Q : ℝ)) / (M : ℝ)) * ((Q : ℝ) / (N : ℝ)) * (q : ℝ) ^ 2 *
            (3 + Real.log (Q : ℝ)) * (Q : ℝ) ^ (-δ₁) ≤
          (160 * (q : ℝ) ^ 4 * (2 * (q : ℝ) + 3)) * Uν * (q : ℝ) ^ (-(δ₁ - 9 / 2 * β) * (ν : ℝ)) := by
        have h1 : 8 * ((((M / Q + 1 : ℕ) : ℝ) * (Q : ℝ)) / (M : ℝ)) * ((Q : ℝ) / (N : ℝ)) * (q : ℝ) ^ 2 *
              (3 + Real.log (Q : ℝ)) * (Q : ℝ) ^ (-δ₁) ≤
            8 * (5 * (q : ℝ) * (q : ℝ) ^ ((9 / 4 * β) * (ν : ℝ))) *
            (4 * (q : ℝ) * (q : ℝ) ^ ((9 / 4 * β) * (ν : ℝ))) * (q : ℝ) ^ 2 *
            ((2 * (q : ℝ) + 3) * Uν) * (q : ℝ) ^ (-δ₁ * (ν : ℝ)) := by
          have hlog_nn : 0 ≤ 3 + Real.log (Q : ℝ) := by
            linarith [Real.log_nonneg (show (1 : ℝ) ≤ (Q : ℝ) by exact_mod_cast pow_pos (by omega : 0 < q) lam)]
          refine mul_le_mul ?_ hQneg (Real.rpow_nonneg (Nat.cast_nonneg Q) _) (by positivity)
          refine mul_le_mul ?_ hlogQ_le hlog_nn (by positivity)
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          exact mul_le_mul (mul_le_mul_of_nonneg_left hKQM_le (by norm_num)) hQN_le (by positivity) (by positivity)
        have h2 : 8 * (5 * (q : ℝ) * (q : ℝ) ^ ((9 / 4 * β) * (ν : ℝ))) *
            (4 * (q : ℝ) * (q : ℝ) ^ ((9 / 4 * β) * (ν : ℝ))) * (q : ℝ) ^ 2 *
            ((2 * (q : ℝ) + 3) * Uν) * (q : ℝ) ^ (-δ₁ * (ν : ℝ)) =
            (160 * (q : ℝ) ^ 4 * (2 * (q : ℝ) + 3)) * Uν * (q : ℝ) ^ (-(δ₁ - 9 / 2 * β) * (ν : ℝ)) := by
          have hr : (q : ℝ) ^ ((9 / 4 * β) * (ν : ℝ)) * (q : ℝ) ^ ((9 / 4 * β) * (ν : ℝ)) *
              (q : ℝ) ^ (-δ₁ * (ν : ℝ)) = (q : ℝ) ^ (-(δ₁ - 9 / 2 * β) * (ν : ℝ)) := by
            rw [← Real.rpow_add hqR_pos, ← Real.rpow_add hqR_pos]; congr 1; ring
          calc _ = (160 * (q : ℝ) ^ 4 * (2 * (q : ℝ) + 3)) * Uν *
                ((q : ℝ) ^ ((9 / 4 * β) * (ν : ℝ)) * (q : ℝ) ^ ((9 / 4 * β) * (ν : ℝ)) *
                  (q : ℝ) ^ (-δ₁ * (ν : ℝ))) := by ring
            _ = _ := by rw [hr]
        exact h1.trans_eq h2
      have hcoef : 160 * (q : ℝ) ^ 4 * (2 * (q : ℝ) + 3) ≤ A_tot := by
        dsimp only [A_tot]; linarith only [hA1, hA2, hA3, hA5, hA6]
      calc _ ≤ (160 * (q : ℝ) ^ 4 * (2 * (q : ℝ) + 3)) * Uν ^ 1 * (q : ℝ) ^ (-(δ₁ - 9 / 2 * β) * (ν : ℝ)) := by
              simpa only [pow_one] using hfac
        _ ≤ A_tot * Uν ^ (q + 2) * (q : ℝ) ^ (-(3 / 4 * β) * (ν : ℝ)) :=
              mul_le_mul (mul_le_mul hcoef (hU_pow 1 (by omega)) (by positivity) (le_of_lt hAtot_pos))
                (hE_le (δ₁ - 9 / 2 * β) (by linarith only [hβ_le_d,hβ_pos])) (by positivity) (by positivity)
        _ ≤ _ := hmaster
    have hT3 :
        8 * ((M / Q + 1 : ℕ) : ℝ) * D * (N : ℝ) * (q : ℝ) ^ 2 * (Q : ℝ) ^ (1 - δ₁) /
          ((M : ℝ) * (N : ℝ)) ≤ (1 / 6) * (q : ℝ) ^ (-(β / 2) * (ν : ℝ)) := by
      have hDQ : D * (Q : ℝ) ^ (1 - δ₁) = (Q : ℝ) * (Q : ℝ) ^ (-(δ₁ / 2)) := by
        dsimp only [D]
        rw [← Real.rpow_add (by positivity : (0 : ℝ) < (Q : ℝ)),
          show δ₁ / 2 + (1 - δ₁) = 1 + -(δ₁ / 2) by ring,
          Real.rpow_add (by positivity : (0 : ℝ) < (Q : ℝ)), Real.rpow_one]
      have hQneg : (Q : ℝ) ^ (-(δ₁ / 2)) ≤ (q : ℝ) ^ (-(δ₁ / 2) * (ν : ℝ)) := by
        rw [hQ_eq, ← Real.rpow_mul (Nat.cast_nonneg q)]
        exact Real.rpow_le_rpow_of_exponent_le hqR_ge1
          (by have : (ν : ℝ) ≤ (lam : ℝ) := by exact_mod_cast (by omega : ν ≤ lam)
              nlinarith only [this, hδ₁_pos])
      have heq : 8 * ((M / Q + 1 : ℕ) : ℝ) * D * (N : ℝ) * (q : ℝ) ^ 2 * (Q : ℝ) ^ (1 - δ₁) /
            ((M : ℝ) * (N : ℝ)) =
          8 * ((((M / Q + 1 : ℕ) : ℝ) * (Q : ℝ)) / (M : ℝ)) * (q : ℝ) ^ 2 * (Q : ℝ) ^ (-(δ₁ / 2)) := by
        have hNne : (N : ℝ) ≠ 0 := by positivity
        calc _ = 8 * ((M / Q + 1 : ℕ) : ℝ) * (D * (Q : ℝ) ^ (1 - δ₁)) * (N : ℝ) * (q : ℝ) ^ 2 /
              ((M : ℝ) * (N : ℝ)) := by ring
          _ = 8 * ((M / Q + 1 : ℕ) : ℝ) * ((Q : ℝ) * (Q : ℝ) ^ (-(δ₁ / 2))) * (N : ℝ) * (q : ℝ) ^ 2 /
              ((M : ℝ) * (N : ℝ)) := by rw [hDQ]
          _ = _ := by field_simp [hNne]
      rw [heq]
      have hfac : 8 * ((((M / Q + 1 : ℕ) : ℝ) * (Q : ℝ)) / (M : ℝ)) * (q : ℝ) ^ 2 * (Q : ℝ) ^ (-(δ₁ / 2)) ≤
          (40 * (q : ℝ) ^ 3) * (q : ℝ) ^ (-(δ₁ / 2 - 9 / 4 * β) * (ν : ℝ)) := by
        have h1 : 8 * ((((M / Q + 1 : ℕ) : ℝ) * (Q : ℝ)) / (M : ℝ)) * (q : ℝ) ^ 2 * (Q : ℝ) ^ (-(δ₁ / 2)) ≤
            8 * (5 * (q : ℝ) * (q : ℝ) ^ ((9 / 4 * β) * (ν : ℝ))) * (q : ℝ) ^ 2 *
            (q : ℝ) ^ (-(δ₁ / 2) * (ν : ℝ)) :=
          mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hKQM_le (by norm_num)) (by positivity))
            hQneg (Real.rpow_nonneg (Nat.cast_nonneg Q) _) (by positivity)
        have h2 : 8 * (5 * (q : ℝ) * (q : ℝ) ^ ((9 / 4 * β) * (ν : ℝ))) * (q : ℝ) ^ 2 *
            (q : ℝ) ^ (-(δ₁ / 2) * (ν : ℝ)) =
            (40 * (q : ℝ) ^ 3) * (q : ℝ) ^ (-(δ₁ / 2 - 9 / 4 * β) * (ν : ℝ)) := by
          have hr : (q : ℝ) ^ ((9 / 4 * β) * (ν : ℝ)) * (q : ℝ) ^ (-(δ₁ / 2) * (ν : ℝ)) =
              (q : ℝ) ^ (-(δ₁ / 2 - 9 / 4 * β) * (ν : ℝ)) := by
            rw [← Real.rpow_add hqR_pos]; congr 1; ring
          calc _ = (40 * (q : ℝ) ^ 3) * ((q : ℝ) ^ ((9 / 4 * β) * (ν : ℝ)) * (q : ℝ) ^ (-(δ₁ / 2) * (ν : ℝ))) := by ring
            _ = _ := by rw [hr]
        exact h1.trans_eq h2
      have hcoef : 40 * (q : ℝ) ^ 3 ≤ A_tot := by
        dsimp only [A_tot]; linarith only [hA1, hA2, hA3, hA4, hA6]
      have h3 : (1 : ℝ) ≤ Uν ^ (q + 2) := one_le_pow₀ hUν_ge1
      calc _ ≤ (40 * (q : ℝ) ^ 3) * (q : ℝ) ^ (-(δ₁ / 2 - 9 / 4 * β) * (ν : ℝ)) := hfac
        _ ≤ (A_tot * Uν ^ (q + 2)) * (q : ℝ) ^ (-(3 / 4 * β) * (ν : ℝ)) :=
              mul_le_mul (by nlinarith only [hcoef, h3, hAtot_pos])
                (hE_le (δ₁ / 2 - 9 / 4 * β) (by linarith only [hβ_le_d,hβ_pos])) (by positivity) (by positivity)
        _ ≤ _ := hmaster
    have hT4 :
        8 * ((M / Q + 1 : ℕ) : ℝ) * ((lam * q + 1 : ℕ) : ℝ) ^ (q + 1) *
          (10 * ((Nat.log 2 (Q + 1) + 2 : ℕ) : ℝ) * (4 * C₂) * (Q : ℝ) ^ 2 * ((Q:ℝ) / (R : ℝ)) ^ (-η₂)) /
          ((M : ℝ) * (N : ℝ)) ≤ (1 / 6) * (q : ℝ) ^ (-(β / 2) * (ν : ℝ)) := by

      have hDR_ge : (q : ℝ) ^ ((9 / 10) * (ν : ℝ)) ≤ (Q:ℝ) / (R : ℝ) := by
        rw [hQ_eq, hR_eq, ← Real.rpow_sub hqR_pos]
        apply Real.rpow_le_rpow_of_exponent_le hqR_ge1
        have hνlam : ν + ρ ≤ lam := by omega
        have hh : (ν:ℝ) + (ρ:ℝ) ≤ (lam:ℝ) := by exact_mod_cast hνlam
        linarith only [hh, Nat.cast_nonneg (α := ℝ) ν]
      have hDR_pow : ((Q:ℝ) / (R : ℝ)) ^ (-η₂) ≤ (q : ℝ) ^ (-(9 / 10 * η₂) * (ν : ℝ)) := by
        have hbase_pos : 0 < (q : ℝ) ^ ((9 / 10) * (ν : ℝ)) := Real.rpow_pos_of_pos hqR_pos _
        have h1 : ((Q:ℝ) / (R : ℝ)) ^ (-η₂) ≤ ((q : ℝ) ^ ((9 / 10) * (ν : ℝ))) ^ (-η₂) := by
          rw [Real.rpow_neg (by positivity), Real.rpow_neg (le_of_lt hbase_pos)]
          exact inv_anti₀ (Real.rpow_pos_of_pos hbase_pos η₂)
            (Real.rpow_le_rpow (le_of_lt hbase_pos) hDR_ge (le_of_lt hη₂_pos))
        have h2 : ((q : ℝ) ^ ((9 / 10) * (ν : ℝ))) ^ (-η₂) = (q : ℝ) ^ (-(9 / 10 * η₂) * (ν : ℝ)) := by
          rw [← Real.rpow_mul (Nat.cast_nonneg q)]; congr 1; ring
        exact h1.trans_eq h2
      have heq : 8 * ((M / Q + 1 : ℕ) : ℝ) * ((lam * q + 1 : ℕ) : ℝ) ^ (q + 1) *
            (10 * ((Nat.log 2 (Q + 1) + 2 : ℕ) : ℝ) * (4 * C₂) * (Q : ℝ) ^ 2 * ((Q:ℝ) / (R : ℝ)) ^ (-η₂)) /
            ((M : ℝ) * (N : ℝ)) =
          80 * ((((M / Q + 1 : ℕ) : ℝ) * (Q : ℝ)) / (M : ℝ)) * ((Q : ℝ) / (N : ℝ)) *
            ((lam * q + 1 : ℕ) : ℝ) ^ (q + 1) * ((Nat.log 2 (Q + 1) + 2 : ℕ) : ℝ) * (4 * C₂) * ((Q:ℝ) / (R : ℝ)) ^ (-η₂) := by ring
      rw [heq]
      have hfac :
          80 * ((((M / Q + 1 : ℕ) : ℝ) * (Q : ℝ)) / (M : ℝ)) * ((Q : ℝ) / (N : ℝ)) *
            ((lam * q + 1 : ℕ) : ℝ) ^ (q + 1) * ((Nat.log 2 (Q + 1) + 2 : ℕ) : ℝ) * (4 * C₂) * ((Q:ℝ) / (R : ℝ)) ^ (-η₂) ≤
          (1600 * (q : ℝ) ^ 2 * (2 * (q : ℝ) + 1) ^ (q + 1) * (2 * (q : ℝ) + 3) * (4 * C₂)) * Uν ^ (q + 2) *
            (q : ℝ) ^ (-(9 / 10 * η₂ - 9 / 2 * β) * (ν : ℝ)) := by
        have h1 :
            80 * ((((M / Q + 1 : ℕ) : ℝ) * (Q : ℝ)) / (M : ℝ)) * ((Q : ℝ) / (N : ℝ)) *
              ((lam * q + 1 : ℕ) : ℝ) ^ (q + 1) * ((Nat.log 2 (Q + 1) + 2 : ℕ) : ℝ) * (4 * C₂) * ((Q:ℝ) / (R : ℝ)) ^ (-η₂) ≤
            80 * (5 * (q : ℝ) * (q : ℝ) ^ ((9 / 4 * β) * (ν : ℝ))) *
            (4 * (q : ℝ) * (q : ℝ) ^ ((9 / 4 * β) * (ν : ℝ))) *
            ((2 * (q : ℝ) + 1) ^ (q + 1) * Uν ^ (q + 1)) * ((2 * (q : ℝ) + 3) * Uν) * (4 * C₂) *
            (q : ℝ) ^ (-(9 / 10 * η₂) * (ν : ℝ)) := by
          refine mul_le_mul ?_ hDR_pow (Real.rpow_nonneg (by positivity) _) (by positivity)
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          refine mul_le_mul ?_ hJ_le (by positivity) (by positivity)
          refine mul_le_mul ?_ hlam_pow (by positivity) (by positivity)
          exact mul_le_mul (mul_le_mul_of_nonneg_left hKQM_le (by norm_num)) hQN_le (by positivity) (by positivity)
        have h2 :
            80 * (5 * (q : ℝ) * (q : ℝ) ^ ((9 / 4 * β) * (ν : ℝ))) *
            (4 * (q : ℝ) * (q : ℝ) ^ ((9 / 4 * β) * (ν : ℝ))) *
            ((2 * (q : ℝ) + 1) ^ (q + 1) * Uν ^ (q + 1)) * ((2 * (q : ℝ) + 3) * Uν) * (4 * C₂) *
            (q : ℝ) ^ (-(9 / 10 * η₂) * (ν : ℝ)) =
            (1600 * (q : ℝ) ^ 2 * (2 * (q : ℝ) + 1) ^ (q + 1) * (2 * (q : ℝ) + 3) * (4 * C₂)) * Uν ^ (q + 2) *
              (q : ℝ) ^ (-(9 / 10 * η₂ - 9 / 2 * β) * (ν : ℝ)) := by
          have hr : (q : ℝ) ^ ((9 / 4 * β) * (ν : ℝ)) * (q : ℝ) ^ ((9 / 4 * β) * (ν : ℝ)) *
              (q : ℝ) ^ (-(9 / 10 * η₂) * (ν : ℝ)) = (q : ℝ) ^ (-(9 / 10 * η₂ - 9 / 2 * β) * (ν : ℝ)) := by
            rw [← Real.rpow_add hqR_pos, ← Real.rpow_add hqR_pos]; congr 1; ring
          rw [show q + 2 = (q + 1) + 1 by omega, pow_succ Uν (q + 1)]
          calc _ = (1600 * (q : ℝ) ^ 2 * (2 * (q : ℝ) + 1) ^ (q + 1) * (2 * (q : ℝ) + 3) * (4 * C₂)) * (Uν ^ (q + 1) * Uν) *
                ((q : ℝ) ^ ((9 / 4 * β) * (ν : ℝ)) * (q : ℝ) ^ ((9 / 4 * β) * (ν : ℝ)) *
                  (q : ℝ) ^ (-(9 / 10 * η₂) * (ν : ℝ))) := by ring
            _ = _ := by rw [hr]
        exact h1.trans_eq h2
      have hcoef : 1600 * (q : ℝ) ^ 2 * (2 * (q : ℝ) + 1) ^ (q + 1) * (2 * (q : ℝ) + 3) * (4 * C₂) ≤ A_tot := by
        dsimp only [A_tot]; linarith only [hA1, hA2, hA3, hA4, hA5]
      calc _ ≤ (1600 * (q : ℝ) ^ 2 * (2 * (q : ℝ) + 1) ^ (q + 1) * (2 * (q : ℝ) + 3) * (4 * C₂)) * Uν ^ (q + 2) *
                (q : ℝ) ^ (-(9 / 10 * η₂ - 9 / 2 * β) * (ν : ℝ)) := hfac
        _ ≤ A_tot * Uν ^ (q + 2) * (q : ℝ) ^ (-(3 / 4 * β) * (ν : ℝ)) :=
              mul_le_mul (mul_le_mul_of_nonneg_right hcoef (by positivity))
                (hE_le (9 / 10 * η₂ - 9 / 2 * β) (by linarith only [hβ_le_de,hβ_pos])) (by positivity) (by positivity)
        _ ≤ _ := hmaster
    linarith only [hT1,hT2,hT3,hT4,hT5,hT6]
  have hpow4 : ‖∑ m ∈ Finset.Ico M₁ (M₁ + M), ∑ n ∈ Finset.Ico N₁ (N₁ + N),
        a m * b n * fDigit q α (m * n)‖ ^ 4 ≤
      ((M : ℝ) * (N : ℝ) * (q : ℝ) ^ (-β_rect * (ν : ℝ))) ^ 4 := by
    have hsplit_raw :
        2 / (R : ℝ) +
        8 * (((M / Q + 1 : ℕ) : ℝ) * (Q : ℝ) * (q : ℝ) ^ 2 * (3 + Real.log (Q : ℝ)) * (Q : ℝ) ^ (1 - δ₁) +
          ((M / Q + 1 : ℕ) : ℝ) * D * (N : ℝ) * (q : ℝ) ^ 2 * (Q : ℝ) ^ (1 - δ₁) +
          ((M / Q + 1 : ℕ) : ℝ) * ((lam * q + 1 : ℕ) : ℝ) ^ (q + 1) *
            (10 * ((Nat.log 2 (Q + 1) + 2 : ℕ) : ℝ) * (4 * C₂) * (Q : ℝ) ^ 2 * ((Q:ℝ) / (R : ℝ)) ^ (-η₂))) /
            ((M : ℝ) * (N : ℝ)) +
        32 * (4 * (M : ℝ) * (N : ℝ) / (H : ℝ) +
          4 * ((Q : ℝ) / (H : ℝ)) * (1 + Real.log (H : ℝ)) * (1 + Real.log ((N₁ + N : ℕ) : ℝ))) /
            ((M : ℝ) * (N : ℝ)) ≤
        (q : ℝ) ^ (-(β / 2) * (ν : ℝ)) := by
      have heq :
          2 / (R : ℝ) +
          8 * (((M / Q + 1 : ℕ) : ℝ) * (Q : ℝ) * (q : ℝ) ^ 2 * (3 + Real.log (Q : ℝ)) * (Q : ℝ) ^ (1 - δ₁) +
            ((M / Q + 1 : ℕ) : ℝ) * D * (N : ℝ) * (q : ℝ) ^ 2 * (Q : ℝ) ^ (1 - δ₁) +
            ((M / Q + 1 : ℕ) : ℝ) * ((lam * q + 1 : ℕ) : ℝ) ^ (q + 1) *
              (10 * ((Nat.log 2 (Q + 1) + 2 : ℕ) : ℝ) * (4 * C₂) * (Q : ℝ) ^ 2 * ((Q:ℝ) / (R : ℝ)) ^ (-η₂))) /
              ((M : ℝ) * (N : ℝ)) +
          32 * (4 * (M : ℝ) * (N : ℝ) / (H : ℝ) +
            4 * ((Q : ℝ) / (H : ℝ)) * (1 + Real.log (H : ℝ)) * (1 + Real.log ((N₁ + N : ℕ) : ℝ))) /
              ((M : ℝ) * (N : ℝ)) =
          2 / (R : ℝ) +
          8 * ((M / Q + 1 : ℕ) : ℝ) * (Q : ℝ) * (q : ℝ) ^ 2 * (3 + Real.log (Q : ℝ)) * (Q : ℝ) ^ (1 - δ₁) /
              ((M : ℝ) * (N : ℝ)) +
          8 * ((M / Q + 1 : ℕ) : ℝ) * D * (N : ℝ) * (q : ℝ) ^ 2 * (Q : ℝ) ^ (1 - δ₁) /
              ((M : ℝ) * (N : ℝ)) +
          8 * ((M / Q + 1 : ℕ) : ℝ) * ((lam * q + 1 : ℕ) : ℝ) ^ (q + 1) *
              (10 * ((Nat.log 2 (Q + 1) + 2 : ℕ) : ℝ) * (4 * C₂) * (Q : ℝ) ^ 2 * ((Q:ℝ) / (R : ℝ)) ^ (-η₂)) /
              ((M : ℝ) * (N : ℝ)) +
          32 * (4 * (M : ℝ) * (N : ℝ) / (H : ℝ)) / ((M : ℝ) * (N : ℝ)) +
          32 * (4 * ((Q : ℝ) / (H : ℝ)) * (1 + Real.log (H : ℝ)) * (1 + Real.log ((N₁ + N : ℕ) : ℝ))) /
              ((M : ℝ) * (N : ℝ)) := by ring
      rw [heq]; exact hbracket
    have h4 : ((M : ℝ) * (N : ℝ) * (q : ℝ) ^ (-β_rect * (ν : ℝ))) ^ 4 =
        ((M : ℝ) * (N : ℝ)) ^ 4 * (q : ℝ) ^ (-(β / 2) * (ν : ℝ)) := by
      rw [mul_pow, ← Real.rpow_natCast ((q : ℝ) ^ (-β_rect * (ν : ℝ))) 4,
        ← Real.rpow_mul (Nat.cast_nonneg q)]
      congr 2; dsimp only [β_rect]; push_cast; ring
    rw [h4]
    exact le_trans hraw (mul_le_mul_of_nonneg_left hsplit_raw (by positivity))
  have hnorm_le : ‖∑ m ∈ Finset.Ico M₁ (M₁ + M), ∑ n ∈ Finset.Ico N₁ (N₁ + N),
        a m * b n * fDigit q α (m * n)‖ ≤
      (M : ℝ) * (N : ℝ) * (q : ℝ) ^ (-β_rect * (ν : ℝ)) := by
    by_contra hlt
    push Not at hlt
    have h4lt := pow_lt_pow_left₀ hlt (by positivity) (by norm_num : 4 ≠ 0)
    linarith only [h4lt,hpow4]
  have hrpow_N : (q : ℝ) ^ (-β_rect * (ν : ℝ)) ≤ ((N₁ + N : ℕ) : ℝ) ^ (-β_rect) := by
    have hltR : ((N₁ + N : ℕ) : ℝ) ≤ (q : ℝ) ^ (ν : ℝ) := by
      rw [Real.rpow_natCast]; exact_mod_cast le_of_lt hNsum_lt
    have hpos : (0 : ℝ) < ((N₁ + N : ℕ) : ℝ) := by exact_mod_cast hNsum_pos
    have h1 : ((q : ℝ) ^ (ν : ℝ)) ^ (-β_rect) ≤ ((N₁ + N : ℕ) : ℝ) ^ (-β_rect) := by
      rw [Real.rpow_neg (by positivity), Real.rpow_neg (le_of_lt hpos)]
      exact inv_anti₀ (Real.rpow_pos_of_pos hpos β_rect)
        (Real.rpow_le_rpow (le_of_lt hpos) hltR (le_of_lt hβr_pos))
    have h2 : ((q : ℝ) ^ (ν : ℝ)) ^ (-β_rect) = (q : ℝ) ^ (-β_rect * (ν : ℝ)) := by
      rw [← Real.rpow_mul (Nat.cast_nonneg q)]; congr 1; ring
    exact h2.symm.trans_le h1
  exact le_trans hnorm_le (mul_le_mul_of_nonneg_left hrpow_N (by positivity))

end
end UniformTM
