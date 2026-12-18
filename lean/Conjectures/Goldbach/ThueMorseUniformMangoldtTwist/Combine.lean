import Mathlib
import Conjectures.Goldbach.ThueMorseUniformMangoldtTwist.Hyper
import Conjectures.Goldbach.ThueMorseUniformMangoldtTwist.Single
import Conjectures.Goldbach.ThueMorseUniformMangoldtTwist.Vaughan

/- Adapted from MauduitRivat2010SumOfDigitsPrimesGelfond in goldbach-proofs,
   Apache-2.0, revision c16c29f20. Uniform linear twist and explicit binary rates. -/
open scoped BigOperators
open Finset
namespace UniformTM
noncomputable section

theorem uniform_large {q : ℕ} (hq : 2 ≤ q) (hq2 : q = 2) :
    ∃ N₀ : ℕ, ∀ (α : ℝ) (N : ℕ), N₀ ≤ N →
      ‖∑ n ∈ Finset.Icc 1 N, (ArithmeticFunction.vonMangoldt n : ℂ) * fDigit q α n‖ ≤
        (N : ℝ) ^ (1 - (47:ℝ)/200000) := by
  set η₂ : ℝ := 2/5
  let C₂ : ℝ := 2
  have hC₂_pos : 0 < C₂ := by norm_num [C₂]
  have hη₂_pos : 0 < η₂ := by norm_num [η₂]
  have hη₂_le1 : η₂ ≤ 1 := by norm_num [η₂]
  set θ₀ : ℝ := 9/100
  have hθ₀_pos : 0 < θ₀ := by norm_num [θ₀]
  have hθ₀_le : θ₀ ≤ 1/10 := by norm_num [θ₀]
  rcases type2_hyperbola_bound hq hq2 hθ₀_pos (by linarith) with ⟨σ₂, N₂, hσeq, hσ₂_pos, hσ₂_le, htype2⟩
  rcases divisor_card_le_rpow (ε := σ₂ / 40) (by positivity) with ⟨C_d, hCd_pos, hdiv_bd⟩
  set σ : ℝ := 47/200000
  have hσ_le64 : σ ≤ 1 / 64 := by norm_num [σ]
  have h2ge2 : (2 : ℕ) ≤ 2 := le_rfl

  rcases exists_rpow_ge h2ge2 (4 : ℝ) θ₀ hθ₀_pos with ⟨m₁, hm₁⟩
  rcases exists_poly_mul_rpow_le h2ge2 (12 : ℝ) (1 / 2) (by norm_num) 1 with ⟨m₂, hm₂⟩
  set A₁ : ℝ := 120 * (q : ℝ) * (2 * (q : ℝ) + 4) * (Real.sqrt C₂ + 1)
  rcases exists_poly_mul_rpow_le h2ge2 A₁ (η₂ / 40) (by positivity) 2 with ⟨m₃, hm₃⟩
  rcases exists_poly_mul_rpow_le h2ge2 (4 * C_d) (σ₂ / 40) (by positivity) 1 with ⟨m₄, hm₄⟩
  set m₀ : ℕ := max 4 (max (Nat.log 2 (N₂ + 1) + 1) (max m₁ (max m₂ (max m₃ m₄))))

  refine ⟨2^m₀, ?_⟩
  intro α N hN_ge
  have hL2_all : ∀ μ x : ℕ, ‖fHat q α μ x‖ ^ 2 ≤ C₂ * ((q^μ:ℕ) : ℝ) ^ (-η₂) := by
    intro μ x
    rw [hq2, twist_hat]
    exact decay μ _
  have hN1 : 1 ≤ N := le_trans (Nat.one_le_pow m₀ 2 (by norm_num)) hN_ge
  have hN2_le : 2 ≤ N := le_trans (show 2 ≤ 2 ^ m₀ from le_trans (by norm_num : 2 ≤ 2 ^ 4)
    (Nat.pow_le_pow_right (by norm_num) (le_max_left _ _))) hN_ge
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  have hNnn : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
  have hNge1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
  set J := Nat.log 2 N
  have hJ_ge_m0 : m₀ ≤ J := by
    have h1 : Nat.log 2 (2 ^ m₀) ≤ Nat.log 2 N := Nat.log_mono_right hN_ge
    rwa [Nat.log_pow (by norm_num) m₀] at h1
  have h2J_rpow : (2 : ℝ) ^ (J : ℝ) ≤ (N : ℝ) := by
    rw [Real.rpow_natCast]; exact_mod_cast Nat.pow_log_le_self 2 (by omega)
  have hN_rpow_ge : ∀ c : ℝ, 0 ≤ c → (2 : ℝ) ^ (c * (J : ℝ)) ≤ (N : ℝ) ^ c := by
    intro c hc
    calc (2 : ℝ) ^ (c * (J : ℝ)) = ((2 : ℝ) ^ (J : ℝ)) ^ c := by
          rw [← Real.rpow_mul (by norm_num)]; congr 1; ring
      _ ≤ (N : ℝ) ^ c := Real.rpow_le_rpow (by positivity) h2J_rpow hc
  have hN_rpow_neg : ∀ c : ℝ, 0 ≤ c → (N : ℝ) ^ (-c) ≤ (2 : ℝ) ^ (-c * (J : ℝ)) := by
    intro c hc
    rw [Real.rpow_neg hNnn, neg_mul, Real.rpow_neg (by norm_num)]
    exact inv_anti₀ (by positivity) (hN_rpow_ge c hc)
  have hlogN_le : Real.log (N : ℝ) ≤ ((J + 1 : ℕ) : ℝ) := by
    have hlt : (N : ℝ) < (2 : ℝ) ^ (J + 1) := by
      exact_mod_cast Nat.lt_pow_succ_log_self (by norm_num) N
    have h1 : Real.log (N : ℝ) ≤ Real.log ((2 : ℝ) ^ (J + 1)) :=
      Real.log_le_log hNpos (le_of_lt hlt)
    rw [Real.log_pow] at h1
    have hlog2_le : Real.log (2 : ℝ) ≤ 1 := le_trans (Real.log_le_sub_one_of_pos (by norm_num)) (by norm_num)
    nlinarith only [h1, hlog2_le, show (0 : ℝ) ≤ ((J + 1 : ℕ) : ℝ) by positivity]
  have hN_ge_N2 : N₂ ≤ N := by
    have h1 : Nat.log 2 (N₂ + 1) + 1 ≤ J :=
      le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hJ_ge_m0
    have h2 : N₂ + 1 < 2 ^ (Nat.log 2 (N₂ + 1) + 1) := Nat.lt_pow_succ_log_self (by norm_num) (N₂ + 1)
    have h3 : 2 ^ (Nat.log 2 (N₂ + 1) + 1) ≤ 2 ^ J := Nat.pow_le_pow_right (by norm_num) h1
    have h4 : 2 ^ J ≤ N := Nat.pow_log_le_self 2 (by omega)
    omega

  set U : ℕ := Nat.floor ((N : ℝ) ^ θ₀)
  have hNθ_ge4 : (4 : ℝ) ≤ (N : ℝ) ^ θ₀ :=
    le_trans (hm₁ J (le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hJ_ge_m0))
      (hN_rpow_ge θ₀ (le_of_lt hθ₀_pos))
  have hU1 : 1 ≤ U := Nat.le_floor (by norm_num; linarith only [hNθ_ge4])
  have hU_le : (U : ℝ) ≤ (N : ℝ) ^ θ₀ := Nat.floor_le (by positivity)
  have hU_ge : (N : ℝ) ^ θ₀ / 2 ≤ (U : ℝ) := by
    have h1 : (N : ℝ) ^ θ₀ - 1 < (U : ℝ) := Nat.sub_one_lt_floor _
    linarith only [hNθ_ge4, h1]
  have hUUN : U * U ≤ N := by
    have hR : ((U * U : ℕ) : ℝ) ≤ (N : ℝ) := by
      rw [Nat.cast_mul]
      calc (U : ℝ) * (U : ℝ) ≤ (N : ℝ) ^ θ₀ * (N : ℝ) ^ θ₀ :=
            mul_le_mul hU_le hU_le (Nat.cast_nonneg U) (by positivity)
        _ = (N : ℝ) ^ (2 * θ₀) := by rw [← Real.rpow_add hNpos]; congr 1; ring
        _ ≤ (N : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hNge1 (by norm_num [θ₀])
        _ = (N : ℝ) := Real.rpow_one _
    exact_mod_cast hR

  set lam : ℕ := Nat.log q (2 * N) + 1
  set Q : ℕ := q ^ lam
  have h2N_lt_Q : 2 * N < Q := Nat.lt_pow_succ_log_self (by omega) (2 * N)
  have hQ_le : Q ≤ 2 * q * N := by
    have h1 : q ^ Nat.log q (2 * N) ≤ 2 * N := Nat.pow_log_le_self q (by omega)
    dsimp only [Q, lam]
    rw [pow_succ]
    simpa only [mul_assoc, mul_comm, mul_left_comm] using Nat.mul_le_mul_right q h1
  set B₁ : ℝ := 10 * ((Nat.log 2 (Q + 1) + 2 : ℕ) : ℝ) * Real.sqrt C₂ * (Q : ℝ) *
      (Q : ℝ) ^ (-η₂ / 2)
  have hB₁_nn : 0 ≤ B₁ := by
    dsimp only [B₁]
    have : 0 ≤ (Q : ℝ) ^ (-η₂ / 2) := Real.rpow_nonneg (by positivity) _
    positivity
  have hType1 : ∀ d ∈ Finset.Icc 1 (U * U), ∀ M' ≤ N / d + 1,
      ‖∑ m ∈ range M', fDigit q α (d * m)‖ ≤ B₁ := by
    intro d hd M' hM'
    simp only [Finset.mem_Icc] at hd
    have hdM' : d * M' ≤ Q := by
      calc d * M' ≤ d * (N / d + 1) := Nat.mul_le_mul_left d hM'
        _ = d * (N / d) + d := by ring
        _ ≤ N + U * U := Nat.add_le_add (Nat.mul_div_le N d) hd.2
        _ ≤ 2 * N := by omega
        _ ≤ Q := le_of_lt h2N_lt_Q
    have hsingle := type1_single_bound hq α hd.1 hdM' (by omega) (le_of_lt hC₂_pos) hη₂_pos (hL2_all lam)
    exact hsingle

  have hvaugh := vaughan_sum_bound (fDigit q α) (fun n => by rw [norm_fDigit]) hU1 hU1 hUUN hB₁_nn hType1

  have hT0 : (U : ℝ) * Real.log (N : ℝ) ≤ (1 / 6) * (N : ℝ) ^ (1 - σ) := by
    have h1 : (U : ℝ) * Real.log (N : ℝ) ≤ ((J + 1 : ℕ) : ℝ) * (N : ℝ) ^ θ₀ := by
      calc (U : ℝ) * Real.log (N : ℝ) ≤ (N : ℝ) ^ θ₀ * ((J + 1 : ℕ) : ℝ) :=
            mul_le_mul hU_le hlogN_le (Real.log_nonneg hNge1) (by positivity)
        _ = _ := by ring
    have h2 : (N : ℝ) ^ θ₀ ≤ (N : ℝ) ^ (-(1 / 2 : ℝ)) * (N : ℝ) ^ (1 - σ) := by
      rw [← Real.rpow_add hNpos]
      exact Real.rpow_le_rpow_of_exponent_le hNge1 (by linarith only [hθ₀_le,hσ_le64])
    have hpoly := hm₂ J (le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _)
      (le_trans (le_max_right _ _) (le_max_right _ _)))) hJ_ge_m0)
    calc (U : ℝ) * Real.log (N : ℝ)
        ≤ ((J + 1 : ℕ) : ℝ) * ((N : ℝ) ^ (-(1 / 2 : ℝ)) * (N : ℝ) ^ (1 - σ)) :=
          le_trans h1 (mul_le_mul_of_nonneg_left h2 (by positivity))
      _ = (((J + 1 : ℕ) : ℝ) * (N : ℝ) ^ (-(1 / 2 : ℝ))) * (N : ℝ) ^ (1 - σ) := by ring
      _ ≤ (12 * ((J + 1 : ℕ) : ℝ) ^ 1 * (2 : ℝ) ^ (-(1 / 2 : ℝ) * (J : ℝ))) * (N : ℝ) ^ (1 - σ) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          have h3 := hN_rpow_neg (1 / 2) (by norm_num)
          have h4 : ((J + 1 : ℕ) : ℝ) ≤ 12 * ((J + 1 : ℕ) : ℝ) ^ 1 := by rw [pow_one]; linarith only [show (0 : ℝ) ≤ ((J + 1 : ℕ) : ℝ) by positivity]
          exact mul_le_mul h4 h3 (by positivity) (by positivity)
      _ ≤ (1 / 6) * (N : ℝ) ^ (1 - σ) := mul_le_mul_of_nonneg_right hpoly (by positivity)

  have hT1 : 3 * ((U * U : ℕ) : ℝ) * Real.log (N : ℝ) * (B₁ + 1) ≤ (1 / 6) * (N : ℝ) ^ (1 - σ) := by
    have hUU_le : ((U * U : ℕ) : ℝ) ≤ (N : ℝ) ^ (2 * θ₀) := by
      rw [Nat.cast_mul]
      calc (U : ℝ) * (U : ℝ) ≤ (N : ℝ) ^ θ₀ * (N : ℝ) ^ θ₀ :=
            mul_le_mul hU_le hU_le (Nat.cast_nonneg U) (by positivity)
        _ = (N : ℝ) ^ (2 * θ₀) := by rw [← Real.rpow_add hNpos]; congr 1; ring

    have hpow_QUU : (Q : ℝ) ^ (-η₂ / 2) ≤ (N : ℝ) ^ (-(1 / 2 * η₂)) := by
      rw [show -η₂ / 2 = -(1 / 2 * η₂) by ring, Real.rpow_neg (by positivity), Real.rpow_neg (by positivity)]
      exact inv_anti₀ (by positivity) (Real.rpow_le_rpow hNnn (by exact_mod_cast (by omega : N ≤ Q)) (by positivity))
    have hlog2Q : ((Nat.log 2 (Q + 1) + 2 : ℕ) : ℝ) ≤ (2 * (q : ℝ) + 4) * ((J + 1 : ℕ) : ℝ) := by
      have hq_le : q ≤ 2 ^ q := le_of_lt Nat.lt_two_pow_self
      have hN_lt : N < 2 ^ (J + 1) := Nat.lt_pow_succ_log_self (by norm_num) N
      have hQ1_lt : Q + 1 < 2 ^ (q + J + 3) := by
        have h1 : Q + 1 ≤ 2 * q * N + 1 := by omega
        have h2 : 2 * q * N + 1 < 2 * 2 ^ q * 2 ^ (J + 1) := by
          have h3 : q * N < 2 ^ q * 2 ^ (J + 1) := Nat.mul_lt_mul_of_le_of_lt hq_le hN_lt (by positivity)
          nlinarith only [h3]
        have h4 : 2 * 2 ^ q * 2 ^ (J + 1) = 2 ^ (q + J + 2) := by
          rw [← pow_succ', ← pow_add]; congr 1; omega
        have h5 : 2 ^ (q + J + 2) ≤ 2 ^ (q + J + 3) := Nat.pow_le_pow_right (by norm_num) (by omega)
        omega
      have hlog : Nat.log 2 (Q + 1) ≤ q + J + 2 := by
        have hlt := (Nat.log_lt_iff_lt_pow (by norm_num) (by omega)).mpr hQ1_lt
        omega
      have hnat : Nat.log 2 (Q + 1) + 2 ≤ (2 * q + 4) * (J + 1) := by nlinarith
      exact_mod_cast hnat
    have hB1_plus1 : B₁ + 1 ≤ 40 * (q : ℝ) * (2 * (q : ℝ) + 4) * (Real.sqrt C₂ + 1) *
        ((J + 1 : ℕ) : ℝ) * (N : ℝ) ^ (1 - 1 / 2 * η₂) := by
      have hQR_le : (Q : ℝ) ≤ 2 * (q : ℝ) * (N : ℝ) := by exact_mod_cast hQ_le
      have hB1_le : B₁ ≤ 20 * (q : ℝ) * (2 * (q : ℝ) + 4) * Real.sqrt C₂ *
          ((J + 1 : ℕ) : ℝ) * (N : ℝ) ^ (1 - 1 / 2 * η₂) := by
        dsimp only [B₁]
        have h1 : 10 * ((Nat.log 2 (Q + 1) + 2 : ℕ) : ℝ) * Real.sqrt C₂ * (Q : ℝ) *
              (Q : ℝ) ^ (-η₂ / 2) ≤
            10 * ((2 * (q : ℝ) + 4) * ((J + 1 : ℕ) : ℝ)) * Real.sqrt C₂ * (2 * (q : ℝ) * (N : ℝ)) *
              (N : ℝ) ^ (-(1 / 2 * η₂)) := by
          refine mul_le_mul ?_ hpow_QUU (Real.rpow_nonneg (by positivity) _) (by positivity)
          refine mul_le_mul ?_ hQR_le (Nat.cast_nonneg Q) (by positivity)
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlog2Q (by norm_num)) (Real.sqrt_nonneg _)
        have h2 : (N : ℝ) * (N : ℝ) ^ (-(1 / 2 * η₂)) = (N : ℝ) ^ (1 - 1 / 2 * η₂) := by
          conv_lhs => lhs; rw [← Real.rpow_one (N : ℝ)]
          rw [← Real.rpow_add hNpos, sub_eq_add_neg]
        calc _ ≤ _ := h1
          _ = 20 * (q : ℝ) * (2 * (q : ℝ) + 4) * Real.sqrt C₂ * ((J + 1 : ℕ) : ℝ) *
                ((N : ℝ) * (N : ℝ) ^ (-(1 / 2 * η₂))) := by ring
          _ = _ := by rw [h2]
      have h1_le : (1 : ℝ) ≤ 20 * (q : ℝ) * (2 * (q : ℝ) + 4) * 1 * ((J + 1 : ℕ) : ℝ) * (N : ℝ) ^ (1 - 1 / 2 * η₂) := by
        have hNpow : (1 : ℝ) ≤ (N : ℝ) ^ (1 - 1 / 2 * η₂) := Real.one_le_rpow hNge1 (by linarith only [hη₂_le1])
        have hJ1 : (1 : ℝ) ≤ ((J + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ J + 1)
        have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (by omega : 1 ≤ q)
        have h2q : (1 : ℝ) ≤ 2 * (q : ℝ) + 4 := by linarith only [hq1]
        have ha : (1 : ℝ) ≤ 20 * (q : ℝ) * (2 * (q : ℝ) + 4) * 1 := by nlinarith only [hq1,h2q]
        have hb : (1 : ℝ) ≤ ((J + 1 : ℕ) : ℝ) * (N : ℝ) ^ (1 - 1 / 2 * η₂) := one_le_mul_of_one_le_of_one_le hJ1 hNpow
        calc (1 : ℝ) ≤ (20 * (q : ℝ) * (2 * (q : ℝ) + 4) * 1) * (((J + 1 : ℕ) : ℝ) * (N : ℝ) ^ (1 - 1 / 2 * η₂)) :=
              one_le_mul_of_one_le_of_one_le ha hb
          _ = _ := by ring
      have hB1_le' : B₁ ≤ 20 * (q : ℝ) * (2 * (q : ℝ) + 4) * (Real.sqrt C₂ + 1) *
          ((J + 1 : ℕ) : ℝ) * (N : ℝ) ^ (1 - 1 / 2 * η₂) := by
        have : 0 ≤ 20 * (q : ℝ) * (2 * (q : ℝ) + 4) * 1 * ((J + 1 : ℕ) : ℝ) * (N : ℝ) ^ (1 - 1 / 2 * η₂) := by positivity
        linarith only [this, hB1_le]
      have h1_le' : (1 : ℝ) ≤ 20 * (q : ℝ) * (2 * (q : ℝ) + 4) * (Real.sqrt C₂ + 1) *
          ((J + 1 : ℕ) : ℝ) * (N : ℝ) ^ (1 - 1 / 2 * η₂) := by
        have : 0 ≤ 20 * (q : ℝ) * (2 * (q : ℝ) + 4) * Real.sqrt C₂ * ((J + 1 : ℕ) : ℝ) * (N : ℝ) ^ (1 - 1 / 2 * η₂) := by positivity
        linarith only [this,h1_le]
      linarith only [hB1_le',h1_le']
    have hcomb : 3 * ((U * U : ℕ) : ℝ) * Real.log (N : ℝ) * (B₁ + 1) ≤
        A₁ * ((J + 1 : ℕ) : ℝ) ^ 2 * (N : ℝ) ^ (-(η₂ / 40)) * (N : ℝ) ^ (1 - σ) := by
      have h1 : 3 * ((U * U : ℕ) : ℝ) * Real.log (N : ℝ) * (B₁ + 1) ≤
          3 * (N : ℝ) ^ (2 * θ₀) * ((J + 1 : ℕ) : ℝ) *
            (40 * (q : ℝ) * (2 * (q : ℝ) + 4) * (Real.sqrt C₂ + 1) * ((J + 1 : ℕ) : ℝ) * (N : ℝ) ^ (1 - 1 / 2 * η₂)) :=
        mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hUU_le (by norm_num)) hlogN_le
          (Real.log_nonneg hNge1) (by positivity)) hB1_plus1 (by positivity) (by positivity)
      have h2 : (N : ℝ) ^ (2 * θ₀) * (N : ℝ) ^ (1 - 1 / 2 * η₂) ≤ (N : ℝ) ^ (-(η₂ / 40)) * (N : ℝ) ^ (1 - σ) := by
        rw [← Real.rpow_add hNpos, ← Real.rpow_add hNpos]
        exact Real.rpow_le_rpow_of_exponent_le hNge1 (by norm_num [θ₀, η₂, σ])
      calc _ ≤ 3 * (N : ℝ) ^ (2 * θ₀) * ((J + 1 : ℕ) : ℝ) *
            (40 * (q : ℝ) * (2 * (q : ℝ) + 4) * (Real.sqrt C₂ + 1) * ((J + 1 : ℕ) : ℝ) * (N : ℝ) ^ (1 - 1 / 2 * η₂)) := h1
        _ = (A₁ * ((J + 1 : ℕ) : ℝ) ^ 2) * ((N : ℝ) ^ (2 * θ₀) * (N : ℝ) ^ (1 - 1 / 2 * η₂)) := by
            dsimp only [A₁]; ring
        _ ≤ (A₁ * ((J + 1 : ℕ) : ℝ) ^ 2) * ((N : ℝ) ^ (-(η₂ / 40)) * (N : ℝ) ^ (1 - σ)) :=
            mul_le_mul_of_nonneg_left h2 (by dsimp only [A₁]; positivity)
        _ = _ := by ring
    have hpoly := hm₃ J (le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _)
      (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))))) hJ_ge_m0)
    have hneg := hN_rpow_neg (η₂ / 40) (by positivity)
    calc _ ≤ (A₁ * ((J + 1 : ℕ) : ℝ) ^ 2 * (N : ℝ) ^ (-(η₂ / 40))) * (N : ℝ) ^ (1 - σ) := hcomb
      _ ≤ (A₁ * ((J + 1 : ℕ) : ℝ) ^ 2 * (2 : ℝ) ^ (-(η₂ / 40) * (J : ℝ))) * (N : ℝ) ^ (1 - σ) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hneg (by dsimp only [A₁]; positivity)) (by positivity)
      _ ≤ (1 / 6) * (N : ℝ) ^ (1 - σ) := mul_le_mul_of_nonneg_right hpoly (by positivity)

  have hT2 :
      ‖∑ k ∈ Finset.Ioc U (N / U), (ArithmeticFunction.vonMangoldt k : ℂ) *
        ∑ l ∈ Finset.Ioc U (N / k),
          ((∑ d ∈ l.divisors.filter (· ≤ U), (ArithmeticFunction.moebius d : ℤ) : ℤ) : ℂ) * fDigit q α (k * l)‖ ≤
      (1 / 6) * (N : ℝ) ^ (1 - σ) := by
    have hlogN_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
    set A_max : ℝ := Real.log (N : ℝ)
    set B_max : ℝ := C_d * (N : ℝ) ^ (σ₂ / 40)
    have hBmax_pos : 0 < B_max := by positivity
    let a : ℕ → ℂ := fun k => if k ≤ N then (ArithmeticFunction.vonMangoldt k : ℂ) / (A_max : ℂ) else 0
    let b : ℕ → ℂ := fun l =>
      if l ≤ N then ((∑ d ∈ l.divisors.filter (· ≤ U), (ArithmeticFunction.moebius d : ℤ) : ℤ) : ℂ) / (B_max : ℂ) else 0
    have ha : ∀ k, ‖a k‖ ≤ 1 := by
      intro k; dsimp only [a]; split_ifs with hk
      · rw [norm_div, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
          abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg, abs_of_pos hlogN_pos, div_le_one hlogN_pos]
        by_cases hk0 : k = 0
        · subst hk0; rw [ArithmeticFunction.map_zero]; exact le_of_lt hlogN_pos
        · exact le_trans ArithmeticFunction.vonMangoldt_le_log
            (Real.log_le_log (by exact_mod_cast (by omega : 0 < k)) (by exact_mod_cast hk))
      · simp
    have hb : ∀ l, ‖b l‖ ≤ 1 := by
      intro l; dsimp only [b]; split_ifs with hl
      · rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hBmax_pos, div_le_one hBmax_pos]
        by_cases hl0 : l = 0
        · subst hl0; simp [le_of_lt hBmax_pos]
        · have hmu_sum : ‖((∑ d ∈ l.divisors.filter (· ≤ U), (ArithmeticFunction.moebius d : ℤ) : ℤ) : ℂ)‖ ≤
              (l.divisors.card : ℝ) := by
            rw [Int.cast_sum]
            calc _ ≤ ∑ d ∈ l.divisors.filter (· ≤ U), ‖((ArithmeticFunction.moebius d : ℤ) : ℂ)‖ := norm_sum_le _ _
              _ ≤ ∑ _d ∈ l.divisors.filter (· ≤ U), (1 : ℝ) := Finset.sum_le_sum fun d _ => by
                    rw [Complex.norm_intCast]; exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := d))
              _ = ((l.divisors.filter (· ≤ U)).card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_one]
              _ ≤ (l.divisors.card : ℝ) := by exact_mod_cast Finset.card_filter_le _ _
          have hdiv := hdiv_bd l (by omega)
          have hl_rpow : (l : ℝ) ^ (σ₂ / 40) ≤ (N : ℝ) ^ (σ₂ / 40) :=
            Real.rpow_le_rpow (Nat.cast_nonneg l) (by exact_mod_cast hl) (by positivity)
          exact le_trans hmu_sum (le_trans hdiv (mul_le_mul_of_nonneg_left hl_rpow (le_of_lt hCd_pos)))
      · simp
    have hfactor :
        ∑ k ∈ Finset.Ioc U (N / U), (ArithmeticFunction.vonMangoldt k : ℂ) *
          ∑ l ∈ Finset.Ioc U (N / k),
            ((∑ d ∈ l.divisors.filter (· ≤ U), (ArithmeticFunction.moebius d : ℤ) : ℤ) : ℂ) * fDigit q α (k * l) =
        ((A_max : ℂ) * (B_max : ℂ)) *
          ∑ k ∈ Finset.Ioc U (N / U), a k * ∑ l ∈ Finset.Ioc U (N / k), b l * fDigit q α (k * l) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk => ?_
      simp only [Finset.mem_Ioc] at hk
      have hkN : k ≤ N := le_trans hk.2 (Nat.div_le_self N U)
      rw [Finset.mul_sum, ← mul_assoc, Finset.mul_sum]
      refine Finset.sum_congr rfl fun l hl => ?_
      simp only [Finset.mem_Ioc] at hl
      have hlN : l ≤ N := le_trans hl.2 (Nat.div_le_self N k)
      simp only [a, b, hkN, hlN, ite_true]
      have hAne : (A_max : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hlogN_pos)
      have hBne : (B_max : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hBmax_pos)
      field_simp [hAne, hBne]
    rw [hfactor, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hlogN_pos, abs_of_pos hBmax_pos]
    have ht2 := htype2 α a b ha hb N U U hN_ge_N2 hU_ge hU_ge hU1 hU1 hUUN
    have hpoly := hm₄ J (le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
      (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))))) hJ_ge_m0)
    have hneg := hN_rpow_neg (σ₂ / 40) (by positivity)
    calc A_max * B_max * ‖∑ k ∈ Finset.Ioc U (N / U), a k * ∑ l ∈ Finset.Ioc U (N / k), b l * fDigit q α (k * l)‖
        ≤ A_max * B_max * (N : ℝ) ^ (1 - σ₂) := mul_le_mul_of_nonneg_left ht2 (by positivity)
      _ = Real.log (N : ℝ) * C_d * ((N : ℝ) ^ (σ₂ / 40) * (N : ℝ) ^ (1 - σ₂)) := by dsimp only [A_max, B_max]; ring
      _ ≤ ((J + 1 : ℕ) : ℝ) * C_d * ((N : ℝ) ^ (-(σ₂ / 40)) * (N : ℝ) ^ (1 - σ)) := by
          refine mul_le_mul (mul_le_mul_of_nonneg_right hlogN_le (le_of_lt hCd_pos)) ?_ (by positivity) (by positivity)
          rw [← Real.rpow_add hNpos, ← Real.rpow_add hNpos]
          exact Real.rpow_le_rpow_of_exponent_le hNge1 (by norm_num [hσeq, θ₀, σ])
      _ ≤ (4 * C_d * ((J + 1 : ℕ) : ℝ) ^ 1 * (2 : ℝ) ^ (-(σ₂ / 40) * (J : ℝ))) * (N : ℝ) ^ (1 - σ) := by
          have h1 : ((J + 1 : ℕ) : ℝ) * C_d * (N : ℝ) ^ (-(σ₂ / 40)) ≤
              4 * C_d * ((J + 1 : ℕ) : ℝ) ^ 1 * (2 : ℝ) ^ (-(σ₂ / 40) * (J : ℝ)) := by
            rw [pow_one]
            have h2 : ((J + 1 : ℕ) : ℝ) * C_d ≤ 4 * C_d * ((J + 1 : ℕ) : ℝ) := by
              nlinarith only [hCd_pos, show (0 : ℝ) ≤ ((J + 1 : ℕ) : ℝ) by positivity]
            exact mul_le_mul h2 hneg (by positivity) (by positivity)
          calc ((J + 1 : ℕ) : ℝ) * C_d * ((N : ℝ) ^ (-(σ₂ / 40)) * (N : ℝ) ^ (1 - σ))
              = (((J + 1 : ℕ) : ℝ) * C_d * (N : ℝ) ^ (-(σ₂ / 40))) * (N : ℝ) ^ (1 - σ) := by ring
            _ ≤ _ := mul_le_mul_of_nonneg_right h1 (by positivity)
      _ ≤ (1 / 6) * (N : ℝ) ^ (1 - σ) := mul_le_mul_of_nonneg_right hpoly (by positivity)
  have hpow_nn : 0 ≤ (N : ℝ) ^ (1 - σ) := by positivity
  refine hvaugh.trans ((add_le_add (add_le_add hT0 hT1) hT2).trans ?_)
  generalize (N:ℝ) ^ (1 - σ) = y at hpow_nn ⊢
  linarith only [hpow_nn]

end
end UniformTM
