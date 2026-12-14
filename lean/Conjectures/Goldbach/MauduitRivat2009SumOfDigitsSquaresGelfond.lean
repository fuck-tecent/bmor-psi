import Mathlib
import Conjectures.Goldbach.MauduitRivat2009SumOfDigitsSquaresGelfond.FourierDigits
import Conjectures.Goldbach.MauduitRivat2009SumOfDigitsSquaresGelfond.CosetL2
import Conjectures.Goldbach.MauduitRivat2009SumOfDigitsSquaresGelfond.CarryAndWeyl
import Conjectures.Goldbach.MauduitRivat2009SumOfDigitsSquaresGelfond.LinearizedSum

open scoped BigOperators
open Finset

namespace MauduitRivat2009

noncomputable section

private lemma poly_mul_exp_decay_small {q : ℕ} (hq : 2 ≤ q) (k : ℕ) {C c : ℝ}
    (hC : 0 ≤ C) (hc : 0 < c) :
    ∀ ε : ℝ, 0 < ε →
      ∃ ν₀ : ℕ, 1 ≤ ν₀ ∧
        ∀ ν : ℕ, ν₀ ≤ ν →
          C * (((ν + 1 : ℕ) : ℝ) ^ k) * ((q : ℝ) ^ (-c * (ν : ℝ))) ≤ ε := by
  intro ε hε
  have hqR_gt1 : (1 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 1 < q)
  have hqR_pos : (0 : ℝ) < (q : ℝ) := by linarith
  have hlogq_pos : 0 < Real.log (q : ℝ) := Real.log_pos hqR_gt1
  set a : ℝ := c * Real.log (q : ℝ)
  have ha_pos : 0 < a := mul_pos hc hlogq_pos
  set K : ℝ := C * (2 : ℝ) ^ k * ((((k + 1 : ℕ) : ℝ) / a) ^ (k + 1))
  have hK_nn : 0 ≤ K := by positivity
  refine ⟨max 1 (Nat.ceil (K / ε) + 1), le_max_left _ _, ?_⟩
  intro ν hν
  have hν1 : 1 ≤ ν := le_trans (le_max_left _ _) hν
  have hν_pos : (0 : ℝ) < (ν : ℝ) := by positivity
  set y : ℝ := a * (ν : ℝ) / ((k + 1 : ℕ) : ℝ)
  have hy_nn : 0 ≤ y := by positivity
  have hy_pow_le : y ^ (k + 1) ≤ (q : ℝ) ^ (c * (ν : ℝ)) := by
    have h1 : y ≤ Real.exp y := by linarith [Real.add_one_le_exp y]
    have h2 : y ^ (k + 1) ≤ (Real.exp y) ^ (k + 1) := pow_le_pow_left₀ hy_nn h1 (k + 1)
    have h3 : (Real.exp y) ^ (k + 1) = Real.exp (a * (ν : ℝ)) := by
      rw [← Real.exp_nat_mul]
      congr 1
      have hk1 : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      simp only [y]
      field_simp [hk1]
    have h4 : (q : ℝ) ^ (c * (ν : ℝ)) = Real.exp (a * (ν : ℝ)) := by
      rw [Real.rpow_def_of_pos hqR_pos]
      congr 1; simp only [a]; ring
    linarith
  have hqpow_pos : (0 : ℝ) < (q : ℝ) ^ (c * (ν : ℝ)) := Real.rpow_pos_of_pos hqR_pos _
  have hdecay : (q : ℝ) ^ (-c * (ν : ℝ)) ≤
      ((((k + 1 : ℕ) : ℝ) / a) ^ (k + 1)) / ((ν : ℝ) ^ (k + 1)) := by
    have hneg : (q : ℝ) ^ (-c * (ν : ℝ)) = ((q : ℝ) ^ (c * (ν : ℝ)))⁻¹ := by
      rw [neg_mul, Real.rpow_neg (le_of_lt hqR_pos)]
    rw [hneg]
    have hy_pos : 0 < y := by positivity
    have hinv : ((q : ℝ) ^ (c * (ν : ℝ)))⁻¹ ≤ (y ^ (k + 1))⁻¹ :=
      inv_anti₀ (pow_pos hy_pos (k + 1)) hy_pow_le
    have hy_inv : (y ^ (k + 1))⁻¹ = ((((k + 1 : ℕ) : ℝ) / a) ^ (k + 1)) / ((ν : ℝ) ^ (k + 1)) := by
      simp only [y]
      rw [div_pow, mul_pow, inv_div, div_pow, div_div]
    rwa [hy_inv] at hinv
  have hν_plus : ((ν + 1 : ℕ) : ℝ) ^ k ≤ (2 : ℝ) ^ k * (ν : ℝ) ^ k := by
    have h1 : ((ν + 1 : ℕ) : ℝ) ≤ 2 * (ν : ℝ) := by
      have : ν + 1 ≤ 2 * ν := by omega
      exact_mod_cast this
    calc ((ν + 1 : ℕ) : ℝ) ^ k ≤ (2 * (ν : ℝ)) ^ k := pow_le_pow_left₀ (by positivity) h1 k
      _ = (2 : ℝ) ^ k * (ν : ℝ) ^ k := mul_pow _ _ _
  have hprod : C * (((ν + 1 : ℕ) : ℝ) ^ k) * ((q : ℝ) ^ (-c * (ν : ℝ))) ≤ K / (ν : ℝ) := by
    have h1 : C * (((ν + 1 : ℕ) : ℝ) ^ k) * ((q : ℝ) ^ (-c * (ν : ℝ))) ≤
        C * ((2 : ℝ) ^ k * (ν : ℝ) ^ k) *
          (((((k + 1 : ℕ) : ℝ) / a) ^ (k + 1)) / ((ν : ℝ) ^ (k + 1))) := by
      have hsub1 : C * (((ν + 1 : ℕ) : ℝ) ^ k) ≤ C * ((2 : ℝ) ^ k * (ν : ℝ) ^ k) :=
        mul_le_mul_of_nonneg_left hν_plus hC
      calc _ ≤ C * ((2 : ℝ) ^ k * (ν : ℝ) ^ k) * ((q : ℝ) ^ (-c * (ν : ℝ))) :=
              mul_le_mul_of_nonneg_right hsub1 (Real.rpow_nonneg (le_of_lt hqR_pos) _)
        _ ≤ _ := mul_le_mul_of_nonneg_left hdecay (by positivity)
    have heq : C * ((2 : ℝ) ^ k * (ν : ℝ) ^ k) *
          (((((k + 1 : ℕ) : ℝ) / a) ^ (k + 1)) / ((ν : ℝ) ^ (k + 1))) = K / (ν : ℝ) := by
      simp only [K, pow_succ]
      field_simp [ne_of_gt hν_pos]
    linarith
  have hKdiv : K / (ν : ℝ) ≤ ε := by
    rw [div_le_iff₀ hν_pos]
    have hceil : K / ε ≤ (ν : ℝ) := by
      have h1 : Nat.ceil (K / ε) ≤ ν := le_trans (Nat.le_succ _) (le_trans (le_max_right _ _) hν)
      exact le_trans (Nat.le_ceil _) (by exact_mod_cast h1)
    have hmul := mul_le_mul_of_nonneg_left hceil (le_of_lt hε)
    have hsimp : ε * (K / ε) = K := mul_div_cancel₀ K (ne_of_gt hε)
    linarith
  exact le_trans hprod hKdiv

private lemma Icc_sum_sub_range_sum (g : ℕ → ℂ) {N : ℕ} (hN : 1 ≤ N) :
    (∑ n ∈ Finset.Icc 1 N, g n) - (∑ n ∈ range N, g n) = g N - g 0 := by
  have h1 : Finset.Icc 1 N = insert N (Finset.Ico 1 N) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ico]; omega
  have h2 : range N = insert 0 (Finset.Ico 1 N) := by
    ext x; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
  have hNnot : N ∉ Finset.Ico 1 N := by simp
  have h0not : (0 : ℕ) ∉ Finset.Ico 1 N := by simp
  rw [h1, h2, Finset.sum_insert hNnot, Finset.sum_insert h0not]
  ring

private lemma Nat.log2_pow_add_one_le {q μ : ℕ} (hq : 2 ≤ q) :
    Nat.log 2 (q ^ μ + 1) ≤ q * (μ + 1) := by
  have hq_le_2q : q ≤ 2 ^ q := le_of_lt (Nat.lt_two_pow_self (n := q))
  have h1 : q ^ μ + 1 ≤ 2 ^ (q * (μ + 1)) := by
    have hq_pos : 1 ≤ q ^ μ := Nat.one_le_pow μ q (by omega)
    have h2 : q ^ μ + 1 ≤ q ^ (μ + 1) := by
      rw [pow_succ]; nlinarith
    have h3 : q ^ (μ + 1) ≤ (2 ^ q) ^ (μ + 1) := Nat.pow_le_pow_left hq_le_2q (μ + 1)
    rw [← pow_mul] at h3
    exact le_trans h2 h3
  have hlog := Nat.log_mono_right (b := 2) h1
  rwa [Nat.log_pow (by norm_num : 1 < 2)] at hlog

private lemma norm_le_add_sub (a b : ℂ) : ‖a‖ ≤ ‖b‖ + ‖a - b‖ := by
  simpa only [add_sub_cancel] using norm_add_le b (a - b)

set_option maxHeartbeats 800000 in
private lemma exp_sum_squares_fixed_scale {q : ℕ} (hq : 2 ≤ q) (α : ℝ)
    {δ₁ C₂ η₂ β : ℝ} (hδ₁_pos : 0 < δ₁) (hδ₁_le1 : δ₁ ≤ 1)
    (hC₂_pos : 0 < C₂) (hη₂_pos : 0 < η₂)
    (hβ_pos : 0 < β) (hβ_16 : β ≤ 1 / 16) (hβ_δ : β ≤ δ₁ / 32) (hβ_η : β ≤ δ₁ * η₂ / 64)
    (hL1 : ∀ μ : ℕ, ∑ h ∈ range (q ^ μ), ‖fHat q α μ (h : ℤ)‖ ≤
      (q : ℝ) * ((q ^ μ : ℕ) : ℝ) ^ ((1 - δ₁) / 2))
    (hL2 : ∀ (μ w h₀ : ℕ), w ∣ q ^ μ → 1 ≤ w →
      ∑ x ∈ (range (q ^ μ)).filter (fun x => x % w = h₀ % w),
        ‖fHat q α μ (x : ℤ)‖ ^ 2 ≤ C₂ * (w : ℝ) ^ (-η₂))
    {N : ℕ} (hN_pos : 1 ≤ N)
    (hν_100 : 100 ≤ Nat.log q N + 1)
    (hβν : 20 ≤ β * ((Nat.log q N + 1 : ℕ) : ℝ)) :
    let ν := Nat.log q N + 1
    let c_min := min β (min (δ₁ / 4) (δ₁ * η₂ / 8))
    let C_tot : ℝ :=
      2 * (q : ℝ) + 8 * (q : ℝ) + 1152 * (q : ℝ) +
      1536 * (q : ℝ) * (2 + Real.log (q : ℝ)) +
      8 * (q : ℝ) ^ 4 * (3 + Real.log (q : ℝ)) +
      4 * (q : ℝ) ^ (q + 3) +
      192 * C₂ * (q : ℝ) ^ (q + 3) * ((q + 2 : ℕ) : ℝ) * (q : ℝ) ^ η₂
    ‖∑ n ∈ range N, fDigit q α (n ^ 2)‖ ≤
      ((q : ℝ) * (q : ℝ) ^ (-c_min * (ν : ℝ)) +
        Real.sqrt (C_tot * (((ν + 1 : ℕ) : ℝ) ^ (q + 2)) * (q : ℝ) ^ (-c_min * (ν : ℝ)))) *
      (N : ℝ) := by
  intro ν c_min C_tot
  have hqR_gt1 : (1 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 1 < q)
  have hqR_pos : (0 : ℝ) < (q : ℝ) := by linarith
  have hqR_ge1 : (1 : ℝ) ≤ (q : ℝ) := le_of_lt hqR_gt1
  have hlogq_pos : 0 < Real.log (q : ℝ) := Real.log_pos hqR_gt1
  have hc_pos : 0 < c_min := lt_min hβ_pos (lt_min (by linarith) (by positivity))
  have hc_le_β : c_min ≤ β := min_le_left _ _
  have hc_le_δ : c_min ≤ δ₁ / 4 := le_trans (min_le_right _ _) (min_le_left _ _)
  have hc_le_η : c_min ≤ δ₁ * η₂ / 8 := le_trans (min_le_right _ _) (min_le_right _ _)
  have hN_ge_pow : q ^ (ν - 1) ≤ N := by
    have : ν - 1 = Nat.log q N := by omega
    rw [this]; exact Nat.pow_log_le_self q (by omega)
  have hN_lt_pow : N < q ^ ν := Nat.lt_pow_succ_log_self (by omega : 1 < q) N
  -- Define scales ρ, κ, lam = 2 * μ, Q, R, M, N', H, D
  set ρ : ℕ := Nat.floor (β * (ν : ℝ))
  set κ : ℕ := if (ν + ρ + ρ) % 2 = 0 then ρ else ρ + 1
  set lam : ℕ := ν + ρ + κ
  set μ : ℕ := lam / 2
  have hlam_even : 2 * μ = lam := by
    have hmod : lam % 2 = 0 := by
      simp only [lam, κ]
      split_ifs with h <;> omega
    omega
  have hρ_ge20 : 20 ≤ ρ := Nat.le_floor (by exact_mod_cast hβν)
  have hρ_leR : (ρ : ℝ) ≤ β * (ν : ℝ) := Nat.floor_le (by positivity)
  have hρ_gtR : β * (ν : ℝ) - 1 < (ρ : ℝ) := by
    have := Nat.lt_floor_add_one (β * (ν : ℝ))
    linarith
  have hκ_ge_ρ : ρ ≤ κ := by simp only [κ]; split_ifs <;> omega
  have hκ_le_ρ1 : κ ≤ ρ + 1 := by simp only [κ]; split_ifs <;> omega
  have hκ_ge20 : 20 ≤ κ := le_trans hρ_ge20 hκ_ge_ρ
  have hκ_leR : (κ : ℝ) ≤ β * (ν : ℝ) + 1 := by
    have : (κ : ℝ) ≤ (ρ : ℝ) + 1 := by exact_mod_cast hκ_le_ρ1
    linarith
  have hκ_gtR : β * (ν : ℝ) - 1 < (κ : ℝ) := by
    have : (ρ : ℝ) ≤ (κ : ℝ) := by exact_mod_cast hκ_ge_ρ
    linarith
  have hρ_le_ν16 : 16 * ρ ≤ ν := by
    have h1 : 16 * (ρ : ℝ) ≤ (ν : ℝ) := by nlinarith
    exact_mod_cast h1
  have hμ_ge_half : (ν : ℝ) / 2 ≤ (μ : ℝ) := by
    have hnat : ν ≤ 2 * μ := by omega
    have hR : (ν : ℝ) ≤ 2 * (μ : ℝ) := by exact_mod_cast hnat
    linarith
  have hμ_le_58 : (μ : ℝ) ≤ (5 / 8 : ℝ) * (ν : ℝ) := by
    have hnat : 2 * μ = ν + ρ + κ := hlam_even
    have hR : 2 * (μ : ℝ) = (ν : ℝ) + (ρ : ℝ) + (κ : ℝ) := by exact_mod_cast hnat
    have hνR : (100 : ℝ) ≤ (ν : ℝ) := by exact_mod_cast hν_100
    nlinarith
  have hμ_lt_ν : μ + 2 ≤ ν - 1 := by
    have h1 : 8 * (μ : ℝ) ≤ 5 * (ν : ℝ) := by linarith
    have hnat : 8 * μ ≤ 5 * ν := by exact_mod_cast h1
    omega
  set Q : ℕ := q ^ μ
  set R : ℕ := q ^ ρ
  set M : ℕ := N / Q
  set N' : ℕ := M * Q
  have hQpos : 0 < Q := pow_pos (by omega) μ
  have hRpos : 0 < R := pow_pos (by omega) ρ
  have hQposR : (0 : ℝ) < Q := by positivity
  have h4Q_le_N : 4 * Q ≤ N := by
    have h1 : 4 ≤ q ^ 2 := by nlinarith
    have h2 : q ^ 2 * Q ≤ q ^ (ν - 1) := by
      have : q ^ 2 * Q = q ^ (μ + 2) := by rw [pow_add]; ring
      rw [this]
      exact Nat.pow_le_pow_right (by omega) hμ_lt_ν
    nlinarith
  have hM_ge4 : 4 ≤ M := (Nat.le_div_iff_mul_le hQpos).mpr (by linarith)
  have hM1 : 1 ≤ M := by omega
  have hN'_le_N : N' ≤ N := by change M * Q ≤ N; rw [mul_comm]; exact Nat.mul_div_le N Q
  have hN_sub_N' : N - N' < Q := by
    have hdm := Nat.div_add_mod N Q
    have hmod := Nat.mod_lt N hQpos
    change Q * M + N % Q = N at hdm
    have hN'eq : N' = Q * M := mul_comm M Q
    omega
  have hN'_ge_half : q ^ (ν - 1) ≤ 2 * N' := by
    have : N ≤ N' + Q := by omega
    omega
  have hN'_pos : 1 ≤ N' := by
    have : 1 ≤ q ^ (ν - 1) := Nat.one_le_pow _ _ (by omega)
    omega
  have hN'_posR : (0 : ℝ) < N' := by positivity
  have hinv_N' : (1 : ℝ) / (N' : ℝ) ≤ 2 * (q : ℝ) * (q : ℝ) ^ (-(ν : ℝ)) := by
    have hq_pow : q ^ ν = q * q ^ (ν - 1) := by
      have : ν = (ν - 1) + 1 := by omega
      conv_lhs => rw [this, pow_succ, mul_comm]
    have hnat : q ^ ν ≤ 2 * q * N' := by rw [hq_pow]; nlinarith
    have hR : ((q : ℝ) ^ ν) ≤ 2 * (q : ℝ) * (N' : ℝ) := by exact_mod_cast hnat
    have hqν_eq : (q : ℝ) ^ (-(ν : ℝ)) = ((q : ℝ) ^ ν)⁻¹ := by
      rw [Real.rpow_neg (le_of_lt hqR_pos), Real.rpow_natCast]
    rw [hqν_eq, div_le_iff₀ hN'_posR]
    have hqν_pos : (0 : ℝ) < (q : ℝ) ^ ν := by positivity
    calc (1 : ℝ) = ((q : ℝ) ^ ν)⁻¹ * (q : ℝ) ^ ν := (inv_mul_cancel₀ (ne_of_gt hqν_pos)).symm
      _ ≤ ((q : ℝ) ^ ν)⁻¹ * (2 * (q : ℝ) * (N' : ℝ)) :=
          mul_le_mul_of_nonneg_left hR (le_of_lt (inv_pos.mpr hqν_pos))
      _ = 2 * (q : ℝ) * ((q : ℝ) ^ ν)⁻¹ * (N' : ℝ) := by ring
  have hMQ : M ≤ Q := by
    have hQ2 : Q * Q = q ^ lam := by rw [← pow_add, ← two_mul, hlam_even]
    have h1 : M * Q < Q * Q := by
      have h2 : q ^ ν ≤ q ^ lam := Nat.pow_le_pow_right (by omega) (by omega)
      omega
    exact le_of_lt (Nat.lt_of_mul_lt_mul_right h1)
  have hR_le_N' : R ≤ N' := by
    have hρ_le_μ : ρ ≤ μ := by omega
    have h1 : R ≤ Q := Nat.pow_le_pow_right (by omega) hρ_le_μ
    have h2 : Q ≤ M * Q := Nat.le_mul_of_pos_left Q (by omega)
    exact le_trans h1 h2
  -- Step A: Tail bound ‖∑_{range N} - ∑_{range N'}‖ ≤ Q ≤ q * q^(-c_min * ν) * N
  have htail : ‖∑ n ∈ range N, fDigit q α (n ^ 2)‖ ≤
      ‖∑ n ∈ range N', fDigit q α (n ^ 2)‖ + (q : ℝ) * (q : ℝ) ^ (-c_min * (ν : ℝ)) * (N : ℝ) := by
    have hdiff_eq : (∑ n ∈ range N, fDigit q α (n ^ 2)) - (∑ n ∈ range N', fDigit q α (n ^ 2)) =
        ∑ n ∈ Finset.Ico N' N, fDigit q α (n ^ 2) := by
      have hu : range N = range N' ∪ Finset.Ico N' N := by
        ext x; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
      have hd : Disjoint (range N') (Finset.Ico N' N) := by
        rw [Finset.disjoint_left]; intro x hx1 hx2
        simp only [Finset.mem_range, Finset.mem_Ico] at hx1 hx2; omega
      rw [hu, Finset.sum_union hd]; ring
    have hdiff_norm : ‖(∑ n ∈ range N, fDigit q α (n ^ 2)) - (∑ n ∈ range N', fDigit q α (n ^ 2))‖ ≤ (Q : ℝ) := by
      rw [hdiff_eq]
      calc ‖∑ n ∈ Finset.Ico N' N, fDigit q α (n ^ 2)‖
          ≤ ∑ n ∈ Finset.Ico N' N, ‖fDigit q α (n ^ 2)‖ := norm_sum_le _ _
        _ = ((N - N' : ℕ) : ℝ) := by simp [norm_fDigit]
        _ ≤ (Q : ℝ) := by exact_mod_cast (le_of_lt hN_sub_N')
    have hQ_le : (Q : ℝ) ≤ (q : ℝ) * (q : ℝ) ^ (-c_min * (ν : ℝ)) * (N : ℝ) := by
      have hN_geR : (q : ℝ) ^ ((ν : ℝ) - 1) ≤ (N : ℝ) := by
        have h1 : ((q ^ (ν - 1) : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN_ge_pow
        rw [Nat.cast_pow, ← Real.rpow_natCast] at h1
        have hcast : ((ν - 1 : ℕ) : ℝ) = (ν : ℝ) - 1 := by
          rw [Nat.cast_sub (by omega : 1 ≤ ν), Nat.cast_one]
        rwa [hcast] at h1
      have hexp : (μ : ℝ) ≤ 1 + (-c_min * (ν : ℝ)) + ((ν : ℝ) - 1) := by
        have : c_min ≤ 3 / 8 := by linarith
        nlinarith
      calc (Q : ℝ) = (q : ℝ) ^ (μ : ℝ) := by rw [Nat.cast_pow, Real.rpow_natCast]
        _ ≤ (q : ℝ) ^ (1 + (-c_min * (ν : ℝ)) + ((ν : ℝ) - 1)) :=
            Real.rpow_le_rpow_of_exponent_le hqR_ge1 hexp
        _ = (q : ℝ) * (q : ℝ) ^ (-c_min * (ν : ℝ)) * (q : ℝ) ^ ((ν : ℝ) - 1) := by
            rw [Real.rpow_add hqR_pos, Real.rpow_add hqR_pos, Real.rpow_one]
        _ ≤ (q : ℝ) * (q : ℝ) ^ (-c_min * (ν : ℝ)) * (N : ℝ) :=
            mul_le_mul_of_nonneg_left hN_geR (by positivity)
    have htri := norm_le_add_sub (∑ n ∈ range N, fDigit q α (n ^ 2))
      (∑ n ∈ range N', fDigit q α (n ^ 2))
    linarith
  -- Step B: Bound ‖∑ n ∈ range N', fDigit q α (n ^ 2)‖ ^ 2 / N' ^ 2 ≤ C_tot * (ν+1)^(q+2) * q^(-c_min * ν)
  set H : ℕ := q ^ κ / 18
  set D : ℝ := (Q : ℝ) ^ (δ₁ / 2)
  have hD_pos : 0 < D := Real.rpow_pos_of_pos hQposR _
  have hqκ_ge36 : 36 ≤ q ^ κ := by
    have h1 : 2 ^ 20 ≤ q ^ κ := le_trans (Nat.pow_le_pow_left hq 20) (Nat.pow_le_pow_right (by omega) hκ_ge20)
    omega
  have hH_ge1 : 1 ≤ H := Nat.div_pos (by omega) (by norm_num)
  have hH_posR : (0 : ℝ) < H := by positivity
  have h36H_ge : q ^ κ ≤ 36 * H := by
    have hdm := Nat.div_add_mod (q ^ κ) 18
    have hmod := Nat.mod_lt (q ^ κ) (by norm_num : 0 < 18)
    change 18 * H + q ^ κ % 18 = q ^ κ at hdm
    omega
  have h18H_le : 18 * H ≤ q ^ κ := Nat.mul_div_le (q ^ κ) 18
  have hinv_H : (1 : ℝ) / (H : ℝ) ≤ 36 * (q : ℝ) ^ (-(κ : ℝ)) := by
    have hR : ((q : ℝ) ^ κ) ≤ 36 * (H : ℝ) := by exact_mod_cast h36H_ge
    have hqκ_eq : (q : ℝ) ^ (-(κ : ℝ)) = ((q : ℝ) ^ κ)⁻¹ := by
      rw [Real.rpow_neg (le_of_lt hqR_pos), Real.rpow_natCast]
    rw [hqκ_eq, div_le_iff₀ hH_posR]
    have hqκ_pos : (0 : ℝ) < (q : ℝ) ^ κ := by positivity
    calc (1 : ℝ) = ((q : ℝ) ^ κ)⁻¹ * (q : ℝ) ^ κ := (inv_mul_cancel₀ (ne_of_gt hqκ_pos)).symm
      _ ≤ ((q : ℝ) ^ κ)⁻¹ * (36 * (H : ℝ)) :=
          mul_le_mul_of_nonneg_left hR (le_of_lt (inv_pos.mpr hqκ_pos))
      _ = 36 * ((q : ℝ) ^ κ)⁻¹ * (H : ℝ) := by ring
  have hΔ_le : 3 / ((q ^ κ : ℕ) : ℝ) ≤ 1 / (6 * (H : ℝ)) := by
    have hden1 : (0 : ℝ) < ((q ^ κ : ℕ) : ℝ) := by positivity
    have hden2 : (0 : ℝ) < 6 * (H : ℝ) := by positivity
    rw [div_le_div_iff₀ hden1 hden2]
    have h18R : 18 * (H : ℝ) ≤ ((q ^ κ : ℕ) : ℝ) := by exact_mod_cast h18H_le
    calc (3 : ℝ) * (6 * (H : ℝ)) = 18 * (H : ℝ) := by ring
      _ ≤ ((q ^ κ : ℕ) : ℝ) := h18R
      _ = 1 * ((q ^ κ : ℕ) : ℝ) := (one_mul _).symm
  have h4HN' : 4 * H * N' < q ^ lam := by
    have h1 : 4 * H ≤ q ^ κ := by omega
    have h2 : 4 * H * N' < q ^ κ * q ^ ν := by
      calc 4 * H * N' ≤ q ^ κ * N' := Nat.mul_le_mul_right N' h1
        _ < q ^ κ * q ^ ν := Nat.mul_lt_mul_of_pos_left (lt_of_le_of_lt hN'_le_N hN_lt_pow) (pow_pos (by omega) κ)
    have h3 : q ^ κ * q ^ ν ≤ q ^ lam := by
      have : q ^ κ * q ^ ν = q ^ (ν + κ) := by rw [← pow_add, add_comm]
      rw [this]
      exact Nat.pow_le_pow_right (by omega) (by omega)
    exact lt_of_lt_of_le h2 h3
  have hN'H : N' * H ≤ q ^ lam := by nlinarith
  have hbad_cnt :
      (((range N').filter (fun n =>
        ((q ^ lam : ℕ) : ℝ) * (1 - 3 / ((q ^ κ : ℕ) : ℝ)) ≤ ((n ^ 2 % q ^ lam : ℕ) : ℝ))).card : ℝ) ≤
      4 * (N' : ℝ) / (H : ℝ) + 16 * Real.sqrt (((q ^ lam : ℕ) : ℝ) * (2 + Real.log (N' : ℝ)) / (H : ℝ)) :=
    carry_bad_count_bound hN'_pos hH_ge1 (by positivity) hΔ_le h4HN' hN'H
  -- Uniform bound on each shifted correlation for r ∈ Ico 1 R
  set B_shift : ℝ :=
    2 * (4 * (N' : ℝ) / (H : ℝ) + 16 * Real.sqrt (((q ^ lam : ℕ) : ℝ) * (2 + Real.log (N' : ℝ)) / (H : ℝ))) +
    (q : ℝ) ^ 2 * (Q : ℝ) ^ (2 - δ₁) * (3 + Real.log (Q : ℝ)) +
    ((μ * q + 1 : ℕ) : ℝ) ^ (q + 1) *
      (D * (M : ℝ) * (q : ℝ) ^ 2 * (Q : ℝ) ^ (1 - δ₁) +
       24 * C₂ * ((Nat.log 2 (Q + 1) + 2 : ℕ) : ℝ) * (Q : ℝ) ^ 2 * (D / (2 * (R : ℝ))) ^ (-η₂))
  have hB_shift_nn : 0 ≤ B_shift := by
    have hlogN' : 0 ≤ Real.log (N' : ℝ) := Real.log_nonneg (by exact_mod_cast hN'_pos)
    have hlogQ : 0 ≤ Real.log (Q : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ Q from hQpos))
    have h1 : 0 ≤ (Q : ℝ) ^ (2 - δ₁) := Real.rpow_nonneg (le_of_lt hQposR) _
    have h2 : 0 ≤ (Q : ℝ) ^ (1 - δ₁) := Real.rpow_nonneg (le_of_lt hQposR) _
    have h3 : 0 ≤ (D / (2 * (R : ℝ))) ^ (-η₂) := Real.rpow_nonneg (by positivity) _
    positivity
  have hr_bound : ∀ r ∈ Finset.Ico 1 R,
      ‖∑ n ∈ range N', fDigit q α ((n + r) ^ 2) * star (fDigit q α (n ^ 2))‖ ≤ B_shift := by
    intro r hr
    simp only [Finset.mem_Ico] at hr
    have hcarry := carry_truncation_bound hq α (ν := ν) (ρ := ρ) (κ := κ) (N := N') (r := r)
      (le_trans hN'_le_N (le_of_lt hN_lt_pow)) hr.2 (by omega)
    have hlin := linearized_shift_sum_bound hq α hM1 hMQ hr.1 (le_of_lt hC₂_pos) hη₂_pos hD_pos
      (hL1 μ) (hL2 μ)
    have hrpow_r : (D / (2 * (r : ℝ))) ^ (-η₂) ≤ (D / (2 * (R : ℝ))) ^ (-η₂) := by
      have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (show 0 < r by omega)
      have hbase_le : D / (2 * (R : ℝ)) ≤ D / (2 * (r : ℝ)) := by
        apply div_le_div_of_nonneg_left (le_of_lt hD_pos) (by positivity)
        have : (r : ℝ) ≤ (R : ℝ) := by exact_mod_cast (le_of_lt hr.2)
        linarith
      have hbase_pos : 0 < D / (2 * (R : ℝ)) := by positivity
      rw [Real.rpow_neg (by positivity), Real.rpow_neg (le_of_lt hbase_pos)]
      exact inv_anti₀ (Real.rpow_pos_of_pos hbase_pos η₂)
        (Real.rpow_le_rpow (le_of_lt hbase_pos) hbase_le (le_of_lt hη₂_pos))
    have hlin' :
        ‖∑ n ∈ range N', fTrunc q α lam ((n + r) ^ 2) * star (fTrunc q α lam (n ^ 2))‖ ≤
        (q : ℝ) ^ 2 * (Q : ℝ) ^ (2 - δ₁) * (3 + Real.log (Q : ℝ)) +
        ((μ * q + 1 : ℕ) : ℝ) ^ (q + 1) *
          (D * (M : ℝ) * (q : ℝ) ^ 2 * (Q : ℝ) ^ (1 - δ₁) +
           24 * C₂ * ((Nat.log 2 (Q + 1) + 2 : ℕ) : ℝ) * (Q : ℝ) ^ 2 * (D / (2 * (R : ℝ))) ^ (-η₂)) := by
      rw [← hlam_even]
      have hstep1 : 24 * C₂ * ((Nat.log 2 (Q + 1) + 2 : ℕ) : ℝ) * (Q : ℝ) ^ 2 * (D / (2 * (r : ℝ))) ^ (-η₂) ≤
          24 * C₂ * ((Nat.log 2 (Q + 1) + 2 : ℕ) : ℝ) * (Q : ℝ) ^ 2 * (D / (2 * (R : ℝ))) ^ (-η₂) :=
        mul_le_mul_of_nonneg_left hrpow_r (by positivity)
      have hstep2 := mul_le_mul_of_nonneg_left
        (add_le_add_left hstep1 (D * (M : ℝ) * (q : ℝ) ^ 2 * (Q : ℝ) ^ (1 - δ₁)))
        (by positivity : (0 : ℝ) ≤ ((μ * q + 1 : ℕ) : ℝ) ^ (q + 1))
      linarith
    have htri := norm_le_add_sub
      (∑ n ∈ range N', fDigit q α ((n + r) ^ 2) * star (fDigit q α (n ^ 2)))
      (∑ n ∈ range N', fTrunc q α lam ((n + r) ^ 2) * star (fTrunc q α lam (n ^ 2)))
    linarith
  have hvdc := van_der_corput_bound (fun n => fDigit q α (n ^ 2))
    (fun n => by rw [norm_fDigit]) hRpos hR_le_N'
  have hvdc_B :
      ‖∑ n ∈ range N', fDigit q α (n ^ 2)‖ ^ 2 ≤
        2 * (N' : ℝ) ^ 2 / (R : ℝ) + 4 * (N' : ℝ) * (R : ℝ) + 4 * (N' : ℝ) * B_shift := by
    have hsum_le : ∑ r ∈ Finset.Ico 1 R, ‖∑ n ∈ range N', fDigit q α ((n + r) ^ 2) * star (fDigit q α (n ^ 2))‖ ≤
        (R : ℝ) * B_shift := by
      calc _ ≤ ∑ _r ∈ Finset.Ico 1 R, B_shift := Finset.sum_le_sum hr_bound
        _ = ((R - 1 : ℕ) : ℝ) * B_shift := by simp [nsmul_eq_mul]
        _ ≤ (R : ℝ) * B_shift :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast (Nat.sub_le R 1)) hB_shift_nn
    have hmul : (4 * (N' : ℝ) / (R : ℝ)) *
        ∑ r ∈ Finset.Ico 1 R, ‖∑ n ∈ range N', fDigit q α ((n + r) ^ 2) * star (fDigit q α (n ^ 2))‖ ≤
        4 * (N' : ℝ) * B_shift := by
      have h1 := mul_le_mul_of_nonneg_left hsum_le (by positivity : (0 : ℝ) ≤ 4 * (N' : ℝ) / (R : ℝ))
      have h2 : (4 * (N' : ℝ) / (R : ℝ)) * ((R : ℝ) * B_shift) = 4 * (N' : ℝ) * B_shift := by
        have hRne : (R : ℝ) ≠ 0 := by positivity
        field_simp [hRne]
      linarith
    linarith
  -- Divide hvdc_B by N'^2 and bound each of the 7 terms by const * (ν + 1)^(q + 2) * q^(-c_min * ν)
  set P : ℝ := (((ν + 1 : ℕ) : ℝ) ^ (q + 2)) * (q : ℝ) ^ (-c_min * (ν : ℝ))
  have hν1_ge1 : (1 : ℝ) ≤ ((ν + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ ν + 1)
  have hν1_pow_ge1 : (1 : ℝ) ≤ ((ν + 1 : ℕ) : ℝ) ^ (q + 2) := one_le_pow₀ hν1_ge1
  have hν1_le_pow : ((ν + 1 : ℕ) : ℝ) ≤ ((ν + 1 : ℕ) : ℝ) ^ (q + 2) := by
    calc ((ν + 1 : ℕ) : ℝ) = ((ν + 1 : ℕ) : ℝ) ^ 1 := (pow_one _).symm
      _ ≤ ((ν + 1 : ℕ) : ℝ) ^ (q + 2) := pow_le_pow_right₀ hν1_ge1 (by omega)
  have hqdecay_pos : (0 : ℝ) < (q : ℝ) ^ (-c_min * (ν : ℝ)) := Real.rpow_pos_of_pos hqR_pos _
  have hdecay_mono : ∀ e : ℝ, e ≤ -c_min * (ν : ℝ) → (q : ℝ) ^ e ≤ (q : ℝ) ^ (-c_min * (ν : ℝ)) :=
    fun _ he => Real.rpow_le_rpow_of_exponent_le hqR_ge1 he
  have hμq_pow : ((μ * q + 1 : ℕ) : ℝ) ^ (q + 1) ≤ (q : ℝ) ^ (q + 1) * ((ν + 1 : ℕ) : ℝ) ^ (q + 1) := by
    have h1 : μ * q + 1 ≤ q * (ν + 1) := by
      have hμν : μ ≤ ν := by omega
      have hmul : μ * q ≤ ν * q := Nat.mul_le_mul_right q hμν
      calc μ * q + 1 ≤ ν * q + q := by omega
        _ = q * (ν + 1) := by ring
    have h1R : ((μ * q + 1 : ℕ) : ℝ) ≤ (q : ℝ) * ((ν + 1 : ℕ) : ℝ) := by exact_mod_cast h1
    calc ((μ * q + 1 : ℕ) : ℝ) ^ (q + 1) ≤ ((q : ℝ) * ((ν + 1 : ℕ) : ℝ)) ^ (q + 1) :=
          pow_le_pow_left₀ (by positivity) h1R (q + 1)
      _ = (q : ℝ) ^ (q + 1) * ((ν + 1 : ℕ) : ℝ) ^ (q + 1) := mul_pow _ _ _
  have hν_nn : (0 : ℝ) ≤ (ν : ℝ) := Nat.cast_nonneg ν
  -- Term 1: 2 / R ≤ 2 * q * P
  have ht1 : 2 / (R : ℝ) ≤ (2 * (q : ℝ)) * P := by
    have hRinv : (R : ℝ)⁻¹ = (q : ℝ) ^ (-(ρ : ℝ)) := by
      rw [Real.rpow_neg (le_of_lt hqR_pos), Real.rpow_natCast, Nat.cast_pow]
    have hexp : -(ρ : ℝ) ≤ 1 + (-c_min * (ν : ℝ)) := by nlinarith only [hρ_gtR, hc_le_β, hν_nn]
    calc 2 / (R : ℝ) = 2 * (q : ℝ) ^ (-(ρ : ℝ)) := by rw [div_eq_mul_inv, hRinv]
      _ ≤ 2 * (q : ℝ) ^ (1 + (-c_min * (ν : ℝ))) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hqR_ge1 hexp) (by norm_num)
      _ = (2 * (q : ℝ)) * (q : ℝ) ^ (-c_min * (ν : ℝ)) := by
          rw [Real.rpow_add hqR_pos, Real.rpow_one]; ring
      _ ≤ (2 * (q : ℝ)) * P := by
          have : (q : ℝ) ^ (-c_min * (ν : ℝ)) ≤ P := by
            calc (q : ℝ) ^ (-c_min * (ν : ℝ)) = 1 * (q : ℝ) ^ (-c_min * (ν : ℝ)) := (one_mul _).symm
              _ ≤ P := mul_le_mul_of_nonneg_right hν1_pow_ge1 (le_of_lt hqdecay_pos)
          exact mul_le_mul_of_nonneg_left this (by positivity)
  -- Term 2: 4 * R / N' ≤ 8 * q * P
  have ht2 : 4 * (R : ℝ) / (N' : ℝ) ≤ (8 * (q : ℝ)) * P := by
    have hexp : (ρ : ℝ) + -(ν : ℝ) ≤ -c_min * (ν : ℝ) := by
      nlinarith only [hρ_leR, hβ_16, hc_le_β, hν_nn]
    calc 4 * (R : ℝ) / (N' : ℝ) = 4 * (R : ℝ) * (1 / (N' : ℝ)) := by ring
      _ ≤ 4 * (R : ℝ) * (2 * (q : ℝ) * (q : ℝ) ^ (-(ν : ℝ))) :=
          mul_le_mul_of_nonneg_left hinv_N' (by positivity)
      _ = (8 * (q : ℝ)) * ((q : ℝ) ^ (ρ : ℝ) * (q : ℝ) ^ (-(ν : ℝ))) := by
          rw [Nat.cast_pow, Real.rpow_natCast]; ring
      _ = (8 * (q : ℝ)) * (q : ℝ) ^ ((ρ : ℝ) + -(ν : ℝ)) := by rw [← Real.rpow_add hqR_pos]
      _ ≤ (8 * (q : ℝ)) * (q : ℝ) ^ (-c_min * (ν : ℝ)) :=
          mul_le_mul_of_nonneg_left (hdecay_mono _ hexp) (by positivity)
      _ ≤ (8 * (q : ℝ)) * P := by
          have : (q : ℝ) ^ (-c_min * (ν : ℝ)) ≤ P := by
            calc (q : ℝ) ^ (-c_min * (ν : ℝ)) = 1 * (q : ℝ) ^ (-c_min * (ν : ℝ)) := (one_mul _).symm
              _ ≤ P := mul_le_mul_of_nonneg_right hν1_pow_ge1 (le_of_lt hqdecay_pos)
          exact mul_le_mul_of_nonneg_left this (by positivity)
  -- Term 3: 32 / H ≤ 1152 * q * P
  have ht3 : 32 / (H : ℝ) ≤ (1152 * (q : ℝ)) * P := by
    have hexp : -(κ : ℝ) ≤ 1 + (-c_min * (ν : ℝ)) := by nlinarith only [hκ_gtR, hc_le_β, hν_nn]
    calc 32 / (H : ℝ) = 32 * (1 / (H : ℝ)) := by ring
      _ ≤ 32 * (36 * (q : ℝ) ^ (-(κ : ℝ))) := mul_le_mul_of_nonneg_left hinv_H (by norm_num)
      _ ≤ 32 * (36 * (q : ℝ) ^ (1 + (-c_min * (ν : ℝ)))) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hqR_ge1 hexp) (by norm_num)) (by norm_num)
      _ = (1152 * (q : ℝ)) * (q : ℝ) ^ (-c_min * (ν : ℝ)) := by
          rw [Real.rpow_add hqR_pos, Real.rpow_one]; ring
      _ ≤ (1152 * (q : ℝ)) * P := by
          have : (q : ℝ) ^ (-c_min * (ν : ℝ)) ≤ P := by
            calc (q : ℝ) ^ (-c_min * (ν : ℝ)) = 1 * (q : ℝ) ^ (-c_min * (ν : ℝ)) := (one_mul _).symm
              _ ≤ P := mul_le_mul_of_nonneg_right hν1_pow_ge1 (le_of_lt hqdecay_pos)
          exact mul_le_mul_of_nonneg_left this (by positivity)
  -- Term 4: 128 * sqrt(q^lam * (2 + log N') / H) / N' ≤ 1536 * q * (2 + log q) * P
  have ht4 : 128 * Real.sqrt (((q ^ lam : ℕ) : ℝ) * (2 + Real.log (N' : ℝ)) / (H : ℝ)) / (N' : ℝ) ≤
      (1536 * (q : ℝ) * (2 + Real.log (q : ℝ))) * P := by
    have hlogN'_le : 2 + Real.log (N' : ℝ) ≤ (2 + Real.log (q : ℝ)) * ((ν + 1 : ℕ) : ℝ) := by
      have h1 : Real.log (N' : ℝ) ≤ (ν : ℝ) * Real.log (q : ℝ) := by
        have hN'R : (N' : ℝ) ≤ ((q : ℝ) ^ ν) := by
          have : N' ≤ q ^ ν := le_trans hN'_le_N (le_of_lt hN_lt_pow)
          exact_mod_cast this
        calc Real.log (N' : ℝ) ≤ Real.log ((q : ℝ) ^ ν) := Real.log_le_log hN'_posR hN'R
          _ = (ν : ℝ) * Real.log (q : ℝ) := Real.log_pow _ _
      have hνR : (ν : ℝ) ≤ ((ν + 1 : ℕ) : ℝ) := by exact_mod_cast (Nat.le_succ ν)
      nlinarith only [h1, hνR, hν1_ge1, hlogq_pos]
    have hsqrt_log : Real.sqrt (2 + Real.log (N' : ℝ)) ≤ (2 + Real.log (q : ℝ)) * ((ν + 1 : ℕ) : ℝ) := by
      have hge1 : (1 : ℝ) ≤ 2 + Real.log (N' : ℝ) := by
        have : 0 ≤ Real.log (N' : ℝ) := Real.log_nonneg (by exact_mod_cast hN'_pos)
        linarith
      have hsq : Real.sqrt (2 + Real.log (N' : ℝ)) ≤ 2 + Real.log (N' : ℝ) := by
        have h1 : Real.sqrt (2 + Real.log (N' : ℝ)) ^ 2 = 2 + Real.log (N' : ℝ) :=
          Real.sq_sqrt (by linarith)
        nlinarith only [h1, hge1, Real.sqrt_nonneg (2 + Real.log (N' : ℝ))]
      exact le_trans hsq hlogN'_le
    have hqlam_H : ((q ^ lam : ℕ) : ℝ) / (H : ℝ) ≤ 36 * (q : ℝ) ^ ((ν : ℝ) + (ρ : ℝ)) := by
      have hsplit : ((q ^ lam : ℕ) : ℝ) = (q : ℝ) ^ ((ν : ℝ) + (ρ : ℝ)) * (q : ℝ) ^ (κ : ℝ) := by
        have : q ^ lam = q ^ (ν + ρ) * q ^ κ := by simp only [lam, pow_add]
        rw [this, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, ← Real.rpow_natCast, ← Real.rpow_natCast, Nat.cast_add]
      calc ((q ^ lam : ℕ) : ℝ) / (H : ℝ) = ((q ^ lam : ℕ) : ℝ) * (1 / (H : ℝ)) := by ring
        _ ≤ ((q ^ lam : ℕ) : ℝ) * (36 * (q : ℝ) ^ (-(κ : ℝ))) :=
            mul_le_mul_of_nonneg_left hinv_H (by positivity)
        _ = 36 * (q : ℝ) ^ ((ν : ℝ) + (ρ : ℝ)) * ((q : ℝ) ^ (κ : ℝ) * (q : ℝ) ^ (-(κ : ℝ))) := by
            rw [hsplit]; ring
        _ = 36 * (q : ℝ) ^ ((ν : ℝ) + (ρ : ℝ)) := by
            rw [← Real.rpow_add hqR_pos, add_neg_cancel, Real.rpow_zero, mul_one]
    have hsqrt_main :
        Real.sqrt (((q ^ lam : ℕ) : ℝ) * (2 + Real.log (N' : ℝ)) / (H : ℝ)) ≤
        6 * (q : ℝ) ^ (((ν : ℝ) + (ρ : ℝ)) / 2) * ((2 + Real.log (q : ℝ)) * ((ν + 1 : ℕ) : ℝ)) := by
      have hlog_nn : 0 ≤ 2 + Real.log (N' : ℝ) := by
        have := Real.log_nonneg (show (1 : ℝ) ≤ N' by exact_mod_cast hN'_pos); linarith
      have hrw : ((q ^ lam : ℕ) : ℝ) * (2 + Real.log (N' : ℝ)) / (H : ℝ) =
          (((q ^ lam : ℕ) : ℝ) / (H : ℝ)) * (2 + Real.log (N' : ℝ)) := by ring
      rw [hrw, Real.sqrt_mul (by positivity)]
      have hsq1 : Real.sqrt (((q ^ lam : ℕ) : ℝ) / (H : ℝ)) ≤ 6 * (q : ℝ) ^ (((ν : ℝ) + (ρ : ℝ)) / 2) := by
        calc Real.sqrt (((q ^ lam : ℕ) : ℝ) / (H : ℝ))
            ≤ Real.sqrt (36 * (q : ℝ) ^ ((ν : ℝ) + (ρ : ℝ))) := Real.sqrt_le_sqrt hqlam_H
          _ = Real.sqrt 36 * Real.sqrt ((q : ℝ) ^ ((ν : ℝ) + (ρ : ℝ))) := Real.sqrt_mul (by norm_num) _
          _ = 6 * (q : ℝ) ^ (((ν : ℝ) + (ρ : ℝ)) / 2) := by
              have h36 : Real.sqrt 36 = 6 := by
                rw [show (36 : ℝ) = 6 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
              rw [h36, Real.sqrt_eq_rpow, ← Real.rpow_mul (le_of_lt hqR_pos)]
              congr 2; ring
      exact mul_le_mul hsq1 hsqrt_log (Real.sqrt_nonneg _) (by positivity)
    have hexp : ((ν : ℝ) + (ρ : ℝ)) / 2 + -(ν : ℝ) ≤ -c_min * (ν : ℝ) := by
      nlinarith only [hρ_leR, hβ_16, hc_le_β, hν_nn]
    calc 128 * Real.sqrt (((q ^ lam : ℕ) : ℝ) * (2 + Real.log (N' : ℝ)) / (H : ℝ)) / (N' : ℝ)
        = 128 * Real.sqrt (((q ^ lam : ℕ) : ℝ) * (2 + Real.log (N' : ℝ)) / (H : ℝ)) * (1 / (N' : ℝ)) := by ring
      _ ≤ 128 * (6 * (q : ℝ) ^ (((ν : ℝ) + (ρ : ℝ)) / 2) * ((2 + Real.log (q : ℝ)) * ((ν + 1 : ℕ) : ℝ))) *
            (2 * (q : ℝ) * (q : ℝ) ^ (-(ν : ℝ))) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hsqrt_main (by norm_num)) hinv_N' (by positivity) (by positivity)
      _ = (1536 * (q : ℝ) * (2 + Real.log (q : ℝ))) *
            (((ν + 1 : ℕ) : ℝ) * ((q : ℝ) ^ (((ν : ℝ) + (ρ : ℝ)) / 2) * (q : ℝ) ^ (-(ν : ℝ)))) := by ring
      _ = (1536 * (q : ℝ) * (2 + Real.log (q : ℝ))) *
            (((ν + 1 : ℕ) : ℝ) * (q : ℝ) ^ (((ν : ℝ) + (ρ : ℝ)) / 2 + -(ν : ℝ))) := by
          rw [← Real.rpow_add hqR_pos]
      _ ≤ (1536 * (q : ℝ) * (2 + Real.log (q : ℝ))) * P := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact mul_le_mul hν1_le_pow (hdecay_mono _ hexp) (Real.rpow_nonneg (le_of_lt hqR_pos) _) (by positivity)
  -- Term 5: 4 * q^2 * Q^(2 - δ₁) * (3 + log Q) / N' ≤ 8 * q^4 * (3 + log q) * P
  have ht5 : 4 * (q : ℝ) ^ 2 * (Q : ℝ) ^ (2 - δ₁) * (3 + Real.log (Q : ℝ)) / (N' : ℝ) ≤
      (8 * (q : ℝ) ^ 4 * (3 + Real.log (q : ℝ))) * P := by
    have hlogQ_le : 3 + Real.log (Q : ℝ) ≤ (3 + Real.log (q : ℝ)) * ((ν + 1 : ℕ) : ℝ) := by
      have h1 : Real.log (Q : ℝ) = (μ : ℝ) * Real.log (q : ℝ) := by
        rw [Nat.cast_pow, Real.log_pow]
      have hμ_le_ν1 : (μ : ℝ) ≤ ((ν + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : μ ≤ ν + 1)
      nlinarith only [h1, hμ_le_ν1, hν1_ge1, hlogq_pos]
    have hQpow : (Q : ℝ) ^ (2 - δ₁) = (q : ℝ) ^ ((ν : ℝ) + (ρ : ℝ) + (κ : ℝ) - δ₁ * (μ : ℝ)) := by
      rw [Nat.cast_pow, ← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hqR_pos)]
      congr 1
      have h2μ : 2 * (μ : ℝ) = (ν : ℝ) + (ρ : ℝ) + (κ : ℝ) := by exact_mod_cast hlam_even
      linarith
    have hexp : ((ν : ℝ) + (ρ : ℝ) + (κ : ℝ) - δ₁ * (μ : ℝ)) + -(ν : ℝ) ≤ 1 + (-c_min * (ν : ℝ)) := by
      nlinarith only [hρ_leR, hκ_leR, hβ_δ, hμ_ge_half, hδ₁_pos, hc_le_δ, hν_nn]
    calc 4 * (q : ℝ) ^ 2 * (Q : ℝ) ^ (2 - δ₁) * (3 + Real.log (Q : ℝ)) / (N' : ℝ)
        = 4 * (q : ℝ) ^ 2 * (Q : ℝ) ^ (2 - δ₁) * (3 + Real.log (Q : ℝ)) * (1 / (N' : ℝ)) := by ring
      _ ≤ 4 * (q : ℝ) ^ 2 * (Q : ℝ) ^ (2 - δ₁) * ((3 + Real.log (q : ℝ)) * ((ν + 1 : ℕ) : ℝ)) *
            (2 * (q : ℝ) * (q : ℝ) ^ (-(ν : ℝ))) := by
          have hnn1 : 0 ≤ 4 * (q : ℝ) ^ 2 * (Q : ℝ) ^ (2 - δ₁) :=
            mul_nonneg (by positivity) (Real.rpow_nonneg (le_of_lt hQposR) _)
          exact mul_le_mul (mul_le_mul_of_nonneg_left hlogQ_le hnn1) hinv_N' (by positivity) (by positivity)
      _ = (8 * (q : ℝ) ^ 3 * (3 + Real.log (q : ℝ))) *
            (((ν + 1 : ℕ) : ℝ) * ((q : ℝ) ^ ((ν : ℝ) + (ρ : ℝ) + (κ : ℝ) - δ₁ * (μ : ℝ)) * (q : ℝ) ^ (-(ν : ℝ)))) := by
          rw [hQpow]; ring
      _ = (8 * (q : ℝ) ^ 3 * (3 + Real.log (q : ℝ))) *
            (((ν + 1 : ℕ) : ℝ) * (q : ℝ) ^ (((ν : ℝ) + (ρ : ℝ) + (κ : ℝ) - δ₁ * (μ : ℝ)) + -(ν : ℝ))) := by
          rw [← Real.rpow_add hqR_pos]
      _ ≤ (8 * (q : ℝ) ^ 3 * (3 + Real.log (q : ℝ))) *
            (((ν + 1 : ℕ) : ℝ) ^ (q + 2) * (q : ℝ) ^ (1 + (-c_min * (ν : ℝ)))) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact mul_le_mul hν1_le_pow (Real.rpow_le_rpow_of_exponent_le hqR_ge1 hexp)
            (Real.rpow_nonneg (le_of_lt hqR_pos) _) (by positivity)
      _ = (8 * (q : ℝ) ^ 4 * (3 + Real.log (q : ℝ))) * P := by
          rw [Real.rpow_add hqR_pos, Real.rpow_one]; ring
  -- Term 6: 4 * (μ*q+1)^(q+1) * (D * M * q^2 * Q^(1 - δ₁)) / N' ≤ 4 * q^(q+3) * P
  have ht6 : 4 * ((μ * q + 1 : ℕ) : ℝ) ^ (q + 1) * (D * (M : ℝ) * (q : ℝ) ^ 2 * (Q : ℝ) ^ (1 - δ₁)) / (N' : ℝ) ≤
      (4 * (q : ℝ) ^ (q + 3)) * P := by
    have hsimp : (D * (M : ℝ) * (q : ℝ) ^ 2 * (Q : ℝ) ^ (1 - δ₁)) / (N' : ℝ) =
        (q : ℝ) ^ 2 * (q : ℝ) ^ (-(δ₁ / 2) * (μ : ℝ)) := by
      have hN'R : (N' : ℝ) = (M : ℝ) * (Q : ℝ) := by exact_mod_cast rfl
      have hMne : (M : ℝ) ≠ 0 := by positivity
      have hQne : (Q : ℝ) ≠ 0 := by positivity
      have hQsplit : (Q : ℝ) ^ (1 - δ₁) = (Q : ℝ) * (Q : ℝ) ^ (-δ₁) := by
        rw [sub_eq_add_neg, Real.rpow_add hQposR, Real.rpow_one]
      have hDQ : D * (Q : ℝ) ^ (-δ₁) = (q : ℝ) ^ (-(δ₁ / 2) * (μ : ℝ)) := by
        simp only [D]
        rw [← Real.rpow_add hQposR, Nat.cast_pow, ← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hqR_pos)]
        congr 1; ring
      rw [hN'R, hQsplit]
      calc D * (M : ℝ) * (q : ℝ) ^ 2 * ((Q : ℝ) * (Q : ℝ) ^ (-δ₁)) / ((M : ℝ) * (Q : ℝ))
          = (q : ℝ) ^ 2 * (D * (Q : ℝ) ^ (-δ₁)) := by field_simp [hMne, hQne]
        _ = (q : ℝ) ^ 2 * (q : ℝ) ^ (-(δ₁ / 2) * (μ : ℝ)) := by rw [hDQ]
    have hexp : -(δ₁ / 2) * (μ : ℝ) ≤ -c_min * (ν : ℝ) := by
      nlinarith only [hμ_ge_half, hδ₁_pos, hc_le_δ, hν_nn]
    have hν1_pow : ((ν + 1 : ℕ) : ℝ) ^ (q + 1) ≤ ((ν + 1 : ℕ) : ℝ) ^ (q + 2) :=
      pow_le_pow_right₀ hν1_ge1 (by omega)
    calc 4 * ((μ * q + 1 : ℕ) : ℝ) ^ (q + 1) * (D * (M : ℝ) * (q : ℝ) ^ 2 * (Q : ℝ) ^ (1 - δ₁)) / (N' : ℝ)
        = 4 * ((μ * q + 1 : ℕ) : ℝ) ^ (q + 1) * ((D * (M : ℝ) * (q : ℝ) ^ 2 * (Q : ℝ) ^ (1 - δ₁)) / (N' : ℝ)) := by ring
      _ = 4 * ((μ * q + 1 : ℕ) : ℝ) ^ (q + 1) * ((q : ℝ) ^ 2 * (q : ℝ) ^ (-(δ₁ / 2) * (μ : ℝ))) := by rw [hsimp]
      _ ≤ 4 * ((q : ℝ) ^ (q + 1) * ((ν + 1 : ℕ) : ℝ) ^ (q + 1)) *
            ((q : ℝ) ^ 2 * (q : ℝ) ^ (-c_min * (ν : ℝ))) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hμq_pow (by norm_num))
            (mul_le_mul_of_nonneg_left (hdecay_mono _ hexp) (by positivity))
            (mul_nonneg (by positivity) (Real.rpow_nonneg (le_of_lt hqR_pos) _)) (by positivity)
      _ = (4 * (q : ℝ) ^ (q + 3)) * (((ν + 1 : ℕ) : ℝ) ^ (q + 1) * (q : ℝ) ^ (-c_min * (ν : ℝ))) := by
          have : (q : ℝ) ^ (q + 1) * (q : ℝ) ^ 2 = (q : ℝ) ^ (q + 3) := by rw [← pow_add]
          calc 4 * ((q : ℝ) ^ (q + 1) * ((ν + 1 : ℕ) : ℝ) ^ (q + 1)) * ((q : ℝ) ^ 2 * (q : ℝ) ^ (-c_min * (ν : ℝ)))
              = 4 * ((q : ℝ) ^ (q + 1) * (q : ℝ) ^ 2) * (((ν + 1 : ℕ) : ℝ) ^ (q + 1) * (q : ℝ) ^ (-c_min * (ν : ℝ))) := by ring
            _ = _ := by rw [this]
      _ ≤ (4 * (q : ℝ) ^ (q + 3)) * P :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hν1_pow (le_of_lt hqdecay_pos)) (by positivity)
  -- Term 7: 4 * (μ*q+1)^(q+1) * (24*C₂*(log2(Q+1)+2)*Q^2*(D/(2*R))^(-η₂)) / N'
  have ht7 :
      4 * ((μ * q + 1 : ℕ) : ℝ) ^ (q + 1) *
        (24 * C₂ * ((Nat.log 2 (Q + 1) + 2 : ℕ) : ℝ) * (Q : ℝ) ^ 2 * (D / (2 * (R : ℝ))) ^ (-η₂)) / (N' : ℝ) ≤
      (192 * C₂ * (q : ℝ) ^ (q + 3) * ((q + 2 : ℕ) : ℝ) * (q : ℝ) ^ η₂) * P := by
    have hlog2_le : ((Nat.log 2 (Q + 1) + 2 : ℕ) : ℝ) ≤ ((q + 2 : ℕ) : ℝ) * ((ν + 1 : ℕ) : ℝ) := by
      have h1 : Nat.log 2 (Q + 1) ≤ q * (μ + 1) := Nat.log2_pow_add_one_le hq
      have h2 : Nat.log 2 (Q + 1) + 2 ≤ (q + 2) * (ν + 1) := by
        have hμ_le : μ ≤ ν := by omega
        have hmul : q * (μ + 1) ≤ q * (ν + 1) := Nat.mul_le_mul_left q (by omega)
        calc Nat.log 2 (Q + 1) + 2 ≤ q * (μ + 1) + 2 := by omega
          _ ≤ q * (ν + 1) + 2 * (ν + 1) := by omega
          _ = (q + 2) * (ν + 1) := by ring
      exact_mod_cast h2
    have hDR_ge : (q : ℝ) ^ ((μ : ℝ) * (δ₁ / 2) - (ρ : ℝ) - 1) ≤ D / (2 * (R : ℝ)) := by
      have h2R_le : 2 * (R : ℝ) ≤ (q : ℝ) ^ ((ρ : ℝ) + 1) := by
        have h2q : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
        rw [Real.rpow_add hqR_pos, Real.rpow_one, Real.rpow_natCast, Nat.cast_pow]
        nlinarith only [h2q, show (0 : ℝ) ≤ (q : ℝ) ^ ρ by positivity]
      have hD_eq : D = (q : ℝ) ^ ((μ : ℝ) * (δ₁ / 2)) := by
        simp only [D]; rw [Nat.cast_pow, ← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hqR_pos)]
      calc (q : ℝ) ^ ((μ : ℝ) * (δ₁ / 2) - (ρ : ℝ) - 1)
          = (q : ℝ) ^ ((μ : ℝ) * (δ₁ / 2)) / (q : ℝ) ^ ((ρ : ℝ) + 1) := by
              rw [← Real.rpow_sub hqR_pos]; congr 1; ring
        _ = D / (q : ℝ) ^ ((ρ : ℝ) + 1) := by rw [hD_eq]
        _ ≤ D / (2 * (R : ℝ)) := div_le_div_of_nonneg_left (le_of_lt hD_pos) (by positivity) h2R_le
    have hDR_rpow : (D / (2 * (R : ℝ))) ^ (-η₂) ≤ (q : ℝ) ^ η₂ * (q : ℝ) ^ (((ρ : ℝ) - (μ : ℝ) * (δ₁ / 2)) * η₂) := by
      have hbase_pos : (0 : ℝ) < (q : ℝ) ^ ((μ : ℝ) * (δ₁ / 2) - (ρ : ℝ) - 1) := Real.rpow_pos_of_pos hqR_pos _
      have h1 : (D / (2 * (R : ℝ))) ^ (-η₂) ≤ ((q : ℝ) ^ ((μ : ℝ) * (δ₁ / 2) - (ρ : ℝ) - 1)) ^ (-η₂) := by
        rw [Real.rpow_neg (by positivity), Real.rpow_neg (le_of_lt hbase_pos)]
        exact inv_anti₀ (Real.rpow_pos_of_pos hbase_pos η₂)
          (Real.rpow_le_rpow (le_of_lt hbase_pos) hDR_ge (le_of_lt hη₂_pos))
      have h2 : ((q : ℝ) ^ ((μ : ℝ) * (δ₁ / 2) - (ρ : ℝ) - 1)) ^ (-η₂) =
          (q : ℝ) ^ η₂ * (q : ℝ) ^ (((ρ : ℝ) - (μ : ℝ) * (δ₁ / 2)) * η₂) := by
        rw [← Real.rpow_mul (le_of_lt hqR_pos), ← Real.rpow_add hqR_pos]
        congr 1; ring
      rwa [h2] at h1
    have hQ2_N' : (Q : ℝ) ^ 2 / (N' : ℝ) ≤ 2 * (q : ℝ) ^ 2 * (q : ℝ) ^ (2 * β * (ν : ℝ)) := by
      have hQ2_eq : (Q : ℝ) ^ 2 = (q : ℝ) ^ ((ν : ℝ) + (ρ : ℝ) + (κ : ℝ)) := by
        have : Q ^ 2 = q ^ lam := by rw [sq, ← pow_add, ← two_mul, hlam_even]
        have hR : (Q : ℝ) ^ 2 = ((q ^ lam : ℕ) : ℝ) := by exact_mod_cast this
        rw [hR, Nat.cast_pow, ← Real.rpow_natCast]
        congr 1; exact_mod_cast rfl
      have hexp : ((ν : ℝ) + (ρ : ℝ) + (κ : ℝ)) + -(ν : ℝ) ≤ 1 + 2 * β * (ν : ℝ) := by linarith
      calc (Q : ℝ) ^ 2 / (N' : ℝ) = (Q : ℝ) ^ 2 * (1 / (N' : ℝ)) := by ring
        _ ≤ (Q : ℝ) ^ 2 * (2 * (q : ℝ) * (q : ℝ) ^ (-(ν : ℝ))) :=
            mul_le_mul_of_nonneg_left hinv_N' (by positivity)
        _ = 2 * (q : ℝ) * (q : ℝ) ^ (((ν : ℝ) + (ρ : ℝ) + (κ : ℝ)) + -(ν : ℝ)) := by
            rw [hQ2_eq, Real.rpow_add hqR_pos ((ν : ℝ) + (ρ : ℝ) + (κ : ℝ)) (-(ν : ℝ))]; ring
        _ ≤ 2 * (q : ℝ) * (q : ℝ) ^ (1 + 2 * β * (ν : ℝ)) :=
            mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hqR_ge1 hexp) (by positivity)
        _ = 2 * (q : ℝ) ^ 2 * (q : ℝ) ^ (2 * β * (ν : ℝ)) := by
            rw [Real.rpow_add hqR_pos, Real.rpow_one]; ring
    have hexp_tot : 2 * β * (ν : ℝ) + ((ρ : ℝ) - (μ : ℝ) * (δ₁ / 2)) * η₂ ≤ -c_min * (ν : ℝ) := by
      set A : ℝ := δ₁ * η₂ * (ν : ℝ)
      have hA_nn : 0 ≤ A := by positivity
      have h1 : (ρ : ℝ) * η₂ ≤ A / 32 := by
        have hρδ : (ρ : ℝ) ≤ (δ₁ / 32) * (ν : ℝ) := by nlinarith only [hρ_leR, hβ_δ, hν_nn]
        calc (ρ : ℝ) * η₂ ≤ ((δ₁ / 32) * (ν : ℝ)) * η₂ := mul_le_mul_of_nonneg_right hρδ (le_of_lt hη₂_pos)
          _ = A / 32 := by simp only [A]; ring
      have h2 : A / 4 ≤ (μ : ℝ) * (δ₁ / 2) * η₂ := by
        have hμδ : (δ₁ / 4) * (ν : ℝ) ≤ (μ : ℝ) * (δ₁ / 2) := by nlinarith only [hμ_ge_half, hδ₁_pos]
        calc A / 4 = ((δ₁ / 4) * (ν : ℝ)) * η₂ := by simp only [A]; ring
          _ ≤ ((μ : ℝ) * (δ₁ / 2)) * η₂ := mul_le_mul_of_nonneg_right hμδ (le_of_lt hη₂_pos)
      have h3 : 2 * β * (ν : ℝ) ≤ A / 32 := by
        have h3' : 2 * β * (ν : ℝ) ≤ (δ₁ * η₂ / 32) * (ν : ℝ) := by nlinarith only [hβ_η, hν_nn]
        have h3e : (δ₁ * η₂ / 32) * (ν : ℝ) = A / 32 := by simp only [A]; ring
        linarith only [h3', h3e]
      have h4 : c_min * (ν : ℝ) ≤ A / 8 := by
        have h4' : c_min * (ν : ℝ) ≤ (δ₁ * η₂ / 8) * (ν : ℝ) := by nlinarith only [hc_le_η, hν_nn]
        have h4e : (δ₁ * η₂ / 8) * (ν : ℝ) = A / 8 := by simp only [A]; ring
        linarith only [h4', h4e]
      have hdist : 2 * β * (ν : ℝ) + ((ρ : ℝ) - (μ : ℝ) * (δ₁ / 2)) * η₂ =
          2 * β * (ν : ℝ) + (ρ : ℝ) * η₂ - (μ : ℝ) * (δ₁ / 2) * η₂ := by ring
      rw [hdist]
      linarith only [h1, h2, h3, h4, hA_nn]
    have hpoly : ((μ * q + 1 : ℕ) : ℝ) ^ (q + 1) * ((Nat.log 2 (Q + 1) + 2 : ℕ) : ℝ) ≤
        (q : ℝ) ^ (q + 1) * ((q + 2 : ℕ) : ℝ) * ((ν + 1 : ℕ) : ℝ) ^ (q + 2) := by
      have h1 := mul_le_mul hμq_pow hlog2_le (by positivity) (by positivity)
      calc _ ≤ ((q : ℝ) ^ (q + 1) * ((ν + 1 : ℕ) : ℝ) ^ (q + 1)) * (((q + 2 : ℕ) : ℝ) * ((ν + 1 : ℕ) : ℝ)) := h1
        _ = (q : ℝ) ^ (q + 1) * ((q + 2 : ℕ) : ℝ) * (((ν + 1 : ℕ) : ℝ) ^ (q + 1) * ((ν + 1 : ℕ) : ℝ)) := by ring
        _ = (q : ℝ) ^ (q + 1) * ((q + 2 : ℕ) : ℝ) * ((ν + 1 : ℕ) : ℝ) ^ (q + 2) := by rw [← pow_succ]
    have hmain_fac : ((Q : ℝ) ^ 2 / (N' : ℝ)) * (D / (2 * (R : ℝ))) ^ (-η₂) ≤
        2 * (q : ℝ) ^ 2 * (q : ℝ) ^ η₂ * (q : ℝ) ^ (-c_min * (ν : ℝ)) := by
      have h1 := mul_le_mul hQ2_N' hDR_rpow (Real.rpow_nonneg (by positivity) _) (by positivity)
      calc _ ≤ (2 * (q : ℝ) ^ 2 * (q : ℝ) ^ (2 * β * (ν : ℝ))) *
              ((q : ℝ) ^ η₂ * (q : ℝ) ^ (((ρ : ℝ) - (μ : ℝ) * (δ₁ / 2)) * η₂)) := h1
        _ = 2 * (q : ℝ) ^ 2 * (q : ℝ) ^ η₂ *
              ((q : ℝ) ^ (2 * β * (ν : ℝ)) * (q : ℝ) ^ (((ρ : ℝ) - (μ : ℝ) * (δ₁ / 2)) * η₂)) := by ring
        _ = 2 * (q : ℝ) ^ 2 * (q : ℝ) ^ η₂ *
              (q : ℝ) ^ (2 * β * (ν : ℝ) + ((ρ : ℝ) - (μ : ℝ) * (δ₁ / 2)) * η₂) := by
            rw [← Real.rpow_add hqR_pos]
        _ ≤ 2 * (q : ℝ) ^ 2 * (q : ℝ) ^ η₂ * (q : ℝ) ^ (-c_min * (ν : ℝ)) :=
            mul_le_mul_of_nonneg_left (hdecay_mono _ hexp_tot) (by positivity)
    have hqpow3 : (q : ℝ) ^ (q + 1) * (q : ℝ) ^ 2 = (q : ℝ) ^ (q + 3) := by rw [← pow_add]
    calc 4 * ((μ * q + 1 : ℕ) : ℝ) ^ (q + 1) *
            (24 * C₂ * ((Nat.log 2 (Q + 1) + 2 : ℕ) : ℝ) * (Q : ℝ) ^ 2 * (D / (2 * (R : ℝ))) ^ (-η₂)) / (N' : ℝ)
        = 96 * C₂ * (((μ * q + 1 : ℕ) : ℝ) ^ (q + 1) * ((Nat.log 2 (Q + 1) + 2 : ℕ) : ℝ)) *
            (((Q : ℝ) ^ 2 / (N' : ℝ)) * (D / (2 * (R : ℝ))) ^ (-η₂)) := by ring
      _ ≤ 96 * C₂ * ((q : ℝ) ^ (q + 1) * ((q + 2 : ℕ) : ℝ) * ((ν + 1 : ℕ) : ℝ) ^ (q + 2)) *
            (2 * (q : ℝ) ^ 2 * (q : ℝ) ^ η₂ * (q : ℝ) ^ (-c_min * (ν : ℝ))) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hpoly (by positivity)) hmain_fac
            (mul_nonneg (by positivity) (Real.rpow_nonneg (by positivity) _)) (by positivity)
      _ = 192 * C₂ * ((q : ℝ) ^ (q + 1) * (q : ℝ) ^ 2) * ((q + 2 : ℕ) : ℝ) * (q : ℝ) ^ η₂ * P := by ring
      _ = (192 * C₂ * (q : ℝ) ^ (q + 3) * ((q + 2 : ℕ) : ℝ) * (q : ℝ) ^ η₂) * P := by rw [hqpow3]
  -- Combine all 7 terms for ‖S(N')‖^2 ≤ (C_tot * P) * N'^2
  have hS'_sq : ‖∑ n ∈ range N', fDigit q α (n ^ 2)‖ ^ 2 ≤ (C_tot * P) * (N' : ℝ) ^ 2 := by
    have hdiv_eq :
        (2 * (N' : ℝ) ^ 2 / (R : ℝ) + 4 * (N' : ℝ) * (R : ℝ) + 4 * (N' : ℝ) * B_shift) / (N' : ℝ) ^ 2 =
        2 / (R : ℝ) + 4 * (R : ℝ) / (N' : ℝ) + 32 / (H : ℝ) +
        128 * Real.sqrt (((q ^ lam : ℕ) : ℝ) * (2 + Real.log (N' : ℝ)) / (H : ℝ)) / (N' : ℝ) +
        4 * (q : ℝ) ^ 2 * (Q : ℝ) ^ (2 - δ₁) * (3 + Real.log (Q : ℝ)) / (N' : ℝ) +
        4 * ((μ * q + 1 : ℕ) : ℝ) ^ (q + 1) * (D * (M : ℝ) * (q : ℝ) ^ 2 * (Q : ℝ) ^ (1 - δ₁)) / (N' : ℝ) +
        4 * ((μ * q + 1 : ℕ) : ℝ) ^ (q + 1) *
          (24 * C₂ * ((Nat.log 2 (Q + 1) + 2 : ℕ) : ℝ) * (Q : ℝ) ^ 2 * (D / (2 * (R : ℝ))) ^ (-η₂)) / (N' : ℝ) := by
      simp only [B_shift]
      field_simp [ne_of_gt hN'_posR]
      ring
    have hdiv_le : ‖∑ n ∈ range N', fDigit q α (n ^ 2)‖ ^ 2 / (N' : ℝ) ^ 2 ≤ C_tot * P := by
      have h1 : ‖∑ n ∈ range N', fDigit q α (n ^ 2)‖ ^ 2 / (N' : ℝ) ^ 2 ≤
          (2 * (N' : ℝ) ^ 2 / (R : ℝ) + 4 * (N' : ℝ) * (R : ℝ) + 4 * (N' : ℝ) * B_shift) / (N' : ℝ) ^ 2 :=
        div_le_div_of_nonneg_right hvdc_B (sq_nonneg _)
      rw [hdiv_eq] at h1
      have hsum7 : 2 / (R : ℝ) + 4 * (R : ℝ) / (N' : ℝ) + 32 / (H : ℝ) +
          128 * Real.sqrt (((q ^ lam : ℕ) : ℝ) * (2 + Real.log (N' : ℝ)) / (H : ℝ)) / (N' : ℝ) +
          4 * (q : ℝ) ^ 2 * (Q : ℝ) ^ (2 - δ₁) * (3 + Real.log (Q : ℝ)) / (N' : ℝ) +
          4 * ((μ * q + 1 : ℕ) : ℝ) ^ (q + 1) * (D * (M : ℝ) * (q : ℝ) ^ 2 * (Q : ℝ) ^ (1 - δ₁)) / (N' : ℝ) +
          4 * ((μ * q + 1 : ℕ) : ℝ) ^ (q + 1) *
            (24 * C₂ * ((Nat.log 2 (Q + 1) + 2 : ℕ) : ℝ) * (Q : ℝ) ^ 2 * (D / (2 * (R : ℝ))) ^ (-η₂)) / (N' : ℝ) ≤
          C_tot * P := by
        simp only [C_tot]; linarith
      exact le_trans h1 hsum7
    rwa [div_le_iff₀ (sq_pos_of_pos hN'_posR)] at hdiv_le
  have hS'_norm : ‖∑ n ∈ range N', fDigit q α (n ^ 2)‖ ≤ Real.sqrt (C_tot * P) * (N : ℝ) := by
    have hC_nn : 0 ≤ C_tot * P := by
      have : 0 ≤ C_tot := by positivity
      have : 0 ≤ P := by positivity
      positivity
    have h1 : ‖∑ n ∈ range N', fDigit q α (n ^ 2)‖ ≤ Real.sqrt (C_tot * P) * (N' : ℝ) := by
      have hsq : ‖∑ n ∈ range N', fDigit q α (n ^ 2)‖ ^ 2 ≤ (Real.sqrt (C_tot * P) * (N' : ℝ)) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hC_nn]; exact hS'_sq
      have hrhs_nn : 0 ≤ Real.sqrt (C_tot * P) * (N' : ℝ) :=
        mul_nonneg (Real.sqrt_nonneg (C_tot * P)) (le_of_lt hN'_posR)
      nlinarith only [hsq, norm_nonneg (∑ n ∈ range N', fDigit q α (n ^ 2)), hrhs_nn]
    have hN'_leR : (N' : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN'_le_N
    exact le_trans h1 (mul_le_mul_of_nonneg_left hN'_leR (Real.sqrt_nonneg _))
  have hCP : C_tot * P = C_tot * (((ν + 1 : ℕ) : ℝ) ^ (q + 2)) * (q : ℝ) ^ (-c_min * (ν : ℝ)) := by
    simp only [P]; ring
  rw [hCP] at hS'_norm
  linarith only [htail, hS'_norm]

theorem exp_sum_squares_o_N {q : ℕ} (hq : 2 ≤ q) (α : ℝ)
    (halpha : ∀ k : ℤ, ((q - 1 : ℕ) : ℝ) * α ≠ k) :
    ∀ ε : ℝ, 0 < ε →
      ∃ N₀ : ℕ, 2 ≤ N₀ ∧
        ∀ N : ℕ, N₀ ≤ N →
          ‖∑ n ∈ range N, fDigit q α (n ^ 2)‖ ≤ ε * (N : ℝ) := by
  intro ε hε
  rcases l1_fHat_bound hq α with ⟨δ₁, hδ₁_pos, hδ₁_le1, hL1⟩
  rcases coset_l2_fHat_bound hq α halpha with ⟨C₂, η₂, hC₂_pos, hη₂_pos, hL2⟩
  set β : ℝ := min (1 / 16 : ℝ) (min (δ₁ / 32) (δ₁ * η₂ / 64))
  have hβ_pos : 0 < β := lt_min (by norm_num) (lt_min (by linarith) (by positivity))
  have hβ_16 : β ≤ 1 / 16 := min_le_left _ _
  have hβ_δ : β ≤ δ₁ / 32 := le_trans (min_le_right _ _) (min_le_left _ _)
  have hβ_η : β ≤ δ₁ * η₂ / 64 := le_trans (min_le_right _ _) (min_le_right _ _)
  set c_min : ℝ := min β (min (δ₁ / 4) (δ₁ * η₂ / 8))
  have hc_pos : 0 < c_min := lt_min hβ_pos (lt_min (by linarith) (by positivity))
  have hqR_gt1 : (1 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 1 < q)
  have hlogq_pos : 0 < Real.log (q : ℝ) := Real.log_pos hqR_gt1
  set C_tot : ℝ :=
    2 * (q : ℝ) + 8 * (q : ℝ) + 1152 * (q : ℝ) +
    1536 * (q : ℝ) * (2 + Real.log (q : ℝ)) +
    8 * (q : ℝ) ^ 4 * (3 + Real.log (q : ℝ)) +
    4 * (q : ℝ) ^ (q + 3) +
    192 * C₂ * (q : ℝ) ^ (q + 3) * ((q + 2 : ℕ) : ℝ) * (q : ℝ) ^ η₂
  have hC_tot_nn : 0 ≤ C_tot := by positivity
  rcases poly_mul_exp_decay_small hq 0 (by positivity : (0 : ℝ) ≤ (q : ℝ)) hc_pos (ε / 2) (by linarith) with
    ⟨ν₁, _, hν₁⟩
  rcases poly_mul_exp_decay_small hq (q + 2) hC_tot_nn hc_pos ((ε / 2) ^ 2) (by positivity) with
    ⟨ν₂, _, hν₂⟩
  set ν₀ : ℕ := max (max 100 (Nat.ceil (20 / β) + 1)) (max ν₁ ν₂)
  refine ⟨max 2 (q ^ ν₀), le_max_left _ _, ?_⟩
  intro N hN
  have hN_ge2 : 2 ≤ N := le_trans (le_max_left _ _) hN
  have hN_ge_pow : q ^ ν₀ ≤ N := le_trans (le_max_right _ _) hN
  have hlog_ge : ν₀ ≤ Nat.log q N := Nat.le_log_of_pow_le (by omega) hN_ge_pow
  set ν : ℕ := Nat.log q N + 1
  have hν_ge : ν₀ ≤ ν := by omega
  have hν_100 : 100 ≤ ν := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hν_ge
  have hβν : 20 ≤ β * (ν : ℝ) := by
    have h1 : Nat.ceil (20 / β) ≤ ν :=
      le_trans (Nat.le_succ _) (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hν_ge)
    have h2 : 20 / β ≤ (ν : ℝ) := le_trans (Nat.le_ceil _) (by exact_mod_cast h1)
    have hmul := mul_le_mul_of_nonneg_left h2 (le_of_lt hβ_pos)
    have hsimp : β * (20 / β) = 20 := mul_div_cancel₀ 20 (ne_of_gt hβ_pos)
    linarith
  have hscale := exp_sum_squares_fixed_scale hq α hδ₁_pos hδ₁_le1 hC₂_pos hη₂_pos
    hβ_pos hβ_16 hβ_δ hβ_η hL1 hL2 (by omega : 1 ≤ N) hν_100 hβν
  have hpart1 : (q : ℝ) * (q : ℝ) ^ (-c_min * (ν : ℝ)) ≤ ε / 2 := by
    have h1 := hν₁ ν (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hν_ge)
    simpa only [pow_zero, mul_one] using h1
  have hpart2 : Real.sqrt (C_tot * (((ν + 1 : ℕ) : ℝ) ^ (q + 2)) * (q : ℝ) ^ (-c_min * (ν : ℝ))) ≤ ε / 2 := by
    have h1 := hν₂ ν (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hν_ge)
    calc Real.sqrt (C_tot * (((ν + 1 : ℕ) : ℝ) ^ (q + 2)) * (q : ℝ) ^ (-c_min * (ν : ℝ)))
        ≤ Real.sqrt ((ε / 2) ^ 2) := Real.sqrt_le_sqrt h1
      _ = ε / 2 := Real.sqrt_sq (by linarith)
  have hsum_eps : (q : ℝ) * (q : ℝ) ^ (-c_min * (ν : ℝ)) +
      Real.sqrt (C_tot * (((ν + 1 : ℕ) : ℝ) ^ (q + 2)) * (q : ℝ) ^ (-c_min * (ν : ℝ))) ≤ ε := by
    linarith
  calc ‖∑ n ∈ range N, fDigit q α (n ^ 2)‖
      ≤ ((q : ℝ) * (q : ℝ) ^ (-c_min * (ν : ℝ)) +
          Real.sqrt (C_tot * (((ν + 1 : ℕ) : ℝ) ^ (q + 2)) * (q : ℝ) ^ (-c_min * (ν : ℝ)))) * (N : ℝ) := hscale
    _ ≤ ε * (N : ℝ) := mul_le_mul_of_nonneg_right hsum_eps (Nat.cast_nonneg N)

private lemma mauduit_rivat_main (q m a : ℕ)
    (hq : 2 ≤ q) (hm : 1 ≤ m) (hcop : Nat.Coprime m (q - 1))
    (ε : ℝ) (hε : 0 < ε) :
    ∃ N₀ : ℕ, 2 ≤ N₀ ∧
      ∀ N : ℕ, N₀ ≤ N →
        |((((Finset.Icc 1 N).filter
              (fun n : ℕ => (Nat.digits q (n ^ 2)).sum % m = a % m)).card : ℝ)) -
         ((N : ℝ) / (m : ℝ))| ≤
          ε * (N : ℝ) := by
  by_cases hm1 : m = 1
  · refine ⟨2, le_rfl, fun N _ => ?_⟩
    subst hm1
    have hfilt : (Finset.Icc 1 N).filter (fun n : ℕ => (Nat.digits q (n ^ 2)).sum % 1 = a % 1) =
        Finset.Icc 1 N := by
      ext n; simp [Nat.mod_one]
    rw [hfilt, Nat.card_Icc]
    have hcard : N + 1 - 1 = N := by omega
    rw [hcard, Nat.cast_one, div_one, sub_self, abs_zero]
    positivity
  · have hm2 : 2 ≤ m := by omega
    have hm_pos : 0 < m := by omega
    have hmR_pos : (0 : ℝ) < (m : ℝ) := by positivity
    have hmC_ne : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    -- Step 1: For every 1 ≤ h < m, ((q - 1) * (h / m)) is not an integer
    have halpha_h : ∀ h ∈ Finset.Ico 1 m, ∀ k : ℤ,
        ((q - 1 : ℕ) : ℝ) * ((h : ℝ) / (m : ℝ)) ≠ (k : ℝ) := by
      intro h hh k hk
      simp only [Finset.mem_Ico] at hh
      have hmul : ((q - 1 : ℕ) : ℝ) * (h : ℝ) = (k : ℝ) * (m : ℝ) := by
        have h1 : ((q - 1 : ℕ) : ℝ) * ((h : ℝ) / (m : ℝ)) * (m : ℝ) = (k : ℝ) * (m : ℝ) :=
          congrArg (fun z : ℝ => z * (m : ℝ)) hk
        have hsimp : ((q - 1 : ℕ) : ℝ) * ((h : ℝ) / (m : ℝ)) * (m : ℝ) = ((q - 1 : ℕ) : ℝ) * (h : ℝ) := by
          field_simp [ne_of_gt hmR_pos]
        linarith
      have hk_nn : (0 : ℤ) ≤ k := by
        have hkr : (0 : ℝ) ≤ (k : ℝ) := by nlinarith [show (0 : ℝ) ≤ ((q - 1 : ℕ) : ℝ) * (h : ℝ) by positivity]
        exact_mod_cast hkr
      have hnat : (q - 1) * h = k.toNat * m := by
        have hk_eq : (k : ℝ) = (k.toNat : ℝ) := by
          have : k = (k.toNat : ℤ) := (Int.toNat_of_nonneg hk_nn).symm
          exact_mod_cast this
        rw [hk_eq] at hmul
        exact_mod_cast hmul
      have hdvd_prod : m ∣ h * (q - 1) := ⟨k.toNat, by linarith⟩
      have hdvd_h : m ∣ h := hcop.dvd_of_dvd_mul_right hdvd_prod
      have hm_le_h : m ≤ h := Nat.le_of_dvd (by omega) hdvd_h
      omega
    -- Step 2: Obtain uniform threshold N₀ across all h ∈ Ico 1 m
    have hex_h : ∀ h ∈ Finset.Ico 1 m, ∃ N₀ : ℕ, 2 ≤ N₀ ∧
        ∀ N : ℕ, N₀ ≤ N →
          ‖∑ n ∈ Finset.range N, fDigit q ((h : ℝ) / (m : ℝ)) (n ^ 2)‖ ≤
            (ε / 2) * (N : ℝ) :=
      fun h hh => exp_sum_squares_o_N hq ((h : ℝ) / (m : ℝ))
        (halpha_h h hh) (ε / 2) (by linarith)
    choose N₀_fn hN₀_ge2 hN₀_bd using hex_h
    set N₀ : ℕ := max (max 2 (Nat.ceil (4 / ε) + 1))
      ((Finset.Ico 1 m).sup (fun h => if hh : h ∈ Finset.Ico 1 m then N₀_fn h hh else 0))
    refine ⟨N₀, le_trans (le_max_left _ _) (le_max_left _ _), ?_⟩
    intro N hN
    have hN1 : 1 ≤ N := by
      have : 2 ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hN
      omega
    -- Step 3: Character orthogonality identity in ℂ
    have hind : ∀ n : ℕ,
        (if (Nat.digits q (n ^ 2)).sum % m = a % m then (1 : ℂ) else 0) =
        ((1 : ℂ) / (m : ℂ)) +
          ((1 : ℂ) / (m : ℂ)) * ∑ h ∈ Finset.Ico 1 m,
            eAdd (-(h : ℝ) * (a : ℝ) / (m : ℝ)) *
              fDigit q ((h : ℝ) / (m : ℝ)) (n ^ 2) := by
      intro n
      set s := (Nat.digits q (n ^ 2)).sum
      have horth := sum_eAdd_div_eq_ite m hm_pos ((s : ℤ) - (a : ℤ))
      have hdvd_iff : (m : ℤ) ∣ ((s : ℤ) - (a : ℤ)) ↔ s % m = a % m := by
        rw [← Int.modEq_iff_dvd]
        change (a : ℤ) % (m : ℤ) = (s : ℤ) % (m : ℤ) ↔ s % m = a % m
        simp only [← Int.natCast_emod, Int.ofNat_inj]
        exact eq_comm
      have hsplit_h :
          ∑ h ∈ Finset.range m, eAdd ((((s : ℤ) - (a : ℤ) : ℤ) : ℝ) * (h : ℝ) / (m : ℝ)) =
          1 + ∑ h ∈ Finset.Ico 1 m,
            eAdd (-(h : ℝ) * (a : ℝ) / (m : ℝ)) *
              fDigit q ((h : ℝ) / (m : ℝ)) (n ^ 2) := by
        have hrange : Finset.range m = insert 0 (Finset.Ico 1 m) := by
          ext h; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
        rw [hrange, Finset.sum_insert (by simp)]
        have h0 : eAdd ((((s : ℤ) - (a : ℤ) : ℤ) : ℝ) * ((0 : ℕ) : ℝ) / (m : ℝ)) = 1 := by
          simp [eAdd_zero]
        rw [h0]
        congr 1
        refine Finset.sum_congr rfl fun h _ => ?_
        unfold fDigit sumDigits
        rw [← eAdd_add]
        refine congrArg eAdd ?_
        have hs_eq : ((Nat.digits q (n ^ 2)).sum : ℝ) = (s : ℝ) := rfl
        rw [hs_eq, Int.cast_sub, Int.cast_natCast, Int.cast_natCast]
        ring
      have hite :
          (if (m : ℤ) ∣ ((s : ℤ) - (a : ℤ)) then (m : ℂ) else 0) =
          (if s % m = a % m then (m : ℂ) else 0) := by
        by_cases h : s % m = a % m <;> simp [h, hdvd_iff]
      rw [hsplit_h, hite] at horth
      have hdiv : ((1 : ℂ) / (m : ℂ)) * (1 + ∑ h ∈ Finset.Ico 1 m,
          eAdd (-(h : ℝ) * (a : ℝ) / (m : ℝ)) * fDigit q ((h : ℝ) / (m : ℝ)) (n ^ 2)) =
          ((1 : ℂ) / (m : ℂ)) * (if s % m = a % m then (m : ℂ) else 0) :=
        congrArg (fun z : ℂ => ((1 : ℂ) / (m : ℂ)) * z) horth
      rw [mul_add, mul_one] at hdiv
      rw [hdiv]
      split_ifs <;> simp [hmC_ne]
    have hcountC :
        ((((Finset.Icc 1 N).filter (fun n : ℕ => (Nat.digits q (n ^ 2)).sum % m = a % m)).card : ℝ) : ℂ) -
          ((N : ℂ) / (m : ℂ)) =
        ((1 : ℂ) / (m : ℂ)) * ∑ h ∈ Finset.Ico 1 m,
          eAdd (-(h : ℝ) * (a : ℝ) / (m : ℝ)) *
            ∑ n ∈ Finset.Icc 1 N, fDigit q ((h : ℝ) / (m : ℝ)) (n ^ 2) := by
      have hcard_sum :
          ((((Finset.Icc 1 N).filter (fun n : ℕ => (Nat.digits q (n ^ 2)).sum % m = a % m)).card : ℝ) : ℂ) =
          ∑ n ∈ Finset.Icc 1 N, (if (Nat.digits q (n ^ 2)).sum % m = a % m then (1 : ℂ) else 0) := by
        rw [Finset.sum_boole, Complex.ofReal_natCast]
      rw [hcard_sum, Finset.sum_congr rfl (fun n _ => hind n), Finset.sum_add_distrib]
      have hmain_term : ∑ _n ∈ Finset.Icc 1 N, ((1 : ℂ) / (m : ℂ)) = (N : ℂ) / (m : ℂ) := by
        rw [Finset.sum_const, Nat.card_Icc, show N + 1 - 1 = N by omega, nsmul_eq_mul]
        ring
      rw [hmain_term, add_sub_cancel_left, ← Finset.mul_sum, Finset.sum_comm]
      congr 1
      refine Finset.sum_congr rfl fun h _ => (Finset.mul_sum _ _ _).symm
    -- Step 4: Take norms and bound each h ∈ Ico 1 m by ε * N
    have hnorm_eq :
        |((((Finset.Icc 1 N).filter
              (fun n : ℕ => (Nat.digits q (n ^ 2)).sum % m = a % m)).card : ℝ)) -
         ((N : ℝ) / (m : ℝ))| =
        ‖((((Finset.Icc 1 N).filter
              (fun n : ℕ => (Nat.digits q (n ^ 2)).sum % m = a % m)).card : ℝ) : ℂ) -
          ((N : ℂ) / (m : ℂ))‖ := by
      rw [← Complex.ofReal_natCast, ← Complex.ofReal_natCast, ← Complex.ofReal_div,
        ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    rw [hnorm_eq, hcountC, norm_mul, norm_div, norm_one, Complex.norm_natCast]
    have h2_le : (2 : ℝ) ≤ (ε / 2) * (N : ℝ) := by
      have hceil : 4 / ε ≤ (N : ℝ) := by
        have h1 : Nat.ceil (4 / ε) ≤ N :=
          le_trans (Nat.le_succ _) (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hN)
        exact le_trans (Nat.le_ceil _) (by exact_mod_cast h1)
      have hmul := mul_le_mul_of_nonneg_left hceil (by linarith : 0 ≤ ε / 2)
      have hsimp : (ε / 2) * (4 / ε) = 2 := by field_simp [ne_of_gt hε]; ring
      linarith
    have hsum_h :
        ‖∑ h ∈ Finset.Ico 1 m,
          eAdd (-(h : ℝ) * (a : ℝ) / (m : ℝ)) *
            ∑ n ∈ Finset.Icc 1 N, fDigit q ((h : ℝ) / (m : ℝ)) (n ^ 2)‖ ≤
        (m : ℝ) * (ε * (N : ℝ)) := by
      calc _ ≤ ∑ h ∈ Finset.Ico 1 m,
              ‖eAdd (-(h : ℝ) * (a : ℝ) / (m : ℝ)) *
                ∑ n ∈ Finset.Icc 1 N, fDigit q ((h : ℝ) / (m : ℝ)) (n ^ 2)‖ :=
            norm_sum_le _ _
        _ ≤ ∑ _h ∈ Finset.Ico 1 m, (ε * (N : ℝ)) := by
            refine Finset.sum_le_sum fun h hh => ?_
            rw [norm_mul, norm_eAdd, one_mul]
            have hN_ge_h : N₀_fn h hh ≤ N := by
              have hle_sup : N₀_fn h hh ≤
                  (Finset.Ico 1 m).sup (fun h' => if hh' : h' ∈ Finset.Ico 1 m then N₀_fn h' hh' else 0) := by
                have h1 := Finset.le_sup (f := fun h' => if hh' : h' ∈ Finset.Ico 1 m then N₀_fn h' hh' else 0) hh
                simpa only [hh, dite_true] using h1
              exact le_trans hle_sup (le_trans (le_max_right _ _) hN)
            have hrange_bd := hN₀_bd h hh N hN_ge_h
            have hdiff := Icc_sum_sub_range_sum
              (fun n => fDigit q ((h : ℝ) / (m : ℝ)) (n ^ 2)) hN1
            have hdiff_norm :
                ‖(∑ n ∈ Finset.Icc 1 N, fDigit q ((h : ℝ) / (m : ℝ)) (n ^ 2)) -
                 (∑ n ∈ Finset.range N, fDigit q ((h : ℝ) / (m : ℝ)) (n ^ 2))‖ ≤ 2 := by
              rw [hdiff]
              calc ‖fDigit q ((h : ℝ) / (m : ℝ)) (N ^ 2) -
                      fDigit q ((h : ℝ) / (m : ℝ)) (0 ^ 2)‖
                  ≤ ‖fDigit q ((h : ℝ) / (m : ℝ)) (N ^ 2)‖ +
                      ‖fDigit q ((h : ℝ) / (m : ℝ)) (0 ^ 2)‖ := norm_sub_le _ _
                _ = 2 := by simp only [norm_fDigit]; norm_num
            have htri := norm_le_add_sub
              (∑ n ∈ Finset.Icc 1 N, fDigit q ((h : ℝ) / (m : ℝ)) (n ^ 2))
              (∑ n ∈ Finset.range N, fDigit q ((h : ℝ) / (m : ℝ)) (n ^ 2))
            linarith
        _ = ((m - 1 : ℕ) : ℝ) * (ε * (N : ℝ)) := by simp [nsmul_eq_mul]
        _ ≤ (m : ℝ) * (ε * (N : ℝ)) :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast (Nat.sub_le m 1)) (by positivity)
    calc (1 / (m : ℝ)) *
            ‖∑ h ∈ Finset.Ico 1 m,
              eAdd (-(h : ℝ) * (a : ℝ) / (m : ℝ)) *
                ∑ n ∈ Finset.Icc 1 N, fDigit q ((h : ℝ) / (m : ℝ)) (n ^ 2)‖
        ≤ (1 / (m : ℝ)) * ((m : ℝ) * (ε * (N : ℝ))) :=
          mul_le_mul_of_nonneg_left hsum_h (by positivity)
      _ = ε * (N : ℝ) := by field_simp [ne_of_gt hmR_pos]

end

end MauduitRivat2009

theorem Conjectures.Goldbach.MauduitRivat2009SumOfDigitsSquaresGelfond : (letI := Classical.propDecidable;
∀ (q m a : ℕ),
  2 ≤ q → 1 ≤ m → Nat.Coprime m (q - 1) →
  ∀ ε : ℝ, 0 < ε →
    ∃ N₀ : ℕ, 2 ≤ N₀ ∧
      ∀ N : ℕ, N₀ ≤ N →
        |((((Finset.Icc 1 N).filter
              (fun n : ℕ => (Nat.digits q (n ^ 2)).sum % m = a % m)).card : ℝ)) -
         ((N : ℝ) / (m : ℝ))| ≤
          ε * (N : ℝ)) := by
  intro q m a hq hm hcop ε hε
  rcases MauduitRivat2009.mauduit_rivat_main q m a hq hm hcop ε hε with ⟨N₀, hN₀, hbound⟩
  refine ⟨N₀, hN₀, fun N hN => ?_⟩
  convert hbound N hN using 4
  congr 1
  exact Finset.filter_congr_decidable _ _ _
