import Mathlib
import Conjectures.Goldbach.MauduitRivat2010SumOfDigitsPrimesGelfond.FourierDigits
import Conjectures.Goldbach.MauduitRivat2010SumOfDigitsPrimesGelfond.CosetL2
import Conjectures.Goldbach.MauduitRivat2010SumOfDigitsPrimesGelfond.SumTools
import Conjectures.Goldbach.MauduitRivat2010SumOfDigitsPrimesGelfond.TypeOneAndDivisor
import Conjectures.Goldbach.MauduitRivat2010SumOfDigitsPrimesGelfond.TypeTwoBilinear
import Conjectures.Goldbach.MauduitRivat2010SumOfDigitsPrimesGelfond.TypeTwoAssembly

open scoped BigOperators
open Finset Filter Asymptotics Topology

namespace MauduitRivat2010

noncomputable section

-- Prime Number Theorem asymptotic directly from Mathlib's unconditional Nat.isEquivalent_primeCounting
lemma pnt_asymp {ε : ℝ} (hε : 0 < ε) :
    ∃ X₀ : ℝ, 4 ≤ X₀ ∧ ∀ x : ℝ, X₀ ≤ x →
      |((((Finset.Icc 2 ⌊x⌋₊).filter Nat.Prime).card : ℝ)) - x / Real.log x| ≤
        ε * (x / Real.log x) := by
  have hne : ∀ᶠ x : ℝ in atTop, x / Real.log x ≠ 0 := by
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
    exact div_ne_zero (by linarith) (Real.log_pos hx).ne'
  have hratio : Tendsto (fun x : ℝ => (Nat.primeCounting ⌊x⌋₊ : ℝ) / (x / Real.log x)) atTop (𝓝 1) :=
    (isEquivalent_iff_tendsto_one hne).mp Nat.isEquivalent_primeCounting
  have hev : ∀ᶠ x : ℝ in atTop,
      4 ≤ x ∧ |(Nat.primeCounting ⌊x⌋₊ : ℝ) - x / Real.log x| ≤ ε * (x / Real.log x) := by
    filter_upwards [(tendsto_order.1 hratio).1 (1 - ε) (by linarith),
      (tendsto_order.1 hratio).2 (1 + ε) (by linarith),
      eventually_ge_atTop (4 : ℝ)] with x hlo hhi hx4
    refine ⟨hx4, ?_⟩
    have hxlog_pos : 0 < x / Real.log x := div_pos (by linarith) (Real.log_pos (by linarith))
    have hlo' : (1 - ε) * (x / Real.log x) ≤ (Nat.primeCounting ⌊x⌋₊ : ℝ) :=
      ((lt_div_iff₀ hxlog_pos).1 hlo).le
    have hhi' : (Nat.primeCounting ⌊x⌋₊ : ℝ) ≤ (1 + ε) * (x / Real.log x) :=
      ((div_lt_iff₀ hxlog_pos).1 hhi).le
    rw [abs_le]
    constructor <;> linarith
  rcases eventually_atTop.mp hev with ⟨X₁, hX₁⟩
  refine ⟨max 4 X₁, le_max_left _ _, ?_⟩
  intro x hx
  have h1 := (hX₁ x (le_trans (le_max_right _ _) hx)).2
  have hcard : ((Finset.Icc 2 ⌊x⌋₊).filter Nat.Prime).card = Nat.primeCounting ⌊x⌋₊ := by
    have hfilt : (Finset.Icc 2 ⌊x⌋₊).filter Nat.Prime = (range (⌊x⌋₊ + 1)).filter Nat.Prime := by
      ext p; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_range]
      constructor
      · rintro ⟨⟨_, hle⟩, hp⟩; exact ⟨by omega, hp⟩
      · rintro ⟨hlt, hp⟩; exact ⟨⟨hp.two_le, by omega⟩, hp⟩
    rw [hfilt, ← Nat.count_eq_card_filter_range]
    rfl
  rwa [hcard]

-- Power-saving bound for ∑_{n=1}^N Λ(n) * fDigit q α n
theorem exp_sum_vonMangoldt_power_saving {q : ℕ} (hq : 2 ≤ q) (α : ℝ)
    (halpha : ∀ k : ℤ, ((q - 1 : ℕ) : ℝ) * α ≠ k) :
    ∃ (σ : ℝ) (N₀ : ℕ), 0 < σ ∧ σ ≤ 1 / 64 ∧
      ∀ N : ℕ, N₀ ≤ N →
        ‖∑ n ∈ Finset.Icc 1 N, (ArithmeticFunction.vonMangoldt n : ℂ) * fDigit q α n‖ ≤
          (N : ℝ) ^ (1 - σ) := by
  rcases coset_l2_fHat_bound hq α halpha with ⟨C₂, η₂_raw, hC₂_pos, hη₂_raw_pos, hL2_raw⟩
  set η₂ : ℝ := min η₂_raw 1
  have hη₂_pos : 0 < η₂ := lt_min hη₂_raw_pos zero_lt_one
  have hη₂_le1 : η₂ ≤ 1 := min_le_right _ _
  have hL2_all : ∀ (μ w h₀ : ℕ), w ∣ q ^ μ → 1 ≤ w →
      ∑ x ∈ (range (q ^ μ)).filter (fun x => x % w = h₀ % w),
        ‖fHat q α μ (x : ℤ)‖ ^ 2 ≤ C₂ * (w : ℝ) ^ (-η₂) := by
    intro μ w h₀ hwd hw1
    refine le_trans (hL2_raw μ w h₀ hwd hw1) ?_
    refine mul_le_mul_of_nonneg_left ?_ (le_of_lt hC₂_pos)
    exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hw1) (by linarith [min_le_left η₂_raw 1])
  set θ₀ : ℝ := min (1 / 16) (η₂ / 16)
  have hθ₀_pos : 0 < θ₀ := lt_min (by norm_num) (by positivity)
  have hθ₀_le16 : θ₀ ≤ 1 / 16 := min_le_left _ _
  have hθ₀_le_eta : θ₀ ≤ η₂ / 16 := min_le_right _ _
  rcases type2_hyperbola_bound hq α halpha hθ₀_pos (by linarith) with ⟨σ₂, N₂, hσ₂_pos, hσ₂_le, htype2⟩
  rcases divisor_card_le_rpow (ε := σ₂ / 4) (by positivity) with ⟨C_d, hCd_pos, hdiv_bd⟩
  set σ : ℝ := min (σ₂ / 4) (η₂ / 16)
  have hσ_pos : 0 < σ := lt_min (by positivity) (by positivity)
  have hσ_le64 : σ ≤ 1 / 64 := le_trans (min_le_left _ _) (by linarith)
  have h2ge2 : (2 : ℕ) ≤ 2 := le_rfl
  -- Thresholds in terms of J = Nat.log 2 N
  rcases exists_rpow_ge h2ge2 (4 : ℝ) θ₀ hθ₀_pos with ⟨m₁, hm₁⟩
  rcases exists_poly_mul_rpow_le h2ge2 (12 : ℝ) (1 / 2) (by norm_num) 1 with ⟨m₂, hm₂⟩
  set A₁ : ℝ := 120 * (q : ℝ) * (2 * (q : ℝ) + 4) * (Real.sqrt C₂ + 1)
  rcases exists_poly_mul_rpow_le h2ge2 A₁ (η₂ / 4) (by positivity) 2 with ⟨m₃, hm₃⟩
  rcases exists_poly_mul_rpow_le h2ge2 (4 * C_d) (σ₂ / 2) (by positivity) 1 with ⟨m₄, hm₄⟩
  set m₀ : ℕ := max 4 (max (Nat.log 2 (N₂ + 1) + 1) (max m₁ (max m₂ (max m₃ m₄))))
  refine ⟨σ, 2 ^ m₀, hσ_pos, hσ_le64, ?_⟩
  intro N hN_ge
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
  -- Choose U = V = ⌊N ^ θ₀⌋₊
  set U : ℕ := Nat.floor ((N : ℝ) ^ θ₀)
  have hNθ_ge4 : (4 : ℝ) ≤ (N : ℝ) ^ θ₀ :=
    le_trans (hm₁ J (le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hJ_ge_m0))
      (hN_rpow_ge θ₀ (le_of_lt hθ₀_pos))
  have hU1 : 1 ≤ U := Nat.le_floor (by norm_num; linarith)
  have hU_le : (U : ℝ) ≤ (N : ℝ) ^ θ₀ := Nat.floor_le (by positivity)
  have hU_ge : (N : ℝ) ^ θ₀ / 2 ≤ (U : ℝ) := by
    have h1 : (N : ℝ) ^ θ₀ - 1 < (U : ℝ) := Nat.sub_one_lt_floor _
    linarith
  have hUUN : U * U ≤ N := by
    have hR : ((U * U : ℕ) : ℝ) ≤ (N : ℝ) := by
      rw [Nat.cast_mul]
      calc (U : ℝ) * (U : ℝ) ≤ (N : ℝ) ^ θ₀ * (N : ℝ) ^ θ₀ :=
            mul_le_mul hU_le hU_le (Nat.cast_nonneg U) (by positivity)
        _ = (N : ℝ) ^ (2 * θ₀) := by rw [← Real.rpow_add hNpos]; congr 1; ring
        _ ≤ (N : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hNge1 (by linarith)
        _ = (N : ℝ) := Real.rpow_one _
    exact_mod_cast hR
  -- Type I scale: Q = q ^ (Nat.log q (2 * N) + 1), so 2 * N < Q ≤ 2 * q * N
  set lam : ℕ := Nat.log q (2 * N) + 1
  set Q : ℕ := q ^ lam
  have h2N_lt_Q : 2 * N < Q := Nat.lt_pow_succ_log_self (by omega) (2 * N)
  have hQ_le : Q ≤ 2 * q * N := by
    have h1 : q ^ Nat.log q (2 * N) ≤ 2 * N := Nat.pow_log_le_self q (by omega)
    dsimp only [Q, lam]
    rw [pow_succ]
    nlinarith
  set B₁ : ℝ := 10 * ((Nat.log 2 (Q + 1) + 2 : ℕ) : ℝ) * Real.sqrt C₂ * (Q : ℝ) *
      ((Q : ℝ) / ((U * U : ℕ) : ℝ)) ^ (-η₂ / 2)
  have hB₁_nn : 0 ≤ B₁ := by
    dsimp only [B₁]
    have : 0 ≤ ((Q : ℝ) / ((U * U : ℕ) : ℝ)) ^ (-η₂ / 2) := Real.rpow_nonneg (by positivity) _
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
    refine le_trans hsingle ?_
    dsimp only [B₁]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have hbase_pos : 0 < (Q : ℝ) / ((U * U : ℕ) : ℝ) := by positivity
    have hle : (Q : ℝ) / ((U * U : ℕ) : ℝ) ≤ (Q : ℝ) / (d : ℝ) :=
      div_le_div_of_nonneg_left (Nat.cast_nonneg Q) (by exact_mod_cast hd.1) (by exact_mod_cast hd.2)
    have hneg : -η₂ / 2 = -(η₂ / 2) := by ring
    rw [hneg, Real.rpow_neg (by positivity), Real.rpow_neg (le_of_lt hbase_pos)]
    exact inv_anti₀ (Real.rpow_pos_of_pos hbase_pos (η₂ / 2))
      (Real.rpow_le_rpow (le_of_lt hbase_pos) hle (by positivity))
  -- Apply Vaughan decomposition
  have hvaugh := vaughan_sum_bound (fDigit q α) (fun n => by rw [norm_fDigit]) hU1 hU1 hUUN hB₁_nn hType1
  -- Bound Term 0: U * log N ≤ (1/6) * N^(1 - σ)
  have hT0 : (U : ℝ) * Real.log (N : ℝ) ≤ (1 / 6) * (N : ℝ) ^ (1 - σ) := by
    have h1 : (U : ℝ) * Real.log (N : ℝ) ≤ ((J + 1 : ℕ) : ℝ) * (N : ℝ) ^ θ₀ := by
      calc (U : ℝ) * Real.log (N : ℝ) ≤ (N : ℝ) ^ θ₀ * ((J + 1 : ℕ) : ℝ) :=
            mul_le_mul hU_le hlogN_le (Real.log_nonneg hNge1) (by positivity)
        _ = _ := by ring
    have h2 : (N : ℝ) ^ θ₀ ≤ (N : ℝ) ^ (-(1 / 2 : ℝ)) * (N : ℝ) ^ (1 - σ) := by
      rw [← Real.rpow_add hNpos]
      exact Real.rpow_le_rpow_of_exponent_le hNge1 (by linarith)
    have hpoly := hm₂ J (le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _)
      (le_trans (le_max_right _ _) (le_max_right _ _)))) hJ_ge_m0)
    calc (U : ℝ) * Real.log (N : ℝ)
        ≤ ((J + 1 : ℕ) : ℝ) * ((N : ℝ) ^ (-(1 / 2 : ℝ)) * (N : ℝ) ^ (1 - σ)) :=
          le_trans h1 (mul_le_mul_of_nonneg_left h2 (by positivity))
      _ = (((J + 1 : ℕ) : ℝ) * (N : ℝ) ^ (-(1 / 2 : ℝ))) * (N : ℝ) ^ (1 - σ) := by ring
      _ ≤ (12 * ((J + 1 : ℕ) : ℝ) ^ 1 * (2 : ℝ) ^ (-(1 / 2 : ℝ) * (J : ℝ))) * (N : ℝ) ^ (1 - σ) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          have h3 := hN_rpow_neg (1 / 2) (by norm_num)
          have h4 : ((J + 1 : ℕ) : ℝ) ≤ 12 * ((J + 1 : ℕ) : ℝ) ^ 1 := by rw [pow_one]; linarith [show (0 : ℝ) ≤ ((J + 1 : ℕ) : ℝ) by positivity]
          exact mul_le_mul h4 h3 (by positivity) (by positivity)
      _ ≤ (1 / 6) * (N : ℝ) ^ (1 - σ) := mul_le_mul_of_nonneg_right hpoly (by positivity)
  -- Bound Term 1 (Type I): 3 * (U * U) * log N * (B₁ + 1) ≤ (1/6) * N^(1 - σ)
  have hT1 : 3 * ((U * U : ℕ) : ℝ) * Real.log (N : ℝ) * (B₁ + 1) ≤ (1 / 6) * (N : ℝ) ^ (1 - σ) := by
    have hUU_le : ((U * U : ℕ) : ℝ) ≤ (N : ℝ) ^ (2 * θ₀) := by
      rw [Nat.cast_mul]
      calc (U : ℝ) * (U : ℝ) ≤ (N : ℝ) ^ θ₀ * (N : ℝ) ^ θ₀ :=
            mul_le_mul hU_le hU_le (Nat.cast_nonneg U) (by positivity)
        _ = (N : ℝ) ^ (2 * θ₀) := by rw [← Real.rpow_add hNpos]; congr 1; ring
    have hQUU_ge : (N : ℝ) ^ (1 - 2 * θ₀) ≤ (Q : ℝ) / ((U * U : ℕ) : ℝ) := by
      rw [le_div_iff₀ (by positivity)]
      calc (N : ℝ) ^ (1 - 2 * θ₀) * ((U * U : ℕ) : ℝ)
          ≤ (N : ℝ) ^ (1 - 2 * θ₀) * (N : ℝ) ^ (2 * θ₀) := mul_le_mul_of_nonneg_left hUU_le (by positivity)
        _ = (N : ℝ) := by rw [← Real.rpow_add hNpos, sub_add_cancel, Real.rpow_one]
        _ ≤ (Q : ℝ) := by exact_mod_cast (by omega : N ≤ Q)
    have hpow_QUU : ((Q : ℝ) / ((U * U : ℕ) : ℝ)) ^ (-η₂ / 2) ≤ (N : ℝ) ^ (-(7 / 16 * η₂)) := by
      have hbase_pos : 0 < (N : ℝ) ^ (1 - 2 * θ₀) := by positivity
      have hneg : -η₂ / 2 = -(η₂ / 2) := by ring
      have h1 : ((Q : ℝ) / ((U * U : ℕ) : ℝ)) ^ (-η₂ / 2) ≤ ((N : ℝ) ^ (1 - 2 * θ₀)) ^ (-η₂ / 2) := by
        rw [hneg, Real.rpow_neg (by positivity), Real.rpow_neg (le_of_lt hbase_pos)]
        exact inv_anti₀ (Real.rpow_pos_of_pos hbase_pos (η₂ / 2))
          (Real.rpow_le_rpow (le_of_lt hbase_pos) hQUU_ge (by positivity))
      have h2 : ((N : ℝ) ^ (1 - 2 * θ₀)) ^ (-η₂ / 2) = (N : ℝ) ^ ((1 - 2 * θ₀) * (-η₂ / 2)) := by
        rw [← Real.rpow_mul hNnn]
      have h3 : (N : ℝ) ^ ((1 - 2 * θ₀) * (-η₂ / 2)) ≤ (N : ℝ) ^ (-(7 / 16 * η₂)) :=
        Real.rpow_le_rpow_of_exponent_le hNge1 (by nlinarith only [hθ₀_le16, hη₂_pos])
      linarith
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
        ((J + 1 : ℕ) : ℝ) * (N : ℝ) ^ (1 - 7 / 16 * η₂) := by
      have hQR_le : (Q : ℝ) ≤ 2 * (q : ℝ) * (N : ℝ) := by exact_mod_cast hQ_le
      have hB1_le : B₁ ≤ 20 * (q : ℝ) * (2 * (q : ℝ) + 4) * Real.sqrt C₂ *
          ((J + 1 : ℕ) : ℝ) * (N : ℝ) ^ (1 - 7 / 16 * η₂) := by
        dsimp only [B₁]
        have h1 : 10 * ((Nat.log 2 (Q + 1) + 2 : ℕ) : ℝ) * Real.sqrt C₂ * (Q : ℝ) *
              ((Q : ℝ) / ((U * U : ℕ) : ℝ)) ^ (-η₂ / 2) ≤
            10 * ((2 * (q : ℝ) + 4) * ((J + 1 : ℕ) : ℝ)) * Real.sqrt C₂ * (2 * (q : ℝ) * (N : ℝ)) *
              (N : ℝ) ^ (-(7 / 16 * η₂)) := by
          refine mul_le_mul ?_ hpow_QUU (Real.rpow_nonneg (by positivity) _) (by positivity)
          refine mul_le_mul ?_ hQR_le (Nat.cast_nonneg Q) (by positivity)
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlog2Q (by norm_num)) (Real.sqrt_nonneg _)
        have h2 : (N : ℝ) * (N : ℝ) ^ (-(7 / 16 * η₂)) = (N : ℝ) ^ (1 - 7 / 16 * η₂) := by
          conv_lhs => lhs; rw [← Real.rpow_one (N : ℝ)]
          rw [← Real.rpow_add hNpos, sub_eq_add_neg]
        calc _ ≤ _ := h1
          _ = 20 * (q : ℝ) * (2 * (q : ℝ) + 4) * Real.sqrt C₂ * ((J + 1 : ℕ) : ℝ) *
                ((N : ℝ) * (N : ℝ) ^ (-(7 / 16 * η₂))) := by ring
          _ = _ := by rw [h2]
      have h1_le : (1 : ℝ) ≤ 20 * (q : ℝ) * (2 * (q : ℝ) + 4) * 1 * ((J + 1 : ℕ) : ℝ) * (N : ℝ) ^ (1 - 7 / 16 * η₂) := by
        have hNpow : (1 : ℝ) ≤ (N : ℝ) ^ (1 - 7 / 16 * η₂) := Real.one_le_rpow hNge1 (by linarith)
        have hJ1 : (1 : ℝ) ≤ ((J + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ J + 1)
        have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (by omega : 1 ≤ q)
        have h2q : (1 : ℝ) ≤ 2 * (q : ℝ) + 4 := by linarith
        have ha : (1 : ℝ) ≤ 20 * (q : ℝ) * (2 * (q : ℝ) + 4) * 1 := by nlinarith
        have hb : (1 : ℝ) ≤ ((J + 1 : ℕ) : ℝ) * (N : ℝ) ^ (1 - 7 / 16 * η₂) := one_le_mul_of_one_le_of_one_le hJ1 hNpow
        calc (1 : ℝ) ≤ (20 * (q : ℝ) * (2 * (q : ℝ) + 4) * 1) * (((J + 1 : ℕ) : ℝ) * (N : ℝ) ^ (1 - 7 / 16 * η₂)) :=
              one_le_mul_of_one_le_of_one_le ha hb
          _ = _ := by ring
      have hB1_le' : B₁ ≤ 20 * (q : ℝ) * (2 * (q : ℝ) + 4) * (Real.sqrt C₂ + 1) *
          ((J + 1 : ℕ) : ℝ) * (N : ℝ) ^ (1 - 7 / 16 * η₂) := by
        have : 0 ≤ 20 * (q : ℝ) * (2 * (q : ℝ) + 4) * 1 * ((J + 1 : ℕ) : ℝ) * (N : ℝ) ^ (1 - 7 / 16 * η₂) := by positivity
        linarith
      have h1_le' : (1 : ℝ) ≤ 20 * (q : ℝ) * (2 * (q : ℝ) + 4) * (Real.sqrt C₂ + 1) *
          ((J + 1 : ℕ) : ℝ) * (N : ℝ) ^ (1 - 7 / 16 * η₂) := by
        have : 0 ≤ 20 * (q : ℝ) * (2 * (q : ℝ) + 4) * Real.sqrt C₂ * ((J + 1 : ℕ) : ℝ) * (N : ℝ) ^ (1 - 7 / 16 * η₂) := by positivity
        linarith
      linarith
    have hcomb : 3 * ((U * U : ℕ) : ℝ) * Real.log (N : ℝ) * (B₁ + 1) ≤
        A₁ * ((J + 1 : ℕ) : ℝ) ^ 2 * (N : ℝ) ^ (-(η₂ / 4)) * (N : ℝ) ^ (1 - σ) := by
      have h1 : 3 * ((U * U : ℕ) : ℝ) * Real.log (N : ℝ) * (B₁ + 1) ≤
          3 * (N : ℝ) ^ (2 * θ₀) * ((J + 1 : ℕ) : ℝ) *
            (40 * (q : ℝ) * (2 * (q : ℝ) + 4) * (Real.sqrt C₂ + 1) * ((J + 1 : ℕ) : ℝ) * (N : ℝ) ^ (1 - 7 / 16 * η₂)) :=
        mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hUU_le (by norm_num)) hlogN_le
          (Real.log_nonneg hNge1) (by positivity)) hB1_plus1 (by positivity) (by positivity)
      have h2 : (N : ℝ) ^ (2 * θ₀) * (N : ℝ) ^ (1 - 7 / 16 * η₂) ≤ (N : ℝ) ^ (-(η₂ / 4)) * (N : ℝ) ^ (1 - σ) := by
        rw [← Real.rpow_add hNpos, ← Real.rpow_add hNpos]
        exact Real.rpow_le_rpow_of_exponent_le hNge1 (by linarith [min_le_right (σ₂ / 4) (η₂ / 16)])
      calc _ ≤ 3 * (N : ℝ) ^ (2 * θ₀) * ((J + 1 : ℕ) : ℝ) *
            (40 * (q : ℝ) * (2 * (q : ℝ) + 4) * (Real.sqrt C₂ + 1) * ((J + 1 : ℕ) : ℝ) * (N : ℝ) ^ (1 - 7 / 16 * η₂)) := h1
        _ = (A₁ * ((J + 1 : ℕ) : ℝ) ^ 2) * ((N : ℝ) ^ (2 * θ₀) * (N : ℝ) ^ (1 - 7 / 16 * η₂)) := by
            dsimp only [A₁]; ring
        _ ≤ (A₁ * ((J + 1 : ℕ) : ℝ) ^ 2) * ((N : ℝ) ^ (-(η₂ / 4)) * (N : ℝ) ^ (1 - σ)) :=
            mul_le_mul_of_nonneg_left h2 (by dsimp only [A₁]; positivity)
        _ = _ := by ring
    have hpoly := hm₃ J (le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _)
      (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))))) hJ_ge_m0)
    have hneg := hN_rpow_neg (η₂ / 4) (by positivity)
    calc _ ≤ (A₁ * ((J + 1 : ℕ) : ℝ) ^ 2 * (N : ℝ) ^ (-(η₂ / 4))) * (N : ℝ) ^ (1 - σ) := hcomb
      _ ≤ (A₁ * ((J + 1 : ℕ) : ℝ) ^ 2 * (2 : ℝ) ^ (-(η₂ / 4) * (J : ℝ))) * (N : ℝ) ^ (1 - σ) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hneg (by dsimp only [A₁]; positivity)) (by positivity)
      _ ≤ (1 / 6) * (N : ℝ) ^ (1 - σ) := mul_le_mul_of_nonneg_right hpoly (by positivity)
  -- Bound Term 2 (Type II): normalize weights by log N and C_d * N^(σ₂/4)
  have hT2 :
      ‖∑ k ∈ Finset.Ioc U (N / U), (ArithmeticFunction.vonMangoldt k : ℂ) *
        ∑ l ∈ Finset.Ioc U (N / k),
          ((∑ d ∈ l.divisors.filter (· ≤ U), (ArithmeticFunction.moebius d : ℤ) : ℤ) : ℂ) * fDigit q α (k * l)‖ ≤
      (1 / 6) * (N : ℝ) ^ (1 - σ) := by
    have hlogN_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
    set A_max : ℝ := Real.log (N : ℝ)
    set B_max : ℝ := C_d * (N : ℝ) ^ (σ₂ / 4)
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
          have hl_rpow : (l : ℝ) ^ (σ₂ / 4) ≤ (N : ℝ) ^ (σ₂ / 4) :=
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
    have ht2 := htype2 a b ha hb N U U hN_ge_N2 hU_ge hU_ge hU1 hU1 hUUN
    have hpoly := hm₄ J (le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
      (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))))) hJ_ge_m0)
    have hneg := hN_rpow_neg (σ₂ / 2) (by positivity)
    calc A_max * B_max * ‖∑ k ∈ Finset.Ioc U (N / U), a k * ∑ l ∈ Finset.Ioc U (N / k), b l * fDigit q α (k * l)‖
        ≤ A_max * B_max * (N : ℝ) ^ (1 - σ₂) := mul_le_mul_of_nonneg_left ht2 (by positivity)
      _ = Real.log (N : ℝ) * C_d * ((N : ℝ) ^ (σ₂ / 4) * (N : ℝ) ^ (1 - σ₂)) := by dsimp only [A_max, B_max]; ring
      _ ≤ ((J + 1 : ℕ) : ℝ) * C_d * ((N : ℝ) ^ (-(σ₂ / 2)) * (N : ℝ) ^ (1 - σ)) := by
          refine mul_le_mul (mul_le_mul_of_nonneg_right hlogN_le (le_of_lt hCd_pos)) ?_ (by positivity) (by positivity)
          rw [← Real.rpow_add hNpos, ← Real.rpow_add hNpos]
          exact Real.rpow_le_rpow_of_exponent_le hNge1 (by linarith [min_le_left (σ₂ / 4) (η₂ / 16)])
      _ ≤ (4 * C_d * ((J + 1 : ℕ) : ℝ) ^ 1 * (2 : ℝ) ^ (-(σ₂ / 2) * (J : ℝ))) * (N : ℝ) ^ (1 - σ) := by
          have h1 : ((J + 1 : ℕ) : ℝ) * C_d * (N : ℝ) ^ (-(σ₂ / 2)) ≤
              4 * C_d * ((J + 1 : ℕ) : ℝ) ^ 1 * (2 : ℝ) ^ (-(σ₂ / 2) * (J : ℝ)) := by
            rw [pow_one]
            have h2 : ((J + 1 : ℕ) : ℝ) * C_d ≤ 4 * C_d * ((J + 1 : ℕ) : ℝ) := by
              nlinarith only [hCd_pos, show (0 : ℝ) ≤ ((J + 1 : ℕ) : ℝ) by positivity]
            exact mul_le_mul h2 hneg (by positivity) (by positivity)
          calc ((J + 1 : ℕ) : ℝ) * C_d * ((N : ℝ) ^ (-(σ₂ / 2)) * (N : ℝ) ^ (1 - σ))
              = (((J + 1 : ℕ) : ℝ) * C_d * (N : ℝ) ^ (-(σ₂ / 2))) * (N : ℝ) ^ (1 - σ) := by ring
            _ ≤ _ := mul_le_mul_of_nonneg_right h1 (by positivity)
      _ ≤ (1 / 6) * (N : ℝ) ^ (1 - σ) := mul_le_mul_of_nonneg_right hpoly (by positivity)
  have hpow_nn : 0 ≤ (N : ℝ) ^ (1 - σ) := by positivity
  linarith


-- Prime exponential sum o(x / log x) from von Mangoldt power saving via prime-power removal + Abel summation
theorem exp_sum_primes_o {q : ℕ} (hq : 2 ≤ q) (α : ℝ)
    (halpha : ∀ k : ℤ, ((q - 1 : ℕ) : ℝ) * α ≠ k)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ X₀ : ℝ, 4 ≤ X₀ ∧ ∀ x : ℝ, X₀ ≤ x →
      ‖∑ p ∈ (Finset.Icc 2 ⌊x⌋₊).filter Nat.Prime, fDigit q α p‖ ≤ ε * (x / Real.log x) := by
  rcases exp_sum_vonMangoldt_power_saving hq α halpha with ⟨σ, N₀, hσ_pos, hσ_le64, hLam⟩
  let S_L : ℕ → ℂ := fun M => ∑ n ∈ Finset.Icc 1 M, (ArithmeticFunction.vonMangoldt n : ℂ) * fDigit q α n
  let S_t : ℕ → ℂ := fun M => ∑ p ∈ (Finset.Icc 2 M).filter Nat.Prime, (Real.log (p : ℝ) : ℂ) * fDigit q α p
  -- Step 1: Prime-power difference ‖S_L M - S_t M‖ ≤ (√M + 1) * (log₂ M + 1) * log M
  have hpp_diff : ∀ M : ℕ, 2 ≤ M →
      ‖S_L M - S_t M‖ ≤ ((Nat.sqrt M + 1 : ℕ) : ℝ) * ((Nat.log 2 M + 1 : ℕ) : ℝ) * Real.log (M : ℝ) := by
    intro M hM
    have hdiff_eq : S_L M - S_t M =
        ∑ n ∈ (Finset.Icc 2 M).filter (fun n => IsPrimePow n ∧ ¬ n.Prime),
          (ArithmeticFunction.vonMangoldt n : ℂ) * fDigit q α n := by
      have hSL : S_L M = ∑ n ∈ Finset.Icc 2 M, (ArithmeticFunction.vonMangoldt n : ℂ) * fDigit q α n := by
        have hIcc : Finset.Icc 1 M = insert 1 (Finset.Icc 2 M) := by
          ext n; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        dsimp only [S_L]
        rw [hIcc, Finset.sum_insert (by simp : 1 ∉ Finset.Icc 2 M),
          ArithmeticFunction.vonMangoldt_apply_one, Complex.ofReal_zero, zero_mul, zero_add]
      have hSt : S_t M = ∑ n ∈ (Finset.Icc 2 M).filter Nat.Prime,
          (ArithmeticFunction.vonMangoldt n : ℂ) * fDigit q α n := by
        refine Finset.sum_congr rfl fun p hp => ?_
        rw [ArithmeticFunction.vonMangoldt_apply_prime (Finset.mem_filter.mp hp).2]
      rw [hSL, hSt]
      have hsp := (Finset.sum_filter_add_sum_filter_not (Finset.Icc 2 M) Nat.Prime
        (fun n => (ArithmeticFunction.vonMangoldt n : ℂ) * fDigit q α n)).symm
      rw [hsp, add_sub_cancel_left]
      rw [Finset.sum_filter, Finset.sum_filter]
      refine Finset.sum_congr rfl fun n _ => ?_
      by_cases hnp : n.Prime
      · simp [hnp]
      · by_cases hpp : IsPrimePow n
        · simp [hnp, hpp]
        · have hv0 : ArithmeticFunction.vonMangoldt n = 0 :=
            ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr hpp
          simp [hnp, hpp, hv0]
    rw [hdiff_eq]
    have hsub : (Finset.Icc 2 M).filter (fun n => IsPrimePow n ∧ ¬ n.Prime) ⊆
        (range (Nat.sqrt M + 1) ×ˢ range (Nat.log 2 M + 1)).image (fun pk => pk.1 ^ pk.2) := by
      intro n hn
      simp only [Finset.mem_filter, Finset.mem_Icc] at hn
      rcases hn.2.1 with ⟨p, k, hp, hk, hpk⟩
      have hp_nat : p.Prime := Nat.prime_iff.mpr hp
      have hk2 : 2 ≤ k := by
        by_contra hlt
        have hk1 : k = 1 := by omega
        subst hk1; rw [pow_one] at hpk; exact hn.2.2 (hpk ▸ hp_nat)
      have hp_le : p ≤ Nat.sqrt M := by
        rw [Nat.le_sqrt]
        have h1 : p * p = p ^ 2 := (sq p).symm
        have h2 : p ^ 2 ≤ p ^ k := Nat.pow_le_pow_right hp_nat.pos hk2
        omega
      have hk_le : k ≤ Nat.log 2 M := by
        have h1 : 2 ^ k ≤ p ^ k := Nat.pow_le_pow_left hp_nat.two_le k
        exact Nat.le_log_of_pow_le (by norm_num) (by omega)
      refine Finset.mem_image.mpr ⟨(p, k), Finset.mem_product.mpr
        ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (by omega)⟩, hpk⟩
    have hcard : ((Finset.Icc 2 M).filter (fun n => IsPrimePow n ∧ ¬ n.Prime)).card ≤
        (Nat.sqrt M + 1) * (Nat.log 2 M + 1) := by
      calc _ ≤ ((range (Nat.sqrt M + 1) ×ˢ range (Nat.log 2 M + 1)).image (fun pk => pk.1 ^ pk.2)).card :=
            Finset.card_le_card hsub
        _ ≤ (range (Nat.sqrt M + 1) ×ˢ range (Nat.log 2 M + 1)).card := Finset.card_image_le
        _ = (Nat.sqrt M + 1) * (Nat.log 2 M + 1) := by simp
    calc ‖∑ n ∈ (Finset.Icc 2 M).filter (fun n => IsPrimePow n ∧ ¬ n.Prime),
            (ArithmeticFunction.vonMangoldt n : ℂ) * fDigit q α n‖
        ≤ ∑ n ∈ (Finset.Icc 2 M).filter (fun n => IsPrimePow n ∧ ¬ n.Prime),
            ‖(ArithmeticFunction.vonMangoldt n : ℂ) * fDigit q α n‖ := norm_sum_le _ _
      _ ≤ ∑ _n ∈ (Finset.Icc 2 M).filter (fun n => IsPrimePow n ∧ ¬ n.Prime), Real.log (M : ℝ) := by
            refine Finset.sum_le_sum fun n hn => ?_
            simp only [Finset.mem_filter, Finset.mem_Icc] at hn
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
              abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg, norm_fDigit, mul_one]
            exact le_trans ArithmeticFunction.vonMangoldt_le_log
              (Real.log_le_log (by exact_mod_cast (by omega : 0 < n)) (by exact_mod_cast hn.1.2))
      _ = (((Finset.Icc 2 M).filter (fun n => IsPrimePow n ∧ ¬ n.Prime)).card : ℝ) * Real.log (M : ℝ) := by
            rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (((Nat.sqrt M + 1) * (Nat.log 2 M + 1) : ℕ) : ℝ) * Real.log (M : ℝ) :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ M)))
      _ = _ := by push_cast; ring
  -- Step 2: Uniform bound ‖S_t k‖ ≤ C_θ * k ^ (1 - σ / 2) for all k ≥ 2
  have h2ge2 : (2 : ℕ) ≤ 2 := le_rfl
  rcases exists_poly_mul_rpow_le h2ge2 (2 : ℝ) (1 / 4) (by norm_num) 2 with ⟨m_pp, hm_pp⟩
  set N_th : ℕ := max 4 (max N₀ (2 ^ m_pp))
  set C_θ : ℝ := (N_th : ℝ) * (Real.log (N_th : ℝ) + 1) + 2
  have hCθ_pos : 0 < C_θ := by
    have h1 : 0 ≤ Real.log (N_th : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N_th))
    dsimp only [C_θ]; positivity
  have hSt_bd : ∀ k : ℕ, 2 ≤ k → ‖S_t k‖ ≤ C_θ * (k : ℝ) ^ (1 - σ / 2) := by
    intro k hk
    have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
    have hkge1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 1 ≤ k)
    have hpow_ge1 : (1 : ℝ) ≤ (k : ℝ) ^ (1 - σ / 2) := Real.one_le_rpow hkge1 (by linarith)
    by_cases hk_lt : k < N_th
    · have htriv : ‖S_t k‖ ≤ (k : ℝ) * Real.log (k : ℝ) := by
        calc ‖S_t k‖ ≤ ∑ p ∈ (Finset.Icc 2 k).filter Nat.Prime,
                ‖(Real.log (p : ℝ) : ℂ) * fDigit q α p‖ := norm_sum_le _ _
          _ ≤ ∑ _p ∈ (Finset.Icc 2 k).filter Nat.Prime, Real.log (k : ℝ) := by
                refine Finset.sum_le_sum fun p hp => ?_
                simp only [Finset.mem_filter, Finset.mem_Icc] at hp
                rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
                  abs_of_nonneg (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ p))),
                  norm_fDigit, mul_one]
                exact Real.log_le_log (by exact_mod_cast (by omega : 0 < p)) (by exact_mod_cast hp.1.2)
          _ = (((Finset.Icc 2 k).filter Nat.Prime).card : ℝ) * Real.log (k : ℝ) := by
                rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (k : ℝ) * Real.log (k : ℝ) := by
                refine mul_le_mul_of_nonneg_right ?_ (Real.log_nonneg hkge1)
                have hcard : ((Finset.Icc 2 k).filter Nat.Prime).card ≤ k := by
                  have h1 := Finset.card_filter_le (Finset.Icc 2 k) Nat.Prime
                  rw [Nat.card_Icc] at h1; omega
                exact_mod_cast hcard
      have hk_le : (k : ℝ) ≤ (N_th : ℝ) := by exact_mod_cast le_of_lt hk_lt
      have hlog_le : Real.log (k : ℝ) ≤ Real.log (N_th : ℝ) := Real.log_le_log hkpos hk_le
      have hC_ge : (k : ℝ) * Real.log (k : ℝ) ≤ C_θ := by
        have h1 : (k : ℝ) * Real.log (k : ℝ) ≤ (N_th : ℝ) * Real.log (N_th : ℝ) :=
          mul_le_mul hk_le hlog_le (Real.log_nonneg hkge1) (Nat.cast_nonneg N_th)
        dsimp only [C_θ]; nlinarith only [h1, show (0 : ℝ) ≤ (N_th : ℝ) by positivity]
      calc ‖S_t k‖ ≤ C_θ := le_trans htriv hC_ge
        _ = C_θ * 1 := (mul_one C_θ).symm
        _ ≤ C_θ * (k : ℝ) ^ (1 - σ / 2) := mul_le_mul_of_nonneg_left hpow_ge1 (le_of_lt hCθ_pos)
    · push Not at hk_lt
      have hk_N0 : N₀ ≤ k := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hk_lt
      have hk_mpp : 2 ^ m_pp ≤ k := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hk_lt
      have h1 : ‖S_L k‖ ≤ (k : ℝ) ^ (1 - σ / 2) :=
        le_trans (hLam k hk_N0) (Real.rpow_le_rpow_of_exponent_le hkge1 (by linarith))
      have h2 : ‖S_L k - S_t k‖ ≤ (k : ℝ) ^ (1 - σ / 2) := by
        set Jk := Nat.log 2 k
        have hJk_ge : m_pp ≤ Jk := by
          have := Nat.log_mono_right (b := 2) hk_mpp; rwa [Nat.log_pow (by norm_num) m_pp] at this
        have h2Jk : (2 : ℝ) ^ (Jk : ℝ) ≤ (k : ℝ) := by
          rw [Real.rpow_natCast]; exact_mod_cast Nat.pow_log_le_self 2 (by omega)
        have hsq_le : ((Nat.sqrt k + 1 : ℕ) : ℝ) ≤ 2 * (k : ℝ) ^ ((1 : ℝ) / 2) := by
          have h1' : (Nat.sqrt k : ℝ) ≤ Real.sqrt (k : ℝ) :=
            Real.le_sqrt_of_sq_le (by rw [sq]; exact_mod_cast Nat.sqrt_le k)
          rw [Real.sqrt_eq_rpow] at h1'
          have hge1 : (1 : ℝ) ≤ (k : ℝ) ^ ((1 : ℝ) / 2) := Real.one_le_rpow hkge1 (by norm_num)
          rw [Nat.cast_add, Nat.cast_one]; linarith
        have hlogk_le : Real.log (k : ℝ) ≤ ((Jk + 1 : ℕ) : ℝ) := by
          have hlt : (k : ℝ) < (2 : ℝ) ^ (Jk + 1) := by exact_mod_cast Nat.lt_pow_succ_log_self (by norm_num) k
          have h1' := Real.log_le_log hkpos (le_of_lt hlt)
          rw [Real.log_pow] at h1'
          have hlog2 : Real.log (2 : ℝ) ≤ 1 := le_trans (Real.log_le_sub_one_of_pos (by norm_num)) (by norm_num)
          nlinarith only [h1', hlog2, show (0 : ℝ) ≤ ((Jk + 1 : ℕ) : ℝ) by positivity]
        have hpoly := hm_pp Jk hJk_ge
        have hk_neg : (k : ℝ) ^ (-(1 / 4 : ℝ)) ≤ (2 : ℝ) ^ (-(1 / 4 : ℝ) * (Jk : ℝ)) := by
          rw [Real.rpow_neg (Nat.cast_nonneg k), neg_mul, Real.rpow_neg (by norm_num)]
          refine inv_anti₀ (by positivity) ?_
          calc (2 : ℝ) ^ ((1 / 4 : ℝ) * (Jk : ℝ)) = ((2 : ℝ) ^ (Jk : ℝ)) ^ ((1 / 4 : ℝ)) := by
                rw [← Real.rpow_mul (by norm_num)]; congr 1; ring
            _ ≤ (k : ℝ) ^ ((1 / 4 : ℝ)) := Real.rpow_le_rpow (by positivity) h2Jk (by norm_num)
        have hkp : (k : ℝ) ^ ((1 : ℝ) / 2) ≤ (k : ℝ) ^ (-(1 / 4 : ℝ)) * (k : ℝ) ^ (1 - σ / 2) := by
          rw [← Real.rpow_add hkpos]
          exact Real.rpow_le_rpow_of_exponent_le hkge1 (by linarith)
        calc ‖S_L k - S_t k‖
            ≤ ((Nat.sqrt k + 1 : ℕ) : ℝ) * ((Jk + 1 : ℕ) : ℝ) * Real.log (k : ℝ) := hpp_diff k hk
          _ ≤ (2 * (k : ℝ) ^ ((1 : ℝ) / 2)) * ((Jk + 1 : ℕ) : ℝ) * ((Jk + 1 : ℕ) : ℝ) :=
              mul_le_mul (mul_le_mul_of_nonneg_right hsq_le (by positivity)) hlogk_le
                (Real.log_nonneg hkge1) (by positivity)
          _ = 2 * ((Jk + 1 : ℕ) : ℝ) ^ 2 * (k : ℝ) ^ ((1 : ℝ) / 2) := by ring
          _ ≤ 2 * ((Jk + 1 : ℕ) : ℝ) ^ 2 * ((k : ℝ) ^ (-(1 / 4 : ℝ)) * (k : ℝ) ^ (1 - σ / 2)) :=
              mul_le_mul_of_nonneg_left hkp (by positivity)
          _ = (2 * ((Jk + 1 : ℕ) : ℝ) ^ 2 * (k : ℝ) ^ (-(1 / 4 : ℝ))) * (k : ℝ) ^ (1 - σ / 2) := by ring
          _ ≤ (2 * ((Jk + 1 : ℕ) : ℝ) ^ 2 * (2 : ℝ) ^ (-(1 / 4 : ℝ) * (Jk : ℝ))) * (k : ℝ) ^ (1 - σ / 2) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hk_neg (by positivity)) (by positivity)
          _ ≤ (1 / 6) * (k : ℝ) ^ (1 - σ / 2) := mul_le_mul_of_nonneg_right hpoly (by positivity)
          _ ≤ (k : ℝ) ^ (1 - σ / 2) := by linarith
      have htri : ‖S_t k‖ ≤ ‖S_L k‖ + ‖S_L k - S_t k‖ := by
        simpa only [sub_sub_cancel] using norm_sub_le (S_L k) (S_L k - S_t k)
      have h2leC : (2 : ℝ) ≤ C_θ := by
        have h1' : 0 ≤ Real.log (N_th : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N_th))
        dsimp only [C_θ]; nlinarith [show (0 : ℝ) ≤ (N_th : ℝ) by positivity]
      calc ‖S_t k‖ ≤ 2 * (k : ℝ) ^ (1 - σ / 2) := by linarith
        _ ≤ C_θ * (k : ℝ) ^ (1 - σ / 2) := mul_le_mul_of_nonneg_right h2leC (by positivity)
  -- Step 3: Elementary Abel summation for ∑_{p ≤ M} fDigit q α p
  have habel_p : ∀ M : ℕ, 2 ≤ M →
      ‖∑ p ∈ (Finset.Icc 2 M).filter Nat.Prime, fDigit q α p‖ ≤
        (C_θ / Real.log 2) * (M : ℝ) ^ (1 - σ / 2) := by
    intro M hM
    have hid : ∀ n : ℕ, 2 ≤ n →
        ∑ p ∈ (Finset.Icc 2 n).filter Nat.Prime, fDigit q α p =
        S_t n / (Real.log (n : ℝ) : ℂ) +
        ∑ k ∈ Finset.Ico 2 n, S_t k * ((1 / Real.log (k : ℝ) - 1 / Real.log ((k + 1 : ℕ) : ℝ) : ℝ) : ℂ) := by
      intro n hn
      induction n with
      | zero => omega
      | succ n ih =>
        by_cases hn1 : n = 1
        · subst hn1
          have hIcc : (Finset.Icc 2 2).filter Nat.Prime = {2} := by
            ext p; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_singleton]
            constructor
            · rintro ⟨⟨h1, h2⟩, _⟩; omega
            · rintro rfl; exact ⟨⟨le_rfl, le_rfl⟩, Nat.prime_two⟩
          simp only [S_t, hIcc, Finset.sum_singleton, Finset.Ico_self, Finset.sum_empty, add_zero]
          have hlog2_ne : (Real.log (2 : ℝ) : ℂ) ≠ 0 :=
            Complex.ofReal_ne_zero.mpr (ne_of_gt (Real.log_pos (by norm_num)))
          push_cast; field_simp [hlog2_ne]
        · have hn2 : 2 ≤ n := by omega
          have hIcc : Finset.Icc 2 (n + 1) = insert (n + 1) (Finset.Icc 2 n) := by
            ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          have hIco : Finset.Ico 2 (n + 1) = insert n (Finset.Ico 2 n) := by
            ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
          have hnotIcc : n + 1 ∉ Finset.Icc 2 n := by simp
          have hnotIco : n ∉ Finset.Ico 2 n := by simp
          have hlogn1_ne : (Real.log ((n + 1 : ℕ) : ℝ) : ℂ) ≠ 0 :=
            Complex.ofReal_ne_zero.mpr (ne_of_gt (Real.log_pos (by exact_mod_cast (by omega : 1 < n + 1))))
          have hlogn_ne : (Real.log (n : ℝ) : ℂ) ≠ 0 :=
            Complex.ofReal_ne_zero.mpr (ne_of_gt (Real.log_pos (by exact_mod_cast (by omega : 1 < n))))
          have hSt_succ : S_t (n + 1) = S_t n +
              (if (n + 1).Prime then (Real.log ((n + 1 : ℕ) : ℝ) : ℂ) * fDigit q α (n + 1) else 0) := by
            dsimp only [S_t]
            rw [Finset.sum_filter, Finset.sum_filter, hIcc, Finset.sum_insert hnotIcc]; ring
          have hL_succ : ∑ p ∈ (Finset.Icc 2 (n + 1)).filter Nat.Prime, fDigit q α p =
              (∑ p ∈ (Finset.Icc 2 n).filter Nat.Prime, fDigit q α p) +
              (if (n + 1).Prime then fDigit q α (n + 1) else 0) := by
            rw [Finset.sum_filter, Finset.sum_filter, hIcc, Finset.sum_insert hnotIcc]; ring
          rw [hL_succ, ih hn2, hIco, Finset.sum_insert hnotIco, hSt_succ]
          split_ifs
          · simp only [Complex.ofReal_sub, Complex.ofReal_div, Complex.ofReal_one]
            field_simp [hlogn1_ne, hlogn_ne]; ring
          · simp only [Complex.ofReal_sub, Complex.ofReal_div, Complex.ofReal_one]
            field_simp [hlogn1_ne, hlogn_ne]; ring
    rw [hid M hM]
    have hlogM_pos : 0 < Real.log (M : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < M))
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have htele : ∀ n : ℕ, 2 ≤ n →
        ∑ k ∈ Finset.Ico 2 n, (1 / Real.log (k : ℝ) - 1 / Real.log ((k + 1 : ℕ) : ℝ)) =
        1 / Real.log 2 - 1 / Real.log (n : ℝ) := by
      intro n hn
      induction n with
      | zero => omega
      | succ n ih =>
        by_cases hn1 : n = 1
        · subst hn1; simp
        · have hn2 : 2 ≤ n := by omega
          have hIco : Finset.Ico 2 (n + 1) = insert n (Finset.Ico 2 n) := by
            ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
          rw [hIco, Finset.sum_insert (by simp : n ∉ Finset.Ico 2 n), ih hn2]; ring
    have hsum_bd :
        ‖∑ k ∈ Finset.Ico 2 M, S_t k * ((1 / Real.log (k : ℝ) - 1 / Real.log ((k + 1 : ℕ) : ℝ) : ℝ) : ℂ)‖ ≤
        (C_θ * (M : ℝ) ^ (1 - σ / 2)) * (1 / Real.log 2 - 1 / Real.log (M : ℝ)) := by
      calc _ ≤ ∑ k ∈ Finset.Ico 2 M,
              ‖S_t k * ((1 / Real.log (k : ℝ) - 1 / Real.log ((k + 1 : ℕ) : ℝ) : ℝ) : ℂ)‖ := norm_sum_le _ _
        _ ≤ ∑ k ∈ Finset.Ico 2 M,
              (C_θ * (M : ℝ) ^ (1 - σ / 2)) * (1 / Real.log (k : ℝ) - 1 / Real.log ((k + 1 : ℕ) : ℝ)) := by
              refine Finset.sum_le_sum fun k hk => ?_
              simp only [Finset.mem_Ico] at hk
              have hlk_pos : 0 < Real.log (k : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < k))
              have hdiff_nn : 0 ≤ 1 / Real.log (k : ℝ) - 1 / Real.log ((k + 1 : ℕ) : ℝ) := by
                have hle : Real.log (k : ℝ) ≤ Real.log ((k + 1 : ℕ) : ℝ) :=
                  Real.log_le_log (by exact_mod_cast (by omega : 0 < k)) (by exact_mod_cast Nat.le_succ k)
                linarith [one_div_le_one_div_of_le hlk_pos hle]
              rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hdiff_nn]
              refine mul_le_mul_of_nonneg_right ?_ hdiff_nn
              have hkM : (k : ℝ) ^ (1 - σ / 2) ≤ (M : ℝ) ^ (1 - σ / 2) :=
                Real.rpow_le_rpow (Nat.cast_nonneg k) (by exact_mod_cast le_of_lt hk.2) (by linarith)
              exact le_trans (hSt_bd k hk.1) (mul_le_mul_of_nonneg_left hkM (le_of_lt hCθ_pos))
        _ = (C_θ * (M : ℝ) ^ (1 - σ / 2)) *
              ∑ k ∈ Finset.Ico 2 M, (1 / Real.log (k : ℝ) - 1 / Real.log ((k + 1 : ℕ) : ℝ)) :=
              (Finset.mul_sum _ _ _).symm
        _ = _ := by rw [htele M hM]
    have hfirst_bd : ‖S_t M / (Real.log (M : ℝ) : ℂ)‖ ≤ (C_θ * (M : ℝ) ^ (1 - σ / 2)) / Real.log (M : ℝ) := by
      rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hlogM_pos]
      exact div_le_div_of_nonneg_right (hSt_bd M hM) (le_of_lt hlogM_pos)
    calc ‖S_t M / (Real.log (M : ℝ) : ℂ) +
            ∑ k ∈ Finset.Ico 2 M, S_t k * ((1 / Real.log (k : ℝ) - 1 / Real.log ((k + 1 : ℕ) : ℝ) : ℝ) : ℂ)‖
        ≤ ‖S_t M / (Real.log (M : ℝ) : ℂ)‖ +
            ‖∑ k ∈ Finset.Ico 2 M, S_t k * ((1 / Real.log (k : ℝ) - 1 / Real.log ((k + 1 : ℕ) : ℝ) : ℝ) : ℂ)‖ :=
          norm_add_le _ _
      _ ≤ (C_θ * (M : ℝ) ^ (1 - σ / 2)) / Real.log (M : ℝ) +
            (C_θ * (M : ℝ) ^ (1 - σ / 2)) * (1 / Real.log 2 - 1 / Real.log (M : ℝ)) :=
          by exact add_le_add hfirst_bd hsum_bd
      _ = (C_θ / Real.log 2) * (M : ℝ) ^ (1 - σ / 2) := by ring
  -- Step 4: Choose X₀ so (C_θ / log 2) * log x * x^(-σ/2) ≤ ε
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rcases exists_poly_mul_rpow_le h2ge2 (2 * (C_θ / Real.log 2) / ε) (σ / 2) (by positivity) 1 with ⟨m_fin, hm_fin⟩
  set X₀ : ℝ := max 4 ((2 : ℝ) ^ m_fin)
  refine ⟨X₀, le_max_left _ _, ?_⟩
  intro x hx
  have hx4 : 4 ≤ x := le_trans (le_max_left _ _) hx
  have hx2m : (2 : ℝ) ^ m_fin ≤ x := le_trans (le_max_right _ _) hx
  have hfl_ge2 : 2 ≤ ⌊x⌋₊ := Nat.le_floor (by norm_num; linarith)
  have hfl_le_x : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le (by linarith)
  have hfl_ge_2m : 2 ^ m_fin ≤ ⌊x⌋₊ := Nat.le_floor (by exact_mod_cast hx2m)
  set Jx := Nat.log 2 ⌊x⌋₊
  have hJx_ge : m_fin ≤ Jx := by
    have := Nat.log_mono_right (b := 2) hfl_ge_2m; rwa [Nat.log_pow (by norm_num) m_fin] at this
  have h2Jx_le_x : (2 : ℝ) ^ (Jx : ℝ) ≤ x := by
    have h1 : (2 : ℝ) ^ (Jx : ℝ) ≤ (⌊x⌋₊ : ℝ) := by
      rw [Real.rpow_natCast]; exact_mod_cast Nat.pow_log_le_self 2 (by omega)
    linarith
  have hlogx_le : Real.log x ≤ 2 * ((Jx + 1 : ℕ) : ℝ) := by
    have hx_lt : x < (2 : ℝ) ^ (Jx + 2) := by
      have h1 : (⌊x⌋₊ : ℝ) < (2 : ℝ) ^ (Jx + 1) := by
        exact_mod_cast Nat.lt_pow_succ_log_self (by norm_num) ⌊x⌋₊
      have h2 : x < (⌊x⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one x
      have h3 : (1 : ℝ) ≤ (2 : ℝ) ^ (Jx + 1) := one_le_pow₀ (by norm_num)
      rw [pow_succ]; linarith
    have h1 := Real.log_le_log (by linarith) (le_of_lt hx_lt)
    rw [Real.log_pow] at h1
    have hlog2 : Real.log (2 : ℝ) ≤ 1 := le_trans (Real.log_le_sub_one_of_pos (by norm_num)) (by norm_num)
    have h2 : ((Jx + 2 : ℕ) : ℝ) ≤ 2 * ((Jx + 1 : ℕ) : ℝ) := by push_cast; linarith [show (0 : ℝ) ≤ (Jx : ℝ) by positivity]
    nlinarith only [h1, hlog2, h2, show (0 : ℝ) ≤ ((Jx + 2 : ℕ) : ℝ) by positivity]
  have hx_neg : x ^ (-(σ / 2)) ≤ (2 : ℝ) ^ (-(σ / 2) * (Jx : ℝ)) := by
    rw [Real.rpow_neg (by linarith), neg_mul, Real.rpow_neg (by norm_num)]
    refine inv_anti₀ (by positivity) ?_
    calc (2 : ℝ) ^ ((σ / 2) * (Jx : ℝ)) = ((2 : ℝ) ^ (Jx : ℝ)) ^ (σ / 2) := by
          rw [← Real.rpow_mul (by norm_num)]; congr 1; ring
      _ ≤ x ^ (σ / 2) := Real.rpow_le_rpow (by positivity) h2Jx_le_x (by positivity)
  have hpoly := hm_fin Jx hJx_ge
  have hlogx_pos : 0 < Real.log x := Real.log_pos (by linarith)
  have hratio : (C_θ / Real.log 2) * Real.log x * x ^ (-(σ / 2)) ≤ ε := by
    have h1 : (C_θ / Real.log 2) * Real.log x * x ^ (-(σ / 2)) ≤
        (C_θ / Real.log 2) * (2 * ((Jx + 1 : ℕ) : ℝ)) * (2 : ℝ) ^ (-(σ / 2) * (Jx : ℝ)) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hlogx_le (by positivity)) hx_neg (by positivity) (by positivity)
    have h2 := mul_le_mul_of_nonneg_left hpoly (le_of_lt hε)
    rw [Nat.cast_ofNat] at h2
    have heq : ε * (2 * (C_θ / Real.log 2) / ε * ((Jx + 1 : ℕ) : ℝ) ^ 1 * (2 : ℝ) ^ (-(σ / 2) * (Jx : ℝ))) =
        (C_θ / Real.log 2) * (2 * ((Jx + 1 : ℕ) : ℝ)) * (2 : ℝ) ^ (-(σ / 2) * (Jx : ℝ)) := by
      rw [pow_one]; field_simp [ne_of_gt hε]
    rw [heq] at h2
    linarith
  have hfl_pow : (⌊x⌋₊ : ℝ) ^ (1 - σ / 2) ≤ x ^ (1 - σ / 2) :=
    Real.rpow_le_rpow (Nat.cast_nonneg _) hfl_le_x (by linarith)
  have hx_split : x ^ (1 - σ / 2) = x * x ^ (-(σ / 2)) := by
    rw [sub_eq_add_neg, Real.rpow_add (by linarith), Real.rpow_one]
  calc ‖∑ p ∈ (Finset.Icc 2 ⌊x⌋₊).filter Nat.Prime, fDigit q α p‖
      ≤ (C_θ / Real.log 2) * (⌊x⌋₊ : ℝ) ^ (1 - σ / 2) := habel_p ⌊x⌋₊ hfl_ge2
    _ ≤ (C_θ / Real.log 2) * x ^ (1 - σ / 2) := mul_le_mul_of_nonneg_left hfl_pow (by positivity)
    _ = ((C_θ / Real.log 2) * Real.log x * x ^ (-(σ / 2))) * (x / Real.log x) := by
        rw [hx_split]; field_simp [ne_of_gt hlogx_pos]
    _ ≤ ε * (x / Real.log x) := mul_le_mul_of_nonneg_right hratio (div_nonneg (by linarith) (le_of_lt hlogx_pos))

-- Main theorem body without letI := Classical.propDecidable
private lemma mauduit_rivat_primes_main (q m a : ℕ)
    (hq : 2 ≤ q) (hm : 1 ≤ m) (hcop : Nat.Coprime m (q - 1))
    (ε : ℝ) (hε : 0 < ε) :
    ∃ X₀ : ℝ, 4 ≤ X₀ ∧
      ∀ x : ℝ, X₀ ≤ x →
        |((((Finset.Icc 2 ⌊x⌋₊).filter
              (fun p : ℕ =>
                p.Prime ∧ (Nat.digits q p).sum % m = a % m)).card : ℝ)) -
         (x / ((m : ℝ) * Real.log x))| ≤
          ε * (x / Real.log x) := by
  have hmpos : 0 < m := by omega
  have hmRpos : (0 : ℝ) < (m : ℝ) := by positivity
  -- Non-degeneracy: for 1 ≤ r < m, (q - 1) * (r / m) ∉ ℤ
  have hnondeg : ∀ r ∈ Finset.Ico 1 m, ∀ k : ℤ, ((q - 1 : ℕ) : ℝ) * ((r : ℝ) / (m : ℝ)) ≠ (k : ℝ) := by
    intro r hr k heq
    simp only [Finset.mem_Ico] at hr
    have hmul : ((q - 1 : ℕ) : ℝ) * (r : ℝ) = (k : ℝ) * (m : ℝ) := by
      have h1 := congrArg (· * (m : ℝ)) heq
      rwa [mul_assoc, div_mul_cancel₀ _ (ne_of_gt hmRpos)] at h1
    have hZ : (((q - 1) * r : ℕ) : ℤ) = k * (m : ℤ) := by
      have hR : ((((q - 1) * r : ℕ) : ℤ) : ℝ) = ((k * (m : ℤ) : ℤ) : ℝ) := by
        push_cast; exact hmul
      exact Int.cast_injective hR
    have hdvdZ : (m : ℤ) ∣ (((q - 1) * r : ℕ) : ℤ) := ⟨k, by linarith⟩
    have hdvdN : m ∣ (q - 1) * r := Int.natCast_dvd_natCast.mp hdvdZ
    have hmr : m ∣ r := hcop.dvd_of_dvd_mul_left hdvdN
    have hle : m ≤ r := Nat.le_of_dvd (by omega) hmr
    omega
  -- Common threshold X₁ for all nontrivial harmonics r ∈ Ico 1 m
  have hex_harm : ∃ X₁ : ℝ, 4 ≤ X₁ ∧ ∀ r ∈ Finset.Ico 1 m, ∀ x : ℝ, X₁ ≤ x →
      ‖∑ p ∈ (Finset.Icc 2 ⌊x⌋₊).filter Nat.Prime, fDigit q ((r : ℝ) / (m : ℝ)) p‖ ≤
        (ε / 2) * (x / Real.log x) := by
    have hgen : ∀ s : Finset ℕ, s ⊆ Finset.Ico 1 m →
        ∃ X₁ : ℝ, 4 ≤ X₁ ∧ ∀ r ∈ s, ∀ x : ℝ, X₁ ≤ x →
          ‖∑ p ∈ (Finset.Icc 2 ⌊x⌋₊).filter Nat.Prime, fDigit q ((r : ℝ) / (m : ℝ)) p‖ ≤
            (ε / 2) * (x / Real.log x) := by
      intro s
      induction s using Finset.cons_induction with
      | empty => intro _; exact ⟨4, le_rfl, fun r hr => by simp at hr⟩
      | cons r₀ s hr₀ ih =>
        intro hsub
        have hr₀_mem : r₀ ∈ Finset.Ico 1 m := hsub (Finset.mem_cons_self r₀ s)
        have hs_sub : s ⊆ Finset.Ico 1 m := fun r hr => hsub (Finset.mem_cons_of_mem hr)
        rcases exp_sum_primes_o hq ((r₀ : ℝ) / (m : ℝ)) (hnondeg r₀ hr₀_mem) (by linarith : 0 < ε / 2) with ⟨Xa, hXa4, hXa⟩
        rcases ih hs_sub with ⟨Xb, hXb4, hXb⟩
        refine ⟨max Xa Xb, le_trans hXa4 (le_max_left _ _), fun r hr x hx => ?_⟩
        rcases Finset.mem_cons.mp hr with rfl | hrs
        · exact hXa x (le_trans (le_max_left _ _) hx)
        · exact hXb r hrs x (le_trans (le_max_right _ _) hx)
    exact hgen (Finset.Ico 1 m) Subset.rfl
  rcases pnt_asymp (by linarith : 0 < ε / 2) with ⟨X_pnt, hXpnt4, hXpnt⟩
  rcases hex_harm with ⟨X₁, hX₁4, hX₁⟩
  refine ⟨max X_pnt X₁, le_trans hXpnt4 (le_max_left _ _), ?_⟩
  intro x hx
  have hx_pnt : X_pnt ≤ x := le_trans (le_max_left _ _) hx
  have hx_1 : X₁ ≤ x := le_trans (le_max_right _ _) hx
  have hx4 : 4 ≤ x := le_trans hXpnt4 hx_pnt
  have hxlog_nn : 0 ≤ x / Real.log x := div_nonneg (by linarith) (le_of_lt (Real.log_pos (by linarith)))
  -- Character orthogonality mod m
  set P := (Finset.Icc 2 ⌊x⌋₊).filter Nat.Prime
  have hcard_C :
      ((((Finset.Icc 2 ⌊x⌋₊).filter (fun p : ℕ => p.Prime ∧ (Nat.digits q p).sum % m = a % m)).card : ℝ) : ℂ) =
      (1 / (m : ℂ)) * (P.card : ℂ) +
      (1 / (m : ℂ)) * ∑ r ∈ Finset.Ico 1 m,
        eAdd (-((r : ℝ) * (a : ℝ) / (m : ℝ))) * ∑ p ∈ P, fDigit q ((r : ℝ) / (m : ℝ)) p := by
    have hfilt : (Finset.Icc 2 ⌊x⌋₊).filter (fun p : ℕ => p.Prime ∧ (Nat.digits q p).sum % m = a % m) =
        P.filter (fun p => (Nat.digits q p).sum % m = a % m) := by
      ext p; simp only [P, Finset.mem_filter]; tauto
    rw [hfilt, Finset.card_filter, Nat.cast_sum, Complex.ofReal_sum]
    simp only [Complex.ofReal_natCast]
    have hpt : ∀ p ∈ P,
        ((if (Nat.digits q p).sum % m = a % m then 1 else 0 : ℕ) : ℂ) =
        (1 / (m : ℂ)) * ∑ r ∈ range m,
          eAdd (-((r : ℝ) * (a : ℝ) / (m : ℝ))) * fDigit q ((r : ℝ) / (m : ℝ)) p := by
      intro p _
      set s := (Nat.digits q p).sum
      have horth := sum_eAdd_div_eq_ite m hmpos ((s : ℤ) - (a : ℤ))
      have hdiv_iff : (m : ℤ) ∣ ((s : ℤ) - (a : ℤ)) ↔ s % m = a % m := by
        rw [← Int.modEq_iff_dvd]
        have : ((a : ℤ) % (m : ℤ) = (s : ℤ) % (m : ℤ)) ↔ s % m = a % m := by
          rw [← Int.natCast_emod, ← Int.natCast_emod, Nat.cast_inj, eq_comm]
        exact this
      have hsum_eq : ∑ r ∈ range m, eAdd ((((s : ℤ) - (a : ℤ) : ℤ) : ℝ) * (r : ℝ) / (m : ℝ)) =
          ∑ r ∈ range m, eAdd (-((r : ℝ) * (a : ℝ) / (m : ℝ))) * fDigit q ((r : ℝ) / (m : ℝ)) p := by
        refine Finset.sum_congr rfl fun r _ => ?_
        unfold fDigit sumDigits
        change eAdd ((((s : ℤ) - (a : ℤ) : ℤ) : ℝ) * (r : ℝ) / (m : ℝ)) =
          eAdd (-((r : ℝ) * (a : ℝ) / (m : ℝ))) * eAdd (((r : ℝ) / (m : ℝ)) * (s : ℝ))
        rw [← eAdd_add]; refine congrArg eAdd ?_; push_cast; ring
      rw [hsum_eq] at horth
      have hmC_ne : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have h1 : (1 / (m : ℂ)) * ∑ r ∈ range m,
            eAdd (-((r : ℝ) * (a : ℝ) / (m : ℝ))) * fDigit q ((r : ℝ) / (m : ℝ)) p =
          if (m : ℤ) ∣ ((s : ℤ) - (a : ℤ)) then 1 else 0 := by
        rw [horth]
        split_ifs
        · exact one_div_mul_cancel hmC_ne
        · simp
      rw [h1]
      by_cases ha : s % m = a % m
      · simp [ha, hdiv_iff.mpr ha]
      · simp [ha, mt hdiv_iff.mp ha]
    rw [Finset.sum_congr rfl hpt, ← Finset.mul_sum, Finset.sum_comm]
    have hrange : range m = insert 0 (Finset.Ico 1 m) := by
      ext r; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
    rw [hrange, Finset.sum_insert (by simp : 0 ∉ Finset.Ico 1 m), mul_add]
    congr 1
    · congr 1
      simp only [Nat.cast_zero, zero_mul, neg_zero, zero_div, eAdd_zero, fDigit,
        Finset.sum_const, nsmul_eq_mul, mul_one]
    · congr 1
      exact Finset.sum_congr rfl fun r _ => (Finset.mul_sum _ _ _).symm
  -- Subtract main term x / (m * log x) and take norms
  have hsubC :
      (((((Finset.Icc 2 ⌊x⌋₊).filter (fun p : ℕ => p.Prime ∧ (Nat.digits q p).sum % m = a % m)).card : ℝ) -
        x / ((m : ℝ) * Real.log x) : ℝ) : ℂ) =
      (1 / (m : ℂ)) * (((P.card : ℝ) - x / Real.log x : ℝ) : ℂ) +
      (1 / (m : ℂ)) * ∑ r ∈ Finset.Ico 1 m,
        eAdd (-((r : ℝ) * (a : ℝ) / (m : ℝ))) * ∑ p ∈ P, fDigit q ((r : ℝ) / (m : ℝ)) p := by
    rw [Complex.ofReal_sub, hcard_C]
    simp only [Complex.ofReal_sub, Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_natCast]
    ring
  have habs_eq : |((((Finset.Icc 2 ⌊x⌋₊).filter
        (fun p : ℕ => p.Prime ∧ (Nat.digits q p).sum % m = a % m)).card : ℝ)) -
      (x / ((m : ℝ) * Real.log x))| =
      ‖(((((Finset.Icc 2 ⌊x⌋₊).filter (fun p : ℕ => p.Prime ∧ (Nat.digits q p).sum % m = a % m)).card : ℝ) -
        x / ((m : ℝ) * Real.log x) : ℝ) : ℂ)‖ := by
    rw [Complex.norm_real, Real.norm_eq_abs]
  rw [habs_eq, hsubC]
  have hnorm_m : ‖(1 : ℂ) / (m : ℂ)‖ = 1 / (m : ℝ) := by
    rw [norm_div, norm_one, Complex.norm_natCast]
  have hmain_bd : ‖(1 / (m : ℂ)) * (((P.card : ℝ) - x / Real.log x : ℝ) : ℂ)‖ ≤
      (1 / (m : ℝ)) * ((ε / 2) * (x / Real.log x)) := by
    rw [norm_mul, hnorm_m, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (hXpnt x hx_pnt) (by positivity)
  have hharm_bd :
      ‖(1 / (m : ℂ)) * ∑ r ∈ Finset.Ico 1 m,
        eAdd (-((r : ℝ) * (a : ℝ) / (m : ℝ))) * ∑ p ∈ P, fDigit q ((r : ℝ) / (m : ℝ)) p‖ ≤
      (((m - 1 : ℕ) : ℝ) / (m : ℝ)) * ((ε / 2) * (x / Real.log x)) := by
    rw [norm_mul, hnorm_m]
    have hsum : ‖∑ r ∈ Finset.Ico 1 m,
          eAdd (-((r : ℝ) * (a : ℝ) / (m : ℝ))) * ∑ p ∈ P, fDigit q ((r : ℝ) / (m : ℝ)) p‖ ≤
        ((m - 1 : ℕ) : ℝ) * ((ε / 2) * (x / Real.log x)) := by
      calc _ ≤ ∑ r ∈ Finset.Ico 1 m,
              ‖eAdd (-((r : ℝ) * (a : ℝ) / (m : ℝ))) * ∑ p ∈ P, fDigit q ((r : ℝ) / (m : ℝ)) p‖ := norm_sum_le _ _
        _ ≤ ∑ _r ∈ Finset.Ico 1 m, ((ε / 2) * (x / Real.log x)) := by
              refine Finset.sum_le_sum fun r hr => ?_
              rw [norm_mul, norm_eAdd, one_mul]
              exact hX₁ r hr x hx_1
        _ = ((m - 1 : ℕ) : ℝ) * ((ε / 2) * (x / Real.log x)) := by
              rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
    calc (1 / (m : ℝ)) * ‖∑ r ∈ Finset.Ico 1 m, _‖
        ≤ (1 / (m : ℝ)) * (((m - 1 : ℕ) : ℝ) * ((ε / 2) * (x / Real.log x))) :=
          mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = _ := by ring
  have hfrac : (1 / (m : ℝ)) + ((m - 1 : ℕ) : ℝ) / (m : ℝ) = 1 := by
    rw [Nat.cast_sub hm, Nat.cast_one]
    field_simp [ne_of_gt hmRpos]; ring
  calc ‖(1 / (m : ℂ)) * (((P.card : ℝ) - x / Real.log x : ℝ) : ℂ) +
          (1 / (m : ℂ)) * ∑ r ∈ Finset.Ico 1 m,
            eAdd (-((r : ℝ) * (a : ℝ) / (m : ℝ))) * ∑ p ∈ P, fDigit q ((r : ℝ) / (m : ℝ)) p‖
      ≤ ‖(1 / (m : ℂ)) * (((P.card : ℝ) - x / Real.log x : ℝ) : ℂ)‖ +
          ‖(1 / (m : ℂ)) * ∑ r ∈ Finset.Ico 1 m,
            eAdd (-((r : ℝ) * (a : ℝ) / (m : ℝ))) * ∑ p ∈ P, fDigit q ((r : ℝ) / (m : ℝ)) p‖ :=
        norm_add_le _ _
    _ ≤ (1 / (m : ℝ)) * ((ε / 2) * (x / Real.log x)) +
          (((m - 1 : ℕ) : ℝ) / (m : ℝ)) * ((ε / 2) * (x / Real.log x)) :=
        by exact add_le_add hmain_bd hharm_bd
    _ = ((1 / (m : ℝ)) + ((m - 1 : ℕ) : ℝ) / (m : ℝ)) * ((ε / 2) * (x / Real.log x)) := by ring
    _ = (ε / 2) * (x / Real.log x) := by rw [hfrac, one_mul]
    _ ≤ ε * (x / Real.log x) := by nlinarith only [hε, hxlog_nn]

private lemma mauduit_rivat_primes_any_dec (q m a : ℕ)
    (hq : 2 ≤ q) (hm : 1 ≤ m) (hcop : Nat.Coprime m (q - 1))
    (ε : ℝ) (hε : 0 < ε) :
    ∃ X₀ : ℝ, 4 ≤ X₀ ∧
      ∀ x : ℝ, X₀ ≤ x →
        ∀ (inst : DecidablePred (fun p : ℕ => p.Prime ∧ (Nat.digits q p).sum % m = a % m)),
          |((((@Finset.filter ℕ _ inst (Finset.Icc 2 ⌊x⌋₊)).card : ℝ)) -
           (x / ((m : ℝ) * Real.log x)))| ≤
            ε * (x / Real.log x) := by
  rcases mauduit_rivat_primes_main q m a hq hm hcop ε hε with ⟨X₀, hX₀, hmain⟩
  refine ⟨X₀, hX₀, fun x hx => ?_⟩
  have h := hmain x hx
  set S := (Finset.Icc 2 ⌊x⌋₊).filter (fun p : ℕ => p.Prime ∧ (Nat.digits q p).sum % m = a % m)
  intro inst
  have hfeq : @Finset.filter ℕ _ inst (Finset.Icc 2 ⌊x⌋₊) = S := by
    ext p; simp only [S, Finset.mem_filter]
  rw [hfeq]
  exact h

end

end MauduitRivat2010

theorem Conjectures.Goldbach.MauduitRivat2010SumOfDigitsPrimesGelfond : (letI := Classical.propDecidable;
∀ (q m a : ℕ),
  2 ≤ q → 1 ≤ m → Nat.Coprime m (q - 1) →
  ∀ ε : ℝ, 0 < ε →
    ∃ X₀ : ℝ, 4 ≤ X₀ ∧
      ∀ x : ℝ, X₀ ≤ x →
        |((((Finset.Icc 2 ⌊x⌋₊).filter
              (fun p : ℕ =>
                p.Prime ∧ (Nat.digits q p).sum % m = a % m)).card : ℝ)) -
         (x / ((m : ℝ) * Real.log x))| ≤
          ε * (x / Real.log x)) := by
  intro q m a hq hm hcop ε hε
  rcases MauduitRivat2010.mauduit_rivat_primes_any_dec q m a hq hm hcop ε hε with ⟨X₀, hX₀, hmain⟩
  exact ⟨X₀, hX₀, fun x hx => hmain x hx _⟩
