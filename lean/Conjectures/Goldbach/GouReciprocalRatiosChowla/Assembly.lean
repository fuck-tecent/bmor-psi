import Mathlib
import Conjectures.Goldbach.GouReciprocalRatiosChowla.SpectralTotal

open Complex Real Set Filter Topology MeasureTheory
open scoped BigOperators Classical

namespace GouChowla

noncomputable section

/-! ### Part 1: Dyadic summation from `(⌊Y⌋, ⌊2Y⌋]` to `[1, ⌊X⌋]` -/

lemma dyadic_sum_bound {f : ℕ → ℝ} {κ C_dyad : ℝ}
    (hκ0 : 0 < κ) (hκ1 : κ < 1) (hC_pos : 0 < C_dyad)
    (hf1 : |f 1| ≤ 1)
    (hdyad : ∀ Y : ℝ, 1 ≤ Y → |∑ n ∈ Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊, f n| ≤ C_dyad * Y ^ (1 - κ)) :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℝ, 2 ≤ X →
      |∑ n ∈ Finset.Icc 1 ⌊X⌋₊, f n| ≤ C * X ^ (1 - κ) := by
  let q : ℝ := (2 : ℝ) ^ (-(1 - κ))
  have h1mκ : 0 < 1 - κ := by linarith
  have h2pow : 1 < (2 : ℝ) ^ (1 - κ) := Real.one_lt_rpow (by norm_num) h1mκ
  have hq_pos : 0 < q := by dsimp [q]; positivity
  have hq_lt1 : q < 1 := by
    dsimp [q]
    rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
    exact inv_lt_one_of_one_lt₀ h2pow
  let C : ℝ := (C_dyad + 1) / (1 - q)
  have hC : 0 < C := by dsimp [C]; exact div_pos (by linarith) (by linarith)
  have hC1 : 1 ≤ C := by
    dsimp [C]
    rw [one_le_div (by linarith)]
    linarith
  have hCstep : (C + C_dyad) * q ≤ C := by
    have hCq : C * (1 - q) = C_dyad + 1 := by
      dsimp [C]; exact div_mul_cancel₀ _ (by linarith)
    nlinarith
  have hind : ∀ N : ℕ, ∀ X : ℝ, 1 ≤ X → ⌊X⌋₊ = N →
      |∑ n ∈ Finset.Icc 1 N, f n| ≤ C * X ^ (1 - κ) := by
    intro N
    induction N using Nat.strong_induction_on with
    | ind N ih =>
      intro X hX1 hfl
      by_cases hX2 : X < 2
      · have hN1 : N = 1 := by
          rw [← hfl]
          exact (Nat.floor_eq_iff (by linarith)).mpr ⟨by norm_num; linarith, by norm_num; linarith⟩
        rw [hN1]
        have hIcc1 : Finset.Icc 1 1 = {1} := by decide
        rw [hIcc1, Finset.sum_singleton]
        have hXpow : 1 ≤ X ^ (1 - κ) := Real.one_le_rpow hX1 h1mκ.le
        nlinarith
      · have hXge2 : 2 ≤ X := le_of_not_gt hX2
        let Y : ℝ := X / 2
        have hY1 : 1 ≤ Y := by dsimp [Y]; linarith
        have h2Y : 2 * Y = X := by dsimp [Y]; ring
        have hflY_ge1 : 1 ≤ ⌊Y⌋₊ := (Nat.le_floor_iff (by linarith)).mpr (by norm_num; linarith)
        have hflY_lt : ⌊Y⌋₊ < N := by
          rw [← hfl]
          have h1 : ((⌊Y⌋₊ + 1 : ℕ) : ℝ) ≤ X := by
            push_cast
            have hle := Nat.floor_le (by linarith : 0 ≤ Y)
            dsimp [Y] at hle ⊢
            linarith
          have h2 : ⌊Y⌋₊ + 1 ≤ ⌊X⌋₊ := Nat.le_floor h1
          omega
        have hsplit : Finset.Icc 1 N = Finset.Icc 1 ⌊Y⌋₊ ∪ Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊ := by
          ext n
          simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ioc, h2Y, hfl]
          omega
        have hdisj : Disjoint (Finset.Icc 1 ⌊Y⌋₊) (Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊) := by
          rw [Finset.disjoint_left]
          intro n h1 h2
          simp only [Finset.mem_Icc, Finset.mem_Ioc] at h1 h2
          omega
        rw [hsplit, Finset.sum_union hdisj]
        have htri := abs_add_le (∑ n ∈ Finset.Icc 1 ⌊Y⌋₊, f n) (∑ n ∈ Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊, f n)
        have hIH := ih ⌊Y⌋₊ hflY_lt Y hY1 rfl
        have hD := hdyad Y hY1
        have hYpow : Y ^ (1 - κ) = q * X ^ (1 - κ) := by
          dsimp [Y, q]
          rw [Real.div_rpow (by linarith) (by norm_num),
            Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), div_eq_mul_inv, mul_comm]
        calc
          |(∑ n ∈ Finset.Icc 1 ⌊Y⌋₊, f n) + (∑ n ∈ Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊, f n)|
            ≤ C * Y ^ (1 - κ) + C_dyad * Y ^ (1 - κ) := by linarith
          _ = (C + C_dyad) * Y ^ (1 - κ) := by ring
          _ = ((C + C_dyad) * q) * X ^ (1 - κ) := by rw [hYpow]; ring
          _ ≤ C * X ^ (1 - κ) := mul_le_mul_of_nonneg_right hCstep (by positivity)
  refine ⟨C, hC, fun X hX => hind ⌊X⌋₊ X (by linarith) rfl⟩

/-! ### Part 2: Large-`X` dyadic bound for truncated Liouville correlations -/

/-- For `a ≥ 1`, `a / 2 ≤ ⌊a⌋₊`. -/
lemma half_le_nat_floor {a : ℝ} (ha : 1 ≤ a) : a / 2 ≤ (⌊a⌋₊ : ℝ) := by
  by_cases ha2 : a < 2
  · have h1 : 1 ≤ ⌊a⌋₊ := (Nat.le_floor_iff (by linarith)).mpr (by norm_num; linarith)
    have h1r : (1 : ℝ) ≤ (⌊a⌋₊ : ℝ) := by exact_mod_cast h1
    linarith
  · have hlt := Nat.lt_floor_add_one a
    linarith

lemma rpow_le_of_exp_le {X a b : ℝ} (hX : 1 ≤ X) (hab : a ≤ b) :
    X ^ a ≤ X ^ b :=
  Real.rpow_le_rpow_of_exponent_le hX hab

private lemma abs_le_tri_div {S SW I c X E1 E2 : ℝ}
    (hX : 0 < X) (hc : X ≤ c)
    (h1 : |S - SW| ≤ E1) (h2 : |SW - I / c| ≤ E2) :
    |S| ≤ E1 + E2 + |I| / X := by
  have ha := abs_sub_le S SW 0
  have hb := abs_sub_le SW (I / c) 0
  simp only [sub_zero] at ha hb
  have hdiv : |I / c| ≤ |I| / X := by
    rw [abs_div, abs_of_pos (lt_of_lt_of_le hX hc)]
    exact div_le_div_of_nonneg_left (abs_nonneg I) hX hc
  linarith only [ha, hb, h1, h2, hdiv]

private lemma spectral_power_assembly
    {η ω A B Δ β γ ε_R κ C_R C₁ C_r X U₀ U T₁ M ρ : ℝ}
    {h K m r : ℕ}
    (hη : 0 < η) (hηu : η ≤ 1 / 16) (hω : 0 < ω) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hΔ_eq : Δ = ω - 2 * η) (hΔ : 0 < Δ)
    (hβ_pos : 0 < β) (hβ_32 : β ≤ 1 / 32) (hβB_mul : β * (B + 2) ≤ Δ / 64)
    (hγ_pos : 0 < γ) (hγ_16 : γ ≤ 1 / 16) (hγA_mul : γ * (A + 2) ≤ Δ / 32)
    (hεR_eq : ε_R = Δ / 8)
    (hκ_Δ : κ ≤ Δ / 2) (hκ_16 : κ ≤ 1 / 16)
    (hmβ : 4 ≤ (m : ℝ) * β) (hrβ : 4 ≤ (r : ℝ) * β)
    (hCR : 0 < C_R) (hC₁ : 0 < C₁) (hCr : 0 < C_r)
    (hX16 : 16 ≤ X) (hKX : (K : ℝ) ≤ X ^ γ)
    (hU₀ : U₀ = X ^ (1 / 4 : ℝ)) (hU : U = X ^ (1 + β)) (hT₁ : T₁ = X ^ (2 * β))
    (hM : M = (((r + 1 : ℕ) : ℝ) + 6 * (h : ℝ)) * X ^ β) (hρ : ρ = 1 / (24 * X * (m : ℝ)))
    (hU₀_ge2 : 2 ≤ U₀) (hT₁_ge1 : 1 ≤ T₁) (hU_ge1 : 1 ≤ U) :
    (K : ℝ) ^ 2 / X * (
      4 * T₁ * C_R * ((K : ℝ) * (K : ℝ)) ^ A * (1 + T₁) ^ B *
        (640 * U ^ (1 - ω + ε_R) * X ^ (1 + 2 * η) + 800 * (1 + (h : ℝ)) * U ^ (2 - ω + ε_R) * X ^ (2 * η)) +
      4 * T₁ * (1 + 1 / (2 * η)) *
        (640 * U₀ * X ^ (1 + 2 * η) + 320 * X ^ (1 + 2 * η) * (2 / ρ) ^ m * U ^ (1 - (m : ℝ))) +
      5120 * C₁ ^ 2 * (1 + U₀ + T₁) * (1 + U₀) * X ^ (1 + 2 * η) +
      128 * C_r * C₁ ^ 2 * (1 + U) ^ 2 * X ^ (1 + 2 * η) * (M / T₁) ^ r +
      160 * X ^ (1 + 2 * η) * ((16 + 8 * (2 : ℝ) ^ m) * C₁ * (1 / ρ)) *
        (8 * C₁ * (2 / ρ) ^ m * U ^ (1 - (m : ℝ)))) ≤
    (4 * C_R * (2 : ℝ) ^ B * (640 + 800 * (1 + (h : ℝ))) +
     4 * (1 + 1 / (2 * η)) * (640 + 320 * (48 * (m : ℝ)) ^ m) +
     5120 * C₁ ^ 2 * 6 +
     512 * C_r * C₁ ^ 2 * (((r + 1 : ℕ) : ℝ) + 6 * (h : ℝ)) ^ r +
     160 * ((16 + 8 * (2 : ℝ) ^ m) * C₁ * (24 * (m : ℝ))) *
       (8 * C₁ * (48 * (m : ℝ)) ^ m)) * X ^ (1 - κ) := by
  have hX1 : 1 ≤ X := by linarith only [hX16]
  have hXpos : 0 < X := by linarith only [hX16]
  have hU₀_pos : 0 < U₀ := by linarith only [hU₀_ge2]
  have hT₁_pos : 0 < T₁ := by linarith only [hT₁_ge1]
  have hU_pos : 0 < U := by linarith only [hU_ge1]
  have hK2 : (K : ℝ) ^ 2 ≤ X ^ (2 * γ) := by
    calc
      (K : ℝ) ^ 2 ≤ (X ^ γ) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hKX 2
      _ = X ^ (2 * γ) := by rw [← Real.rpow_natCast (X ^ γ) 2, ← Real.rpow_mul hXpos.le]; congr 1; ring
  have hK2A : ((K : ℝ) * (K : ℝ)) ^ A ≤ X ^ (2 * γ * A) := by
    have h1 : (K : ℝ) * (K : ℝ) ≤ X ^ (2 * γ) := by rw [← sq]; exact hK2
    calc
      ((K : ℝ) * (K : ℝ)) ^ A ≤ (X ^ (2 * γ)) ^ A := Real.rpow_le_rpow (by positivity) h1 hA
      _ = X ^ (2 * γ * A) := by rw [← Real.rpow_mul hXpos.le]
  have h1T1B : (1 + T₁) ^ B ≤ (2 : ℝ) ^ B * X ^ (2 * β * B) := by
    have h1 : 1 + T₁ ≤ 2 * T₁ := by linarith only [hT₁_ge1]
    calc
      (1 + T₁) ^ B ≤ (2 * T₁) ^ B := Real.rpow_le_rpow (by positivity) h1 hB
      _ = (2 : ℝ) ^ B * T₁ ^ B := Real.mul_rpow (by norm_num) hT₁_pos.le
      _ = (2 : ℝ) ^ B * X ^ (2 * β * B) := by rw [hT₁, ← Real.rpow_mul hXpos.le]
  have hrho_pow : (2 / ρ) ^ m * U ^ (1 - (m : ℝ)) = (48 * (m : ℝ)) ^ m * X ^ (1 + β - (m : ℝ) * β) := by
    have h1 : 2 / ρ = (48 * (m : ℝ)) * X := by rw [hρ, div_eq_mul_inv, one_div, inv_inv]; ring
    rw [h1, mul_pow, ← Real.rpow_natCast X m, hU, ← Real.rpow_mul hXpos.le, mul_assoc, ← Real.rpow_add hXpos]
    congr 2; ring
  have hXdiv : X ^ (1 + 2 * η) / X = X ^ (2 * η) := by
    rw [Real.rpow_add hXpos, Real.rpow_one, mul_div_cancel_left₀ _ hXpos.ne']
  -- Piece 1: Ratios IBP terms
  have hp2 : (K : ℝ) ^ 2 / X * (4 * T₁ * C_R * ((K : ℝ) * (K : ℝ)) ^ A * (1 + T₁) ^ B *
      (640 * U ^ (1 - ω + ε_R) * X ^ (1 + 2 * η) + 800 * (1 + (h : ℝ)) * U ^ (2 - ω + ε_R) * X ^ (2 * η))) ≤
      (4 * C_R * (2 : ℝ) ^ B * (640 + 800 * (1 + (h : ℝ)))) * X ^ (1 - κ) := by
    have hU1 : U ^ (1 - ω + ε_R) * (X ^ (1 + 2 * η) / X) ≤ X ^ (1 - ω + ε_R + β * (2 - ω + ε_R) + 2 * η) := by
      rw [hU, hXdiv, ← Real.rpow_mul hXpos.le, ← Real.rpow_add hXpos]
      have hdiff : (1 + β) * (1 - ω + ε_R) + 2 * η + β = 1 - ω + ε_R + β * (2 - ω + ε_R) + 2 * η := by ring
      exact rpow_le_of_exp_le hX1 (by linarith only [hdiff, hβ_pos])
    have hU2 : U ^ (2 - ω + ε_R) * (X ^ (2 * η) / X) = X ^ (1 - ω + ε_R + β * (2 - ω + ε_R) + 2 * η) := by
      rw [hU, ← Real.rpow_mul hXpos.le, show X ^ (2 * η) / X = X ^ (2 * η - 1) by
        rw [Real.rpow_sub hXpos, Real.rpow_one], ← Real.rpow_add hXpos]
      congr 1; ring
    have hsumU : (640 * U ^ (1 - ω + ε_R) * X ^ (1 + 2 * η) +
          800 * (1 + (h : ℝ)) * U ^ (2 - ω + ε_R) * X ^ (2 * η)) / X ≤
        (640 + 800 * (1 + (h : ℝ))) * X ^ (1 - ω + ε_R + β * (2 - ω + ε_R) + 2 * η) := by
      rw [add_div, mul_div_assoc, mul_div_assoc, mul_assoc (640 : ℝ), mul_assoc (800 * (1 + (h : ℝ))), hU2]
      have h2 := mul_le_mul_of_nonneg_left hU1 (by norm_num : (0 : ℝ) ≤ 640)
      linarith only [h2]
    have hpref : (K : ℝ) ^ 2 * (4 * T₁ * C_R * ((K : ℝ) * (K : ℝ)) ^ A * (1 + T₁) ^ B) ≤
        (4 * C_R * (2 : ℝ) ^ B) * X ^ (2 * γ + 2 * β + 2 * γ * A + 2 * β * B) := by
      have hprod_X : (K : ℝ) ^ 2 * T₁ * ((K : ℝ) * (K : ℝ)) ^ A * (1 + T₁) ^ B ≤
          (2 : ℝ) ^ B * X ^ (2 * γ + 2 * β + 2 * γ * A + 2 * β * B) := by
        calc
          (K : ℝ) ^ 2 * T₁ * ((K : ℝ) * (K : ℝ)) ^ A * (1 + T₁) ^ B
            ≤ X ^ (2 * γ) * X ^ (2 * β) * X ^ (2 * γ * A) * ((2 : ℝ) ^ B * X ^ (2 * β * B)) := by
              rw [hT₁]
              exact mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_right hK2 (by positivity)) hK2A (by positivity) (by positivity))
                (by rw [← hT₁]; exact h1T1B) (by positivity) (by positivity)
          _ = (2 : ℝ) ^ B * (X ^ (2 * γ) * X ^ (2 * β) * X ^ (2 * γ * A) * X ^ (2 * β * B)) := by ring
          _ = (2 : ℝ) ^ B * X ^ (2 * γ + 2 * β + 2 * γ * A + 2 * β * B) := by
              rw [← Real.rpow_add hXpos, ← Real.rpow_add hXpos, ← Real.rpow_add hXpos]
      calc
        (K : ℝ) ^ 2 * (4 * T₁ * C_R * ((K : ℝ) * (K : ℝ)) ^ A * (1 + T₁) ^ B)
          = (4 * C_R) * ((K : ℝ) ^ 2 * T₁ * ((K : ℝ) * (K : ℝ)) ^ A * (1 + T₁) ^ B) := by ring
        _ ≤ (4 * C_R) * ((2 : ℝ) ^ B * X ^ (2 * γ + 2 * β + 2 * γ * A + 2 * β * B)) :=
            mul_le_mul_of_nonneg_left hprod_X (by positivity)
        _ = (4 * C_R * (2 : ℝ) ^ B) * X ^ (2 * γ + 2 * β + 2 * γ * A + 2 * β * B) := by ring
    have hexp_le : (2 * γ + 2 * β + 2 * γ * A + 2 * β * B) +
        (1 - ω + ε_R + β * (2 - ω + ε_R) + 2 * η) ≤ 1 - κ := by
      have h2m : 2 - ω + ε_R ≤ 2 := by linarith only [hεR_eq, hΔ_eq, hω, hη]
      have hβ2m : β * (2 - ω + ε_R) ≤ 2 * β :=
        (mul_le_mul_of_nonneg_left h2m hβ_pos.le).trans_eq (mul_comm _ _)
      have hγ_alg : 2 * γ + 2 * γ * A + 2 * γ = 2 * (γ * (A + 2)) := by ring
      have hγ_sum : 2 * γ + 2 * γ * A ≤ Δ / 16 := by linarith only [hγ_alg, hγ_pos, hγA_mul]
      have hβ_alg : 2 * β + 2 * β * B + 2 * β = 2 * (β * (B + 2)) := by ring
      have hβ_sum : 2 * β + 2 * β * B + 2 * β ≤ Δ / 16 := by linarith only [hβ_alg, hβB_mul, hΔ]
      linarith only [hβ2m, hγ_sum, hβ_sum, hεR_eq, hΔ_eq, hκ_Δ, hΔ]
    calc
      (K : ℝ) ^ 2 / X * (4 * T₁ * C_R * ((K : ℝ) * (K : ℝ)) ^ A * (1 + T₁) ^ B *
          (640 * U ^ (1 - ω + ε_R) * X ^ (1 + 2 * η) + 800 * (1 + (h : ℝ)) * U ^ (2 - ω + ε_R) * X ^ (2 * η)))
        = ((K : ℝ) ^ 2 * (4 * T₁ * C_R * ((K : ℝ) * (K : ℝ)) ^ A * (1 + T₁) ^ B)) *
            ((640 * U ^ (1 - ω + ε_R) * X ^ (1 + 2 * η) +
              800 * (1 + (h : ℝ)) * U ^ (2 - ω + ε_R) * X ^ (2 * η)) / X) := by ring
      _ ≤ ((4 * C_R * (2 : ℝ) ^ B) * X ^ (2 * γ + 2 * β + 2 * γ * A + 2 * β * B)) *
            ((640 + 800 * (1 + (h : ℝ))) * X ^ (1 - ω + ε_R + β * (2 - ω + ε_R) + 2 * η)) :=
          mul_le_mul hpref hsumU (by positivity) (by positivity)
      _ = (4 * C_R * (2 : ℝ) ^ B * (640 + 800 * (1 + (h : ℝ)))) *
            X ^ ((2 * γ + 2 * β + 2 * γ * A + 2 * β * B) +
              (1 - ω + ε_R + β * (2 - ω + ε_R) + 2 * η)) := by
          conv_rhs => rw [Real.rpow_add hXpos]
          ring
      _ ≤ (4 * C_R * (2 : ℝ) ^ B * (640 + 800 * (1 + (h : ℝ)))) * X ^ (1 - κ) :=
          mul_le_mul_of_nonneg_left (rpow_le_of_exp_le hX1 hexp_le) (by positivity)
  -- Piece 2: `Dval` small-`U₀` and large-`U` tail terms
  have hp3 : (K : ℝ) ^ 2 / X * (4 * T₁ * (1 + 1 / (2 * η)) *
      (640 * U₀ * X ^ (1 + 2 * η) + 320 * X ^ (1 + 2 * η) * (2 / ρ) ^ m * U ^ (1 - (m : ℝ)))) ≤
      (4 * (1 + 1 / (2 * η)) * (640 + 320 * (48 * (m : ℝ)) ^ m)) * X ^ (1 - κ) := by
    have hterm_a : (K : ℝ) ^ 2 * T₁ * U₀ * (X ^ (1 + 2 * η) / X) ≤ X ^ (1 - κ) := by
      rw [hXdiv, hT₁, hU₀]
      calc
        (K : ℝ) ^ 2 * X ^ (2 * β) * X ^ (1 / 4 : ℝ) * X ^ (2 * η)
          ≤ X ^ (2 * γ) * X ^ (2 * β) * X ^ (1 / 4 : ℝ) * X ^ (2 * η) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right hK2 (by positivity)) (by positivity)) (by positivity)
        _ = X ^ (2 * γ + 2 * β + 1 / 4 + 2 * η) := by
            rw [← Real.rpow_add hXpos, ← Real.rpow_add hXpos, ← Real.rpow_add hXpos]
        _ ≤ X ^ (1 - κ) := rpow_le_of_exp_le hX1 (by linarith only [hγ_16, hβ_32, hηu, hκ_16])
    have hterm_b : (K : ℝ) ^ 2 * T₁ * (X ^ (1 + 2 * η) / X) * ((2 / ρ) ^ m * U ^ (1 - (m : ℝ))) ≤
        (48 * (m : ℝ)) ^ m * X ^ (1 - κ) := by
      rw [hXdiv, hrho_pow, hT₁]
      calc
        (K : ℝ) ^ 2 * X ^ (2 * β) * X ^ (2 * η) * ((48 * (m : ℝ)) ^ m * X ^ (1 + β - (m : ℝ) * β))
          = (48 * (m : ℝ)) ^ m * ((K : ℝ) ^ 2 * X ^ (2 * β) * X ^ (2 * η) * X ^ (1 + β - (m : ℝ) * β)) := by ring
        _ ≤ (48 * (m : ℝ)) ^ m * (X ^ (2 * γ) * X ^ (2 * β) * X ^ (2 * η) * X ^ (1 + β - (m : ℝ) * β)) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right hK2 (by positivity)) (by positivity)) (by positivity)
        _ = (48 * (m : ℝ)) ^ m * X ^ (2 * γ + 2 * β + 2 * η + (1 + β - (m : ℝ) * β)) := by
            rw [← Real.rpow_add hXpos, ← Real.rpow_add hXpos, ← Real.rpow_add hXpos]
        _ ≤ (48 * (m : ℝ)) ^ m * X ^ (1 - κ) :=
            mul_le_mul_of_nonneg_left (rpow_le_of_exp_le hX1 (by linarith only [hγ_16, hβ_32, hηu, hκ_16, hmβ])) (by positivity)
    have hrew : (K : ℝ) ^ 2 / X * (4 * T₁ * (1 + 1 / (2 * η)) *
          (640 * U₀ * X ^ (1 + 2 * η) + 320 * X ^ (1 + 2 * η) * (2 / ρ) ^ m * U ^ (1 - (m : ℝ)))) =
        4 * (1 + 1 / (2 * η)) *
          (640 * ((K : ℝ) ^ 2 * T₁ * U₀ * (X ^ (1 + 2 * η) / X)) +
           320 * ((K : ℝ) ^ 2 * T₁ * (X ^ (1 + 2 * η) / X) * ((2 / ρ) ^ m * U ^ (1 - (m : ℝ))))) := by ring
    rw [hrew]
    have hcomb : 640 * ((K : ℝ) ^ 2 * T₁ * U₀ * (X ^ (1 + 2 * η) / X)) +
          320 * ((K : ℝ) ^ 2 * T₁ * (X ^ (1 + 2 * η) / X) * ((2 / ρ) ^ m * U ^ (1 - (m : ℝ)))) ≤
        (640 + 320 * (48 * (m : ℝ)) ^ m) * X ^ (1 - κ) := by
      have ha := mul_le_mul_of_nonneg_left hterm_a (by norm_num : (0 : ℝ) ≤ 640)
      have hb := mul_le_mul_of_nonneg_left hterm_b (by norm_num : (0 : ℝ) ≤ 320)
      linarith only [ha, hb]
    calc
      4 * (1 + 1 / (2 * η)) * _
        ≤ 4 * (1 + 1 / (2 * η)) * ((640 + 320 * (48 * (m : ℝ)) ^ m) * X ^ (1 - κ)) :=
          mul_le_mul_of_nonneg_left hcomb (by positivity)
      _ = (4 * (1 + 1 / (2 * η)) * (640 + 320 * (48 * (m : ℝ)) ^ m)) * X ^ (1 - κ) := by ring
  -- Piece 3: Small `|x| ≤ U₀`
  have hp4 : (K : ℝ) ^ 2 / X * (5120 * C₁ ^ 2 * (1 + U₀ + T₁) * (1 + U₀) * X ^ (1 + 2 * η)) ≤
      (5120 * C₁ ^ 2 * 6) * X ^ (1 - κ) := by
    have hT1_U0 : T₁ ≤ U₀ := by rw [hT₁, hU₀]; exact rpow_le_of_exp_le hX1 (by linarith only [hβ_32])
    have h1 : 1 + U₀ + T₁ ≤ 3 * U₀ := by linarith only [hU₀_ge2, hT1_U0]
    have h2 : 1 + U₀ ≤ 2 * U₀ := by linarith only [hU₀_ge2]
    have hprod_U : (1 + U₀ + T₁) * (1 + U₀) ≤ 6 * (U₀ * U₀) := by
      have hmul := mul_le_mul h1 h2 (by positivity) (by positivity)
      linarith only [hmul]
    have hK_U : (K : ℝ) ^ 2 * (U₀ * U₀) * (X ^ (1 + 2 * η) / X) ≤ X ^ (1 - κ) := by
      rw [hXdiv, hU₀]
      calc
        (K : ℝ) ^ 2 * (X ^ (1 / 4 : ℝ) * X ^ (1 / 4 : ℝ)) * X ^ (2 * η)
          ≤ X ^ (2 * γ) * (X ^ (1 / 4 : ℝ) * X ^ (1 / 4 : ℝ)) * X ^ (2 * η) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hK2 (by positivity)) (by positivity)
        _ = X ^ (2 * γ + 1 / 4 + 1 / 4 + 2 * η) := by
            rw [← Real.rpow_add hXpos, ← Real.rpow_add hXpos, ← Real.rpow_add hXpos]; congr 1; ring
        _ ≤ X ^ (1 - κ) := rpow_le_of_exp_le hX1 (by linarith only [hγ_16, hηu, hκ_16])
    calc
      (K : ℝ) ^ 2 / X * (5120 * C₁ ^ 2 * (1 + U₀ + T₁) * (1 + U₀) * X ^ (1 + 2 * η))
        = (5120 * C₁ ^ 2) * ((1 + U₀ + T₁) * (1 + U₀)) * ((K : ℝ) ^ 2 * (X ^ (1 + 2 * η) / X)) := by ring
      _ ≤ (5120 * C₁ ^ 2) * (6 * (U₀ * U₀)) * ((K : ℝ) ^ 2 * (X ^ (1 + 2 * η) / X)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hprod_U (by positivity)) (by positivity)
      _ = (5120 * C₁ ^ 2 * 6) * ((K : ℝ) ^ 2 * (U₀ * U₀) * (X ^ (1 + 2 * η) / X)) := by ring
      _ ≤ (5120 * C₁ ^ 2 * 6) * X ^ (1 - κ) := mul_le_mul_of_nonneg_left hK_U (by positivity)
  -- Piece 4: Tail A
  have hp5 : (K : ℝ) ^ 2 / X * (128 * C_r * C₁ ^ 2 * (1 + U) ^ 2 * X ^ (1 + 2 * η) * (M / T₁) ^ r) ≤
      (512 * C_r * C₁ ^ 2 * (((r + 1 : ℕ) : ℝ) + 6 * (h : ℝ)) ^ r) * X ^ (1 - κ) := by
    have h1U2 : (1 + U) ^ 2 ≤ 4 * X ^ (2 + 2 * β) := by
      have h1 : 1 + U ≤ 2 * U := by linarith only [hU_ge1]
      calc
        (1 + U) ^ 2 ≤ (2 * U) ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
        _ = 4 * (X ^ (1 + β)) ^ 2 := by rw [hU]; ring
        _ = 4 * X ^ (2 + 2 * β) := by
            rw [← Real.rpow_natCast (X ^ (1 + β)) 2, ← Real.rpow_mul hXpos.le]; congr 2; ring
    have hMT : (M / T₁) ^ r = (((r + 1 : ℕ) : ℝ) + 6 * (h : ℝ)) ^ r * X ^ (-(r : ℝ) * β) := by
      have hdiv : M / T₁ = (((r + 1 : ℕ) : ℝ) + 6 * (h : ℝ)) * X ^ (-β) := by
        rw [hM, hT₁, mul_div_assoc, ← Real.rpow_sub hXpos]
        congr 2; ring
      rw [hdiv, mul_pow, ← Real.rpow_natCast (X ^ (-β)) r, ← Real.rpow_mul hXpos.le]
      congr 2; ring
    have hpow_le : (K : ℝ) ^ 2 * X ^ (2 + 2 * β) * (X ^ (1 + 2 * η) / X) * X ^ (-(r : ℝ) * β) ≤
        X ^ (1 - κ) := by
      rw [hXdiv]
      calc
        (K : ℝ) ^ 2 * X ^ (2 + 2 * β) * X ^ (2 * η) * X ^ (-(r : ℝ) * β)
          ≤ X ^ (2 * γ) * X ^ (2 + 2 * β) * X ^ (2 * η) * X ^ (-(r : ℝ) * β) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right hK2 (by positivity)) (by positivity)) (by positivity)
        _ = X ^ (2 * γ + (2 + 2 * β) + 2 * η + -(r : ℝ) * β) := by
            rw [← Real.rpow_add hXpos, ← Real.rpow_add hXpos, ← Real.rpow_add hXpos]
        _ ≤ X ^ (1 - κ) := rpow_le_of_exp_le hX1 (by linarith only [hγ_16, hβ_32, hηu, hκ_16, hrβ])
    calc
      (K : ℝ) ^ 2 / X * (128 * C_r * C₁ ^ 2 * (1 + U) ^ 2 * X ^ (1 + 2 * η) * (M / T₁) ^ r)
        = (128 * C_r * C₁ ^ 2 * (((r + 1 : ℕ) : ℝ) + 6 * (h : ℝ)) ^ r) *
            ((1 + U) ^ 2 * ((K : ℝ) ^ 2 * (X ^ (1 + 2 * η) / X) * X ^ (-(r : ℝ) * β))) := by
          rw [hMT]; ring
      _ ≤ (128 * C_r * C₁ ^ 2 * (((r + 1 : ℕ) : ℝ) + 6 * (h : ℝ)) ^ r) *
            ((4 * X ^ (2 + 2 * β)) * ((K : ℝ) ^ 2 * (X ^ (1 + 2 * η) / X) * X ^ (-(r : ℝ) * β))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h1U2 (by positivity)) (by positivity)
      _ = (512 * C_r * C₁ ^ 2 * (((r + 1 : ℕ) : ℝ) + 6 * (h : ℝ)) ^ r) *
            ((K : ℝ) ^ 2 * X ^ (2 + 2 * β) * (X ^ (1 + 2 * η) / X) * X ^ (-(r : ℝ) * β)) := by ring
      _ ≤ (512 * C_r * C₁ ^ 2 * (((r + 1 : ℕ) : ℝ) + 6 * (h : ℝ)) ^ r) * X ^ (1 - κ) :=
          mul_le_mul_of_nonneg_left hpow_le (by positivity)
  -- Piece 5: Tail B
  have hp6 : (K : ℝ) ^ 2 / X * (160 * X ^ (1 + 2 * η) * ((16 + 8 * (2 : ℝ) ^ m) * C₁ * (1 / ρ)) *
      (8 * C₁ * (2 / ρ) ^ m * U ^ (1 - (m : ℝ)))) ≤
      (160 * ((16 + 8 * (2 : ℝ) ^ m) * C₁ * (24 * (m : ℝ))) *
        (8 * C₁ * (48 * (m : ℝ)) ^ m)) * X ^ (1 - κ) := by
    have h1ρ : 1 / ρ = (24 * (m : ℝ)) * X := by rw [hρ, one_div_one_div]; ring
    have hpow_le : (K : ℝ) ^ 2 * (X ^ (1 + 2 * η) / X) * X * X ^ (1 + β - (m : ℝ) * β) ≤ X ^ (1 - κ) := by
      rw [hXdiv]
      calc
        (K : ℝ) ^ 2 * X ^ (2 * η) * X * X ^ (1 + β - (m : ℝ) * β)
          ≤ X ^ (2 * γ) * X ^ (2 * η) * X ^ (1 : ℝ) * X ^ (1 + β - (m : ℝ) * β) := by
            rw [Real.rpow_one]
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right hK2 (by positivity)) hXpos.le) (by positivity)
        _ = X ^ (2 * γ + 2 * η + 1 + (1 + β - (m : ℝ) * β)) := by
            rw [← Real.rpow_add hXpos, ← Real.rpow_add hXpos, ← Real.rpow_add hXpos]
        _ ≤ X ^ (1 - κ) := rpow_le_of_exp_le hX1 (by linarith only [hγ_16, hβ_32, hηu, hκ_16, hmβ])
    calc
      (K : ℝ) ^ 2 / X * (160 * X ^ (1 + 2 * η) * ((16 + 8 * (2 : ℝ) ^ m) * C₁ * (1 / ρ)) *
          (8 * C₁ * (2 / ρ) ^ m * U ^ (1 - (m : ℝ))))
        = (K : ℝ) ^ 2 / X * (160 * X ^ (1 + 2 * η) * ((16 + 8 * (2 : ℝ) ^ m) * C₁ * ((24 * (m : ℝ)) * X)) *
            (8 * C₁ * ((48 * (m : ℝ)) ^ m * X ^ (1 + β - (m : ℝ) * β)))) := by
          rw [h1ρ, mul_assoc (8 * C₁), hrho_pow]
      _ = (160 * ((16 + 8 * (2 : ℝ) ^ m) * C₁ * (24 * (m : ℝ))) * (8 * C₁ * (48 * (m : ℝ)) ^ m)) *
            ((K : ℝ) ^ 2 * (X ^ (1 + 2 * η) / X) * X * X ^ (1 + β - (m : ℝ) * β)) := by ring
      _ ≤ (160 * ((16 + 8 * (2 : ℝ) ^ m) * C₁ * (24 * (m : ℝ))) * (8 * C₁ * (48 * (m : ℝ)) ^ m)) *
            X ^ (1 - κ) := mul_le_mul_of_nonneg_left hpow_le (by positivity)
  have hsum_eq :
      (K : ℝ) ^ 2 / X * (
        4 * T₁ * C_R * ((K : ℝ) * (K : ℝ)) ^ A * (1 + T₁) ^ B *
          (640 * U ^ (1 - ω + ε_R) * X ^ (1 + 2 * η) + 800 * (1 + (h : ℝ)) * U ^ (2 - ω + ε_R) * X ^ (2 * η)) +
        4 * T₁ * (1 + 1 / (2 * η)) *
          (640 * U₀ * X ^ (1 + 2 * η) + 320 * X ^ (1 + 2 * η) * (2 / ρ) ^ m * U ^ (1 - (m : ℝ))) +
        5120 * C₁ ^ 2 * (1 + U₀ + T₁) * (1 + U₀) * X ^ (1 + 2 * η) +
        128 * C_r * C₁ ^ 2 * (1 + U) ^ 2 * X ^ (1 + 2 * η) * (M / T₁) ^ r +
        160 * X ^ (1 + 2 * η) * ((16 + 8 * (2 : ℝ) ^ m) * C₁ * (1 / ρ)) *
          (8 * C₁ * (2 / ρ) ^ m * U ^ (1 - (m : ℝ)))) =
      (K : ℝ) ^ 2 / X * (4 * T₁ * C_R * ((K : ℝ) * (K : ℝ)) ^ A * (1 + T₁) ^ B *
        (640 * U ^ (1 - ω + ε_R) * X ^ (1 + 2 * η) + 800 * (1 + (h : ℝ)) * U ^ (2 - ω + ε_R) * X ^ (2 * η))) +
      (K : ℝ) ^ 2 / X * (4 * T₁ * (1 + 1 / (2 * η)) *
        (640 * U₀ * X ^ (1 + 2 * η) + 320 * X ^ (1 + 2 * η) * (2 / ρ) ^ m * U ^ (1 - (m : ℝ)))) +
      (K : ℝ) ^ 2 / X * (5120 * C₁ ^ 2 * (1 + U₀ + T₁) * (1 + U₀) * X ^ (1 + 2 * η)) +
      (K : ℝ) ^ 2 / X * (128 * C_r * C₁ ^ 2 * (1 + U) ^ 2 * X ^ (1 + 2 * η) * (M / T₁) ^ r) +
      (K : ℝ) ^ 2 / X * (160 * X ^ (1 + 2 * η) * ((16 + 8 * (2 : ℝ) ^ m) * C₁ * (1 / ρ)) *
        (8 * C₁ * (2 / ρ) ^ m * U ^ (1 - (m : ℝ)))) := by ring
  rw [hsum_eq]
  linarith only [hp2, hp3, hp4, hp5, hp6]

private lemma dyadic_trunc_corr_step
    {η ω θ ν A B δ_z C_z E C₁ C_R C_r Δ β γ ε_R κ X δ U₀ U T₁ M ρ : ℝ}
    {h K m r : ℕ}
    (hη : 0 < η) (hηu : η ≤ 1 / 16) (hω : 0 < ω) (hωu : ω ≤ 1 / 2)
    (hθ : 0 < θ) (hν : 0 < ν) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hδz : 0 < δ_z) (hC_z : 0 < C_z) (hE : 0 ≤ E)
    (hzero : ∀ z : ℂ, 1 / 2 + η - δ_z ≤ z.re → z ≠ 1 → riemannZeta z ≠ 0)
    (hpoly : ∀ s : ℂ, 1 / 2 + η ≤ s.re → ‖invZeta s‖ ≤ C_z * (1 + |s.im|) ^ E)
    (hC₁ : 0 < C₁) (hCR : 0 < C_R) (hCr : 0 < C_r)
    (hL1_0U : ∀ V : ℝ, 2 ≤ V →
      ∫ x in (0 : ℝ)..V, ‖invZeta ((1 / 2 + η : ℂ) + (x : ℂ) * Complex.I)‖ ≤ C₁ * V)
    (hL1_sym : ∀ V : ℝ, 0 ≤ V →
      ∫ x in (-V)..V, ‖invZeta ((1 / 2 + η : ℂ) + (x : ℂ) * Complex.I)‖ ≤ 4 * C₁ * (1 + V))
    (hRat_all : ∀ V : ℝ, 2 ≤ V →
      ∀ a b : ℂ, a.re = η → b.re = η → |a.im| ≤ V ^ θ → |b.im| ≤ V ^ θ →
      ∀ k' l' : ℕ, 1 ≤ k' → 1 ≤ l' → (k' : ℝ) ≤ V ^ ν → (l' : ℝ) ≤ V ^ ν →
        ‖(∫ x in (0 : ℝ)..V,
            ((l' : ℂ) / (k' : ℂ)) ^ (2 * Complex.I * (x : ℂ)) /
              (riemannZeta (1 / 2 + a + (x : ℂ) * Complex.I) *
                riemannZeta (1 / 2 + b + ((-x : ℝ) : ℂ) * Complex.I))) -
          (if k' = l' then (V : ℂ) * (riemannZeta (1 + (a + b)) / riemannZeta (2 + 2 * (a + b))) else 0)‖ ≤
          C_R * V ^ (1 - ω + ε_R) * ((k' : ℝ) * (l' : ℝ)) ^ A * (1 + |a.im| + |b.im|) ^ B)
    (hOsc : ∀ {x τ : ℝ}, τ ≠ 0 → (1 + |x|) * ((h : ℝ) * Real.exp 1 / X) ≤ M →
      ‖oscKernel (smoothBump (r + 1) (δ / ((r + 1 : ℕ) : ℝ)) 0 (Real.log 2)) η X (h : ℝ) x τ‖ ≤
        C_r * (1 + (h : ℝ) / X) * X ^ (1 + 2 * η) * (M / |τ|) ^ r)
    (hΔ_eq : Δ = ω - 2 * η) (hΔ : 0 < Δ)
    (hβ_pos : 0 < β) (hβ_32 : β ≤ 1 / 32) (hβB_mul : β * (B + 2) ≤ Δ / 64)
    (hγ_pos : 0 < γ) (hγ_16 : γ ≤ 1 / 16) (hγA_mul : γ * (A + 2) ≤ Δ / 32)
    (hεR_eq : ε_R = Δ / 8) (hεR_pos : 0 < ε_R)
    (hκ_Δ : κ ≤ Δ / 2) (hκ_β : κ ≤ β) (hκ_16 : κ ≤ 1 / 16)
    (hm_E : E + 2 ≤ (m : ℝ)) (hm2 : 2 ≤ m) (hr1 : 1 ≤ r)
    (hmβ : 4 ≤ (m : ℝ) * β) (hrβ : 4 ≤ (r : ℝ) * β)
    (hh : 0 < h) (hh1 : (1 : ℝ) ≤ (h : ℝ))
    (hX16 : 16 ≤ X) (hX24h : 24 * (h : ℝ) ≤ X)
    (hKX : (K : ℝ) ≤ X ^ γ)
    (hδ_eq : δ = X ^ (-β)) (hδ_pos : 0 < δ) (hδ_4 : δ ≤ 1 / 4)
    (hU₀_eq : U₀ = X ^ (1 / 4 : ℝ)) (hU_eq : U = X ^ (1 + β)) (hT₁_eq : T₁ = X ^ (2 * β))
    (hM_eq : M = (((r + 1 : ℕ) : ℝ) + 6 * (h : ℝ)) * X ^ β) (hρ_eq : ρ = 1 / (24 * X * (m : ℝ)))
    (hU₀_ge2 : 2 ≤ U₀) (hU₀U : U₀ ≤ U) (hT₁_ge1 : 1 ≤ T₁) (hT₁_U₀ : T₁ ≤ U₀ ^ θ)
    (hK_U₀ : (K : ℝ) ≤ U₀ ^ ν) (hM1 : 1 ≤ M) (hMU : (1 + U) * ((h : ℝ) * Real.exp 1 / X) ≤ M) :
    |∑ n ∈ Finset.Ioc ⌊X⌋₊ ⌊2 * X⌋₊,
      (truncLiouville K n : ℝ) * (truncLiouville K (n + h) : ℝ)| ≤
    ((28 + (m : ℝ) * ((r + 1 : ℕ) : ℝ) + 100 * (m : ℝ) ^ 2 * (h : ℝ)) +
     4 * C_R * (2 : ℝ) ^ B * (640 + 800 * (1 + (h : ℝ))) +
     4 * (1 + 1 / (2 * η)) * (640 + 320 * (48 * (m : ℝ)) ^ m) +
     5120 * C₁ ^ 2 * 6 +
     512 * C_r * C₁ ^ 2 * (((r + 1 : ℕ) : ℝ) + 6 * (h : ℝ)) ^ r +
     160 * ((16 + 8 * (2 : ℝ) ^ m) * C₁ * (24 * (m : ℝ))) *
       (8 * C₁ * (48 * (m : ℝ)) ^ m)) * X ^ (1 - κ) := by
  have hX1 : 1 ≤ X := by linarith only [hX16]
  have hXpos : 0 < X := by linarith only [hX16]
  have hU_ge1 : 1 ≤ U := by linarith only [hU₀_ge2, hU₀U]
  -- Step 1: Unsmooth + physical-space approximation
  have huns := unsmooth_dyadic_sum (r := r) (K := K) (h := h) (X := X) hδ_pos hδ_4 (by linarith only [hX16])
  have hphys := pair_phys_approx (r := r) (m := m) (K := K) (h := h) hr1 hm2 hδ_pos hδ_4 hh hX24h
  have htri_phys := abs_le_tri_div hXpos (by linarith only [hphys.1, hXpos]) huns hphys.2
  -- Step 2: Physical error terms `≤ c1 * X ^ (1 - κ)`
  have hpart1 : (20 * δ * X + 8) + ((m : ℝ) * ((r + 1 : ℕ) : ℝ) / δ + 100 * (m : ℝ) ^ 2 * (h : ℝ)) ≤
      (28 + (m : ℝ) * ((r + 1 : ℕ) : ℝ) + 100 * (m : ℝ) ^ 2 * (h : ℝ)) * X ^ (1 - κ) := by
    have hδX : δ * X ≤ X ^ (1 - κ) := by
      rw [hδ_eq]
      have hδX_eq : X ^ (-β) * X = X ^ (1 - β) := by
        rw [show (1 - β : ℝ) = -β + 1 by ring, Real.rpow_add hXpos, Real.rpow_one]
      rw [hδX_eq]
      exact rpow_le_of_exp_le hX1 (by linarith only [hκ_β])
    have h1pow : 1 ≤ X ^ (1 - κ) := Real.one_le_rpow hX1 (by linarith only [hκ_16])
    have hinvδ : 1 / δ ≤ X ^ (1 - κ) := by
      rw [hδ_eq, Real.rpow_neg hXpos.le, one_div, inv_inv]
      exact rpow_le_of_exp_le hX1 (by linarith only [hβ_32, hκ_16])
    have hmδ : (m : ℝ) * ((r + 1 : ℕ) : ℝ) / δ ≤ ((m : ℝ) * ((r + 1 : ℕ) : ℝ)) * X ^ (1 - κ) := by
      rw [div_eq_mul_one_div]
      exact mul_le_mul_of_nonneg_left hinvδ (by positivity)
    have hm2h : 100 * (m : ℝ) ^ 2 * (h : ℝ) ≤ (100 * (m : ℝ) ^ 2 * (h : ℝ)) * X ^ (1 - κ) := by
      simpa using mul_le_mul_of_nonneg_left h1pow (by positivity : (0 : ℝ) ≤ 100 * (m : ℝ) ^ 2 * (h : ℝ))
    linarith only [hδX, h1pow, hmδ, hm2h]
  -- Step 3: Spectral Fubini + uniform `(k, l)` bound summed over `k, l ∈ Icc 1 K`
  have hfub := pair_spectral_fubini (r := r) (m := m) (K := K) (h := h)
    hη hηu hδz hzero hC_z hE hpoly hm_E hδ_pos hδ_4 hh hX1
  let B_kl : ℝ :=
    4 * T₁ * C_R * ((K : ℝ) * (K : ℝ)) ^ A * (1 + T₁) ^ B *
      (640 * U ^ (1 - ω + ε_R) * X ^ (1 + 2 * η) + 800 * (1 + (h : ℝ)) * U ^ (2 - ω + ε_R) * X ^ (2 * η)) +
    4 * T₁ * (1 + 1 / (2 * η)) *
      (640 * U₀ * X ^ (1 + 2 * η) + 320 * X ^ (1 + 2 * η) * (2 / ρ) ^ m * U ^ (1 - (m : ℝ))) +
    5120 * C₁ ^ 2 * (1 + U₀ + T₁) * (1 + U₀) * X ^ (1 + 2 * η) +
    128 * C_r * C₁ ^ 2 * (1 + U) ^ 2 * X ^ (1 + 2 * η) * (M / T₁) ^ r +
    160 * X ^ (1 + 2 * η) * ((16 + 8 * (2 : ℝ) ^ m) * C₁ * (1 / ρ)) *
      (8 * C₁ * (2 / ρ) ^ m * U ^ (1 - (m : ℝ)))
  have hIphys_le :
      |∫ u : ℝ,
        smoothBump (r + 1) (δ / ((r + 1 : ℕ) : ℝ)) 0 (Real.log 2) u *
        smoothTruncLiouville K m (1 / (24 * X * (m : ℝ))) (X * Real.exp u) *
        smoothTruncLiouville K m (1 / (24 * X * (m : ℝ))) (X * Real.exp u + (h : ℝ))| ≤
      (K : ℝ) ^ 2 * B_kl := by
    have hnorm_eq :
        |∫ u : ℝ,
          smoothBump (r + 1) (δ / ((r + 1 : ℕ) : ℝ)) 0 (Real.log 2) u *
          smoothTruncLiouville K m (1 / (24 * X * (m : ℝ))) (X * Real.exp u) *
          smoothTruncLiouville K m (1 / (24 * X * (m : ℝ))) (X * Real.exp u + (h : ℝ))| =
        ‖Complex.ofReal (∫ u : ℝ,
          smoothBump (r + 1) (δ / ((r + 1 : ℕ) : ℝ)) 0 (Real.log 2) u *
          smoothTruncLiouville K m (1 / (24 * X * (m : ℝ))) (X * Real.exp u) *
          smoothTruncLiouville K m (1 / (24 * X * (m : ℝ))) (X * Real.exp u + (h : ℝ)))‖ := by
      rw [Complex.norm_real, Real.norm_eq_abs]
    rw [hnorm_eq, hfub, norm_mul, norm_pow]
    have hpi : ‖(1 / (2 * Real.pi) : ℂ)‖ ^ 2 ≤ 1 := by
      have hpi2 : 1 ≤ 2 * Real.pi := by have := Real.pi_gt_three; linarith only [this]
      rw [show (1 / (2 * Real.pi) : ℂ) = ((1 / (2 * Real.pi) : ℝ) : ℂ) by push_cast; rfl,
        Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      have hle1 : 1 / (2 * Real.pi) ≤ 1 := (div_le_one (by positivity)).mpr hpi2
      have hnn : 0 ≤ 1 / (2 * Real.pi) := by positivity
      calc
        (1 / (2 * Real.pi)) ^ 2 = (1 / (2 * Real.pi)) * (1 / (2 * Real.pi)) := sq _
        _ ≤ 1 * 1 := mul_le_mul hle1 hle1 hnn zero_le_one
        _ = 1 := one_mul 1
    have hsum_le : ‖∑ k ∈ Finset.Icc 1 K, ∑ l ∈ Finset.Icc 1 K,
          (((k : ℝ) ^ (-(1 + 2 * η)) * (l : ℝ) ^ (-(1 + 2 * η)) : ℝ) : ℂ) *
          ∫ t₁ : ℝ, ∫ t₂ : ℝ,
            invZeta ((1 / 2 + η : ℂ) + (t₁ : ℂ) * Complex.I) *
            invZeta ((1 / 2 + η : ℂ) + (t₂ : ℂ) * Complex.I) *
            (sincC (((1 / (24 * X * (m : ℝ)) : ℝ) : ℂ) * ((1 / 2 + η : ℂ) + (t₁ : ℂ) * Complex.I))) ^ m *
            (sincC (((1 / (24 * X * (m : ℝ)) : ℝ) : ℂ) * ((1 / 2 + η : ℂ) + (t₂ : ℂ) * Complex.I))) ^ m *
            ((k : ℂ) ^ (-2 * Complex.I * (t₁ : ℂ))) *
            ((l : ℂ) ^ (-2 * Complex.I * (t₂ : ℂ))) *
            oscKernel (smoothBump (r + 1) (δ / ((r + 1 : ℕ) : ℝ)) 0 (Real.log 2)) η X (h : ℝ) (-t₂) (t₁ + t₂)‖ ≤
        (K : ℝ) ^ 2 * B_kl := by
      refine (norm_sum_le _ _).trans ?_
      have houter : ∑ k ∈ Finset.Icc 1 K, ‖∑ l ∈ Finset.Icc 1 K,
            (((k : ℝ) ^ (-(1 + 2 * η)) * (l : ℝ) ^ (-(1 + 2 * η)) : ℝ) : ℂ) *
            ∫ t₁ : ℝ, ∫ t₂ : ℝ,
              invZeta ((1 / 2 + η : ℂ) + (t₁ : ℂ) * Complex.I) *
              invZeta ((1 / 2 + η : ℂ) + (t₂ : ℂ) * Complex.I) *
              (sincC (((1 / (24 * X * (m : ℝ)) : ℝ) : ℂ) * ((1 / 2 + η : ℂ) + (t₁ : ℂ) * Complex.I))) ^ m *
              (sincC (((1 / (24 * X * (m : ℝ)) : ℝ) : ℂ) * ((1 / 2 + η : ℂ) + (t₂ : ℂ) * Complex.I))) ^ m *
              ((k : ℂ) ^ (-2 * Complex.I * (t₁ : ℂ))) *
              ((l : ℂ) ^ (-2 * Complex.I * (t₂ : ℂ))) *
              oscKernel (smoothBump (r + 1) (δ / ((r + 1 : ℕ) : ℝ)) 0 (Real.log 2)) η X (h : ℝ) (-t₂) (t₁ + t₂)‖ ≤
          ∑ _k ∈ Finset.Icc 1 K, ∑ _l ∈ Finset.Icc 1 K, B_kl := by
        refine Finset.sum_le_sum fun k hk => (norm_sum_le _ _).trans (Finset.sum_le_sum fun l hl => ?_)
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
        have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
        have hl1 : 1 ≤ l := (Finset.mem_Icc.mp hl).1
        have hkK : (k : ℝ) ≤ (K : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hk).2
        have hlK : (l : ℝ) ≤ (K : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hl).2
        have hkl_dec : (k : ℝ) ^ (-(1 + 2 * η)) * (l : ℝ) ^ (-(1 + 2 * η)) ≤ 1 := by
          have hk1r : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
          have hl1r : (1 : ℝ) ≤ (l : ℝ) := by exact_mod_cast hl1
          have h1 : (k : ℝ) ^ (-(1 + 2 * η)) ≤ 1 :=
            Real.rpow_le_one_of_one_le_of_nonpos hk1r (by linarith only [hη])
          have h2 : (l : ℝ) ^ (-(1 + 2 * η)) ≤ 1 :=
            Real.rpow_le_one_of_one_le_of_nonpos hl1r (by linarith only [hη])
          calc
            (k : ℝ) ^ (-(1 + 2 * η)) * (l : ℝ) ^ (-(1 + 2 * η))
              ≤ 1 * 1 := mul_le_mul h1 h2 (Real.rpow_nonneg (by positivity) _) zero_le_one
            _ = 1 := one_mul 1
        have hsp := spectral_pair_kl_bound (r := r) (m := m) (k := k) (l := l)
          hm_E hδ_pos hδ_4 hη hηu hωu hεR_pos hCR hC₁ hCr hθ hν hA hB hδz hC_z hE hzero hpoly
          hRat_all hL1_0U hL1_sym hOsc
          hh1 hX24h hU₀_ge2 hU₀U hT₁_ge1 hT₁_U₀ hk1 hl1 (hkK.trans hK_U₀) (hlK.trans hK_U₀) hM1 hMU
        have hklA : ((k : ℝ) * (l : ℝ)) ^ A ≤ ((K : ℝ) * (K : ℝ)) ^ A :=
          Real.rpow_le_rpow (by positivity) (mul_le_mul hkK hlK (by positivity) (by positivity)) hA
        have hterm1 : 4 * T₁ * C_R * ((k : ℝ) * (l : ℝ)) ^ A * (1 + T₁) ^ B *
              (640 * U ^ (1 - ω + ε_R) * X ^ (1 + 2 * η) + 800 * (1 + (h : ℝ)) * U ^ (2 - ω + ε_R) * X ^ (2 * η)) ≤
            4 * T₁ * C_R * ((K : ℝ) * (K : ℝ)) ^ A * (1 + T₁) ^ B *
              (640 * U ^ (1 - ω + ε_R) * X ^ (1 + 2 * η) + 800 * (1 + (h : ℝ)) * U ^ (2 - ω + ε_R) * X ^ (2 * η)) := by
          have hnn_rhs : 0 ≤ 640 * U ^ (1 - ω + ε_R) * X ^ (1 + 2 * η) +
              800 * (1 + (h : ℝ)) * U ^ (2 - ω + ε_R) * X ^ (2 * η) := by positivity
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hklA (by positivity)) (by positivity))
            hnn_rhs
        have hsp_le : ‖∫ t₁ : ℝ, ∫ t₂ : ℝ,
              invZeta ((1 / 2 + η : ℂ) + (t₁ : ℂ) * Complex.I) *
              invZeta ((1 / 2 + η : ℂ) + (t₂ : ℂ) * Complex.I) *
              (sincC (((1 / (24 * X * (m : ℝ)) : ℝ) : ℂ) * ((1 / 2 + η : ℂ) + (t₁ : ℂ) * Complex.I))) ^ m *
              (sincC (((1 / (24 * X * (m : ℝ)) : ℝ) : ℂ) * ((1 / 2 + η : ℂ) + (t₂ : ℂ) * Complex.I))) ^ m *
              ((k : ℂ) ^ (-2 * Complex.I * (t₁ : ℂ))) *
              ((l : ℂ) ^ (-2 * Complex.I * (t₂ : ℂ))) *
              oscKernel (smoothBump (r + 1) (δ / ((r + 1 : ℕ) : ℝ)) 0 (Real.log 2)) η X (h : ℝ) (-t₂) (t₁ + t₂)‖ ≤ B_kl := by
          dsimp only at hsp
          rw [← hρ_eq] at hsp ⊢
          dsimp only [B_kl]
          linarith only [hsp, hterm1]
        calc
          ((k : ℝ) ^ (-(1 + 2 * η)) * (l : ℝ) ^ (-(1 + 2 * η))) * ‖_‖
            ≤ 1 * B_kl := mul_le_mul hkl_dec hsp_le (norm_nonneg _) zero_le_one
          _ = B_kl := one_mul _
      refine houter.trans ?_
      simp only [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
      ring_nf; rfl
    calc
      ‖(1 / (2 * Real.pi) : ℂ)‖ ^ 2 * ‖_‖ ≤ 1 * ((K : ℝ) ^ 2 * B_kl) :=
        mul_le_mul hpi hsum_le (norm_nonneg _) zero_le_one
      _ = (K : ℝ) ^ 2 * B_kl := one_mul _
  -- Step 4: Combine via `spectral_power_assembly`
  have hspec_pow := spectral_power_assembly (h := h) (K := K) (m := m) (r := r)
    hη hηu hω hA hB hΔ_eq hΔ hβ_pos hβ_32 hβB_mul hγ_pos hγ_16 hγA_mul
    hεR_eq hκ_Δ hκ_16 hmβ hrβ hCR hC₁ hCr hX16 hKX
    hU₀_eq hU_eq hT₁_eq hM_eq hρ_eq hU₀_ge2 hT₁_ge1 hU_ge1
  have hspec_div :
      |∫ u : ℝ,
        smoothBump (r + 1) (δ / ((r + 1 : ℕ) : ℝ)) 0 (Real.log 2) u *
        smoothTruncLiouville K m (1 / (24 * X * (m : ℝ))) (X * Real.exp u) *
        smoothTruncLiouville K m (1 / (24 * X * (m : ℝ))) (X * Real.exp u + (h : ℝ))| / X ≤
      (K : ℝ) ^ 2 / X * B_kl := by
    have hdiv := div_le_div_of_nonneg_right hIphys_le hXpos.le
    rwa [← div_mul_eq_mul_div] at hdiv
  dsimp only [B_kl] at hspec_div
  linarith only [htri_phys, hpart1, hspec_div, hspec_pow]

lemma dyadic_trunc_corr_bound_largeX
    {η ω θ ν A B δ_z : ℝ}
    (hη : 0 < η) (hηu : η ≤ 1 / 16) (hω : 0 < ω) (hωu : ω ≤ 1 / 2)
    (hθ : 0 < θ) (hν : 0 < ν) (hA : 0 ≤ A) (hB : 0 ≤ B) (h2ηω : 2 * η < ω)
    (hδz : 0 < δ_z)
    (hzero : ∀ z : ℂ, 1 / 2 + η - δ_z ≤ z.re → z ≠ 1 → riemannZeta z ≠ 0)
    (hR : RatiosHyp η ω θ ν A B) :
    ∃ γ κ : ℝ, 0 < γ ∧ 0 < κ ∧ κ ≤ γ ∧ κ < 1 ∧
      ∀ h : ℕ, 0 < h → ∃ C_big X₀ : ℝ, 0 < C_big ∧ 16 ≤ X₀ ∧ 24 * (h : ℝ) ≤ X₀ ∧
        ∀ X : ℝ, X₀ ≤ X → ∀ K : ℕ, 1 ≤ K → (K : ℝ) ≤ X ^ γ →
          |∑ n ∈ Finset.Ioc ⌊X⌋₊ ⌊2 * X⌋₊,
            (truncLiouville K n : ℝ) * (truncLiouville K (n + h) : ℝ)| ≤
            C_big * X ^ (1 - κ) := by
  obtain ⟨C_z, E, hC_z, hE, hpoly⟩ := norm_invZeta_poly_bound hη hηu hδz hzero
  have hcont_iz : Continuous (fun x : ℝ => invZeta ((1 / 2 + η : ℂ) + (x : ℂ) * Complex.I)) := by
    have hdiff : DifferentiableOn ℂ invZeta {s : ℂ | 1 / 2 + η - δ_z < s.re} :=
      differentiableOn_invZeta fun z hz hne => hzero z hz.le hne
    have hopen : IsOpen {s : ℂ | 1 / 2 + η - δ_z < s.re} :=
      isOpen_lt continuous_const Complex.continuous_re
    rw [continuous_iff_continuousAt]
    intro t
    have hmem : (1 / 2 + η : ℂ) + (t : ℂ) * Complex.I ∈ {s : ℂ | 1 / 2 + η - δ_z < s.re} := by
      change 1 / 2 + η - δ_z < ((1 / 2 + η : ℂ) + (t : ℂ) * Complex.I).re; simp; linarith only [hδz]
    exact ContinuousAt.comp (g := invZeta)
      (f := fun u : ℝ => (1 / 2 + η : ℂ) + (u : ℂ) * Complex.I)
      (hdiff.differentiableAt (hopen.mem_nhds hmem)).continuousAt
      (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).continuousAt
  obtain ⟨C₁, hC₁, hL1_0U, hL1_sym⟩ := invZeta_L1_interval_bound hη hηu hω hν hR hcont_iz
  let Δ : ℝ := ω - 2 * η
  have hΔ : 0 < Δ := by dsimp [Δ]; linarith only [h2ηω]
  let β : ℝ := min (Δ / (64 * (B + 2))) (min (θ / 32) (1 / 32))
  let γ : ℝ := min (ν / 16) (min (1 / 16) (Δ / (32 * (A + 2))))
  let ε_R : ℝ := Δ / 8
  let m : ℕ := Nat.ceil E + Nat.ceil (4 / β) + 6
  let r : ℕ := Nat.ceil (4 / β) + 2
  let κ : ℝ := min (Δ / 2) (min β γ)
  have hβ_pos : 0 < β := by
    dsimp [β]; exact lt_min (by positivity) (lt_min (by positivity) (by norm_num))
  have hβ_32 : β ≤ 1 / 32 := (min_le_right _ _).trans (min_le_right _ _)
  have hβ_θ : β ≤ θ / 32 := (min_le_right _ _).trans (min_le_left _ _)
  have hβ_B : β ≤ Δ / (64 * (B + 2)) := min_le_left _ _
  have hβB_mul : β * (B + 2) ≤ Δ / 64 := by
    have h1 := mul_le_mul_of_nonneg_right hβ_B (by linarith only [hB] : 0 ≤ B + 2)
    have h2 : Δ / (64 * (B + 2)) * (B + 2) = Δ / 64 := by field_simp [show B + 2 ≠ 0 by linarith only [hB]]
    linarith only [h1, h2]
  have hγ_pos : 0 < γ := by
    dsimp [γ]; exact lt_min (by positivity) (lt_min (by norm_num) (by positivity))
  have hγ_16 : γ ≤ 1 / 16 := (min_le_right _ _).trans (min_le_left _ _)
  have hγ_ν : γ ≤ ν / 16 := min_le_left _ _
  have hγ_A : γ ≤ Δ / (32 * (A + 2)) := (min_le_right _ _).trans (min_le_right _ _)
  have hγA_mul : γ * (A + 2) ≤ Δ / 32 := by
    have h1 := mul_le_mul_of_nonneg_right hγ_A (by linarith only [hA] : 0 ≤ A + 2)
    have h2 : Δ / (32 * (A + 2)) * (A + 2) = Δ / 32 := by field_simp [show A + 2 ≠ 0 by linarith only [hA]]
    linarith only [h1, h2]
  have hεR_pos : 0 < ε_R := by dsimp [ε_R]; positivity
  have hm_E : E + 2 ≤ (m : ℝ) := by
    dsimp [m]; push_cast
    have h1 := Nat.le_ceil E
    have h2 : (0 : ℝ) ≤ (Nat.ceil (4 / β) : ℝ) := Nat.cast_nonneg _
    linarith only [h1, h2]
  have hm2 : 2 ≤ m := by dsimp [m]; omega
  have hr1 : 1 ≤ r := by dsimp [r]; omega
  have hmβ : 4 ≤ (m : ℝ) * β := by
    have hceil : 4 / β ≤ (Nat.ceil (4 / β) : ℝ) := Nat.le_ceil (4 / β)
    have hmge : (Nat.ceil (4 / β) : ℝ) ≤ (m : ℝ) := by dsimp [m]; push_cast; linarith only [Nat.cast_nonneg (α := ℝ) (Nat.ceil E)]
    have h1 := mul_le_mul_of_nonneg_right (hceil.trans hmge) hβ_pos.le
    rwa [div_mul_cancel₀ _ hβ_pos.ne'] at h1
  have hrβ : 4 ≤ (r : ℝ) * β := by
    have hceil : 4 / β ≤ (Nat.ceil (4 / β) : ℝ) := Nat.le_ceil (4 / β)
    have hrge : (Nat.ceil (4 / β) : ℝ) ≤ (r : ℝ) := by dsimp [r]; push_cast; linarith only
    have h1 := mul_le_mul_of_nonneg_right (hceil.trans hrge) hβ_pos.le
    rwa [div_mul_cancel₀ _ hβ_pos.ne'] at h1
  have hκ_pos : 0 < κ := lt_min (by positivity) (lt_min hβ_pos hγ_pos)
  have hκ_Δ : κ ≤ Δ / 2 := min_le_left _ _
  have hκ_β : κ ≤ β := (min_le_right _ _).trans (min_le_left _ _)
  have hκ_γ : κ ≤ γ := (min_le_right _ _).trans (min_le_right _ _)
  have hκ_16 : κ ≤ 1 / 16 := hκ_γ.trans hγ_16
  obtain ⟨C_R, hCR, hRat_full⟩ := hR ε_R hεR_pos
  obtain ⟨C_r, hCr, hOsc_all⟩ := norm_oscKernel_ibp_le r
  refine ⟨γ, κ, hγ_pos, hκ_pos, hκ_γ, by linarith only [hκ_16], ?_⟩
  intro h hh
  have hh1 : (1 : ℝ) ≤ (h : ℝ) := by exact_mod_cast hh
  let X₀ : ℝ := max (24 * (h : ℝ)) (max 16 ((4 : ℝ) ^ (1 / β)))
  have hX₀_16 : 16 ≤ X₀ := (le_max_left _ _).trans (le_max_right _ _)
  have hX₀_h : 24 * (h : ℝ) ≤ X₀ := le_max_left _ _
  let C_big : ℝ :=
    (28 + (m : ℝ) * ((r + 1 : ℕ) : ℝ) + 100 * (m : ℝ) ^ 2 * (h : ℝ)) +
    4 * C_R * (2 : ℝ) ^ B * (640 + 800 * (1 + (h : ℝ))) +
    4 * (1 + 1 / (2 * η)) * (640 + 320 * (48 * (m : ℝ)) ^ m) +
    5120 * C₁ ^ 2 * 6 +
    512 * C_r * C₁ ^ 2 * (((r + 1 : ℕ) : ℝ) + 6 * (h : ℝ)) ^ r +
    160 * ((16 + 8 * (2 : ℝ) ^ m) * C₁ * (24 * (m : ℝ))) *
      (8 * C₁ * (48 * (m : ℝ)) ^ m)
  have hCbig_pos : 0 < C_big := by dsimp [C_big]; positivity
  refine ⟨C_big, X₀, hCbig_pos, hX₀_16, hX₀_h, ?_⟩
  intro X hX K _hK1 hKX
  have hX16 : 16 ≤ X := hX₀_16.trans hX
  have hX24h : 24 * (h : ℝ) ≤ X := hX₀_h.trans hX
  have hX1 : 1 ≤ X := by linarith only [hX16]
  have hXpos : 0 < X := by linarith only [hX16]
  have hX4β : (4 : ℝ) ^ (1 / β) ≤ X := ((le_max_right _ _).trans (le_max_right _ _)).trans hX
  have hδ_pos : 0 < X ^ (-β) := by positivity
  have hδ_4 : X ^ (-β) ≤ 1 / 4 := by
    have h4 : (4 : ℝ) ≤ X ^ β := by
      have h1 := Real.rpow_le_rpow (by positivity) hX4β hβ_pos.le
      rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 4), one_div_mul_cancel hβ_pos.ne',
        Real.rpow_one] at h1
      exact h1
    rw [Real.rpow_neg hXpos.le, one_div]
    exact inv_anti₀ (by norm_num) h4
  have hU₀_ge2 : 2 ≤ X ^ (1 / 4 : ℝ) := by
    have h1 := Real.rpow_le_rpow (by norm_num : (0 : ℝ) ≤ 16) hX16 (by norm_num : (0 : ℝ) ≤ 1 / 4)
    have h16 : (16 : ℝ) ^ (1 / 4 : ℝ) = 2 := by
      rw [show (16 : ℝ) = (2 : ℝ) ^ (4 : ℝ) by norm_num,
        ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num
    linarith only [h1, h16]
  have hU₀U : X ^ (1 / 4 : ℝ) ≤ X ^ (1 + β) :=
    rpow_le_of_exp_le hX1 (by linarith only [hβ_pos])
  have hT₁_ge1 : 1 ≤ X ^ (2 * β) := Real.one_le_rpow hX1 (by positivity)
  have hT₁_U₀ : X ^ (2 * β) ≤ (X ^ (1 / 4 : ℝ)) ^ θ := by
    rw [← Real.rpow_mul hXpos.le]
    exact rpow_le_of_exp_le hX1 (by linarith only [hβ_θ, hθ])
  have hK_U₀ : (K : ℝ) ≤ (X ^ (1 / 4 : ℝ)) ^ ν := by
    refine hKX.trans ?_
    rw [← Real.rpow_mul hXpos.le]
    exact rpow_le_of_exp_le hX1 (by linarith only [hγ_ν, hν])
  have hM1 : 1 ≤ (((r + 1 : ℕ) : ℝ) + 6 * (h : ℝ)) * X ^ β := by
    have hXβ : 1 ≤ X ^ β := Real.one_le_rpow hX1 hβ_pos.le
    have hr1r : (1 : ℝ) ≤ ((r + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ r + 1)
    have hfac : 1 ≤ ((r + 1 : ℕ) : ℝ) + 6 * (h : ℝ) := by linarith only [hr1r, hh1]
    calc
      (1 : ℝ) = 1 * 1 := (one_mul 1).symm
      _ ≤ (((r + 1 : ℕ) : ℝ) + 6 * (h : ℝ)) * X ^ β := mul_le_mul hfac hXβ zero_le_one (by positivity)
  have hMδ : ((r + 1 : ℕ) : ℝ) / X ^ (-β) ≤ (((r + 1 : ℕ) : ℝ) + 6 * (h : ℝ)) * X ^ β := by
    rw [Real.rpow_neg hXpos.le, div_inv_eq_mul]
    have hnn : 0 ≤ 6 * (h : ℝ) * X ^ β := by positivity
    linarith only [hnn]
  have hMU : (1 + X ^ (1 + β)) * ((h : ℝ) * Real.exp 1 / X) ≤
      (((r + 1 : ℕ) : ℝ) + 6 * (h : ℝ)) * X ^ β := by
    have hU1 : 1 ≤ X ^ (1 + β) := by linarith only [hU₀_ge2, hU₀U]
    have he3 : Real.exp 1 ≤ 3 := by have := Real.exp_one_lt_d9; linarith only [this]
    have h1U : 1 + X ^ (1 + β) ≤ 2 * X ^ (1 + β) := by linarith only [hU1]
    have hUX : X ^ (1 + β) / X = X ^ β := by
      rw [Real.rpow_add hXpos, Real.rpow_one, mul_div_cancel_left₀ _ hXpos.ne']
    have hstep : (1 + X ^ (1 + β)) * ((h : ℝ) * Real.exp 1 / X) ≤ 6 * (h : ℝ) * X ^ β := by
      calc
        (1 + X ^ (1 + β)) * ((h : ℝ) * Real.exp 1 / X)
          ≤ (2 * X ^ (1 + β)) * ((h : ℝ) * 3 / X) :=
            mul_le_mul h1U (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left he3 (by positivity)) hXpos.le)
              (by positivity) (by positivity)
        _ = 6 * (h : ℝ) * (X ^ (1 + β) / X) := by ring
        _ = 6 * (h : ℝ) * X ^ β := by rw [hUX]
    have hnn : 0 ≤ ((r + 1 : ℕ) : ℝ) * X ^ β := by positivity
    linarith only [hstep, hnn]
  exact dyadic_trunc_corr_step (h := h) (K := K) (m := m) (r := r)
    hη hηu hω hωu hθ hν hA hB hδz hC_z hE hzero hpoly hC₁ hCR hCr
    hL1_0U hL1_sym
    (fun V hV a b ha hb ha' hb' k' l' hk' hl' hkV hlV =>
      (hRat_full V hV a b ha hb ha' hb' k' l' hk' hl' hkV hlV).2)
    (fun hτ hxM => hOsc_all hδ_pos hδ_4 hη hηu hX1 (by linarith only [hh1] : 0 < (h : ℝ)) hτ hM1 hMδ hxM)
    rfl hΔ hβ_pos hβ_32 hβB_mul hγ_pos hγ_16 hγA_mul rfl hεR_pos
    hκ_Δ hκ_β hκ_16 hm_E hm2 hr1 hmβ hrβ hh hh1 hX16 hX24h hKX
    rfl hδ_pos hδ_4 rfl rfl rfl rfl rfl hU₀_ge2 hU₀U hT₁_ge1 hT₁_U₀ hK_U₀ hM1 hMU

/-! ### Part 3: Main theorem for both `moebius` and `liouville` -/

lemma abs_liouville_le_one (n : ℕ) : |(ArithmeticFunction.liouville n : ℝ)| ≤ 1 := by
  by_cases hn : n = 0
  · simp [hn]
  · simp [ArithmeticFunction.liouville_apply, hn]

lemma gou_reciprocal_ratios_chowla_main
    (η ω θ ν A B : ℝ) (hη : 0 < η) (hηu : η ≤ 1 / 16) (hω : 0 < ω) (hωu : ω ≤ 1 / 2)
    (hθ : 0 < θ) (hν : 0 < ν) (hA : 0 ≤ A) (hB : 0 ≤ B) (h2ηω : 2 * η < ω)
    (hzero_ex : ∃ δ : ℝ, 0 < δ ∧ ∀ z : ℂ, 1 / 2 + η - δ ≤ z.re → z ≠ 1 → riemannZeta z ≠ 0)
    (hR : RatiosHyp η ω θ ν A B)
    (c : ArithmeticFunction ℤ)
    (hc : c ∈ ({ArithmeticFunction.moebius, ArithmeticFunction.liouville} : Set (ArithmeticFunction ℤ))) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ h : ℕ, 0 < h → ∃ C : ℝ, 0 < C ∧ ∀ X : ℝ, 2 ≤ X →
      |(∑ n ∈ Finset.Icc 1 ⌊X⌋₊, (c n : ℝ) * (c (n + h) : ℝ))| ≤ C * X ^ (1 - κ) := by
  obtain ⟨δ_z, hδz, hzero⟩ := hzero_ex
  obtain ⟨γ, κ, hγ, hκ0, hκγ, hκ1, hlarge⟩ :=
    dyadic_trunc_corr_bound_largeX hη hηu hω hωu hθ hν hA hB h2ηω hδz hzero hR
  refine ⟨κ, hκ0, fun h hh => ?_⟩
  obtain ⟨C_big, X₀, hCbig, hX₀_16, hX₀_h, hbound⟩ := hlarge h hh
  have hc_abs : ∀ n : ℕ, |(c n : ℝ)| ≤ 1 := by
    intro n
    rcases hc with rfl | rfl
    · exact_mod_cast abs_moebius_le_one n
    · exact abs_liouville_le_one n
  have hf1 : |(c 1 : ℝ) * (c (1 + h) : ℝ)| ≤ 1 := by
    rw [abs_mul]
    calc
      |(c 1 : ℝ)| * |(c (1 + h) : ℝ)| ≤ 1 * 1 := mul_le_mul (hc_abs 1) (hc_abs (1 + h)) (abs_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  let C_dyad : ℝ := C_big + 20 + 2 * X₀
  have hCdyad_pos : 0 < C_dyad := by dsimp [C_dyad]; linarith
  have hdyad : ∀ Y : ℝ, 1 ≤ Y →
      |∑ n ∈ Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊, (c n : ℝ) * (c (n + h) : ℝ)| ≤ C_dyad * Y ^ (1 - κ) := by
    intro Y hY1
    by_cases hYX₀ : X₀ ≤ Y
    · rcases hc with rfl | rfl
      · -- Case `c = moebius`: `K = 1`
        have hK1 : (1 : ℝ) ≤ Y ^ γ := Real.one_le_rpow hY1 hγ.le
        have hb := hbound Y hYX₀ 1 le_rfl (by simpa using hK1)
        have hsum_eq : ∑ n ∈ Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊,
              (ArithmeticFunction.moebius n : ℝ) * (ArithmeticFunction.moebius (n + h) : ℝ) =
            ∑ n ∈ Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊,
              (truncLiouville 1 n : ℝ) * (truncLiouville 1 (n + h) : ℝ) := by
          refine Finset.sum_congr rfl fun n _ => ?_
          rw [truncLiouville_one, truncLiouville_one]
        rw [hsum_eq]
        have hYpow_nn : 0 ≤ Y ^ (1 - κ) := by positivity
        dsimp [C_dyad]
        nlinarith
      · -- Case `c = liouville`: `K = ⌊Y ^ γ⌋₊` + `liouville_trunc_dyadic_tail`
        let K : ℕ := ⌊Y ^ γ⌋₊
        have hYγ1 : 1 ≤ Y ^ γ := Real.one_le_rpow hY1 hγ.le
        have hK1 : 1 ≤ K := (Nat.le_floor_iff (by linarith)).mpr (by norm_num; linarith)
        have hKY : (K : ℝ) ≤ Y ^ γ := Nat.floor_le (by linarith)
        have hKhalf : Y ^ γ / 2 ≤ (K : ℝ) := half_le_nat_floor hYγ1
        have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 0 < K)
        have hb := hbound Y hYX₀ K hK1 hKY
        have htail := liouville_trunc_dyadic_tail (K := K) (h := h) hK1 hY1
        have htail_bd : 2 * (4 * Y + (h : ℝ)) / (K : ℝ) ≤ 20 * Y ^ (1 - κ) := by
          have hhY : (h : ℝ) ≤ Y := by linarith
          have hnum : 2 * (4 * Y + (h : ℝ)) ≤ 10 * Y := by linarith
          have hdiv1 : 2 * (4 * Y + (h : ℝ)) / (K : ℝ) ≤ (10 * Y) / (Y ^ γ / 2) :=
            div_le_div₀ (by positivity) hnum (by positivity) hKhalf
          have heq : (10 * Y) / (Y ^ γ / 2) = 20 * Y ^ (1 - γ) := by
            rw [Real.rpow_sub (by linarith : 0 < Y), Real.rpow_one]
            field_simp [show Y ^ γ ≠ 0 by positivity]
            ring
          have hpow : Y ^ (1 - γ) ≤ Y ^ (1 - κ) := rpow_le_of_exp_le hY1 (by linarith)
          linarith
        have htri : |∑ n ∈ Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊,
              (ArithmeticFunction.liouville n : ℝ) * (ArithmeticFunction.liouville (n + h) : ℝ)| ≤
            |(∑ n ∈ Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊,
                (ArithmeticFunction.liouville n : ℝ) * (ArithmeticFunction.liouville (n + h) : ℝ)) -
              (∑ n ∈ Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊,
                (truncLiouville K n : ℝ) * (truncLiouville K (n + h) : ℝ))| +
            |∑ n ∈ Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊,
              (truncLiouville K n : ℝ) * (truncLiouville K (n + h) : ℝ)| := by
          have h1 := abs_sub_le
            (∑ n ∈ Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊,
              (ArithmeticFunction.liouville n : ℝ) * (ArithmeticFunction.liouville (n + h) : ℝ))
            (∑ n ∈ Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊,
              (truncLiouville K n : ℝ) * (truncLiouville K (n + h) : ℝ)) 0
          simp only [sub_zero] at h1
          exact h1
        have hYpow_nn : 0 ≤ Y ^ (1 - κ) := by positivity
        dsimp [C_dyad]
        nlinarith
    · -- Small `1 ≤ Y < X₀`: trivial bound `≤ 2 * X₀ * Y ^ (1 - κ)`
      have hYlt : Y < X₀ := lt_of_not_ge hYX₀
      have htriv : |∑ n ∈ Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊, (c n : ℝ) * (c (n + h) : ℝ)| ≤
          ((Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊).card : ℝ) := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        calc
          ∑ n ∈ Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊, |(c n : ℝ) * (c (n + h) : ℝ)|
            ≤ ∑ _n ∈ Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊, (1 : ℝ) := by
              refine Finset.sum_le_sum fun n _ => ?_
              rw [abs_mul]
              calc
                |(c n : ℝ)| * |(c (n + h) : ℝ)| ≤ 1 * 1 :=
                  mul_le_mul (hc_abs n) (hc_abs (n + h)) (abs_nonneg _) zero_le_one
                _ = 1 := one_mul 1
          _ = ((Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊).card : ℝ) := by simp
      have hcard : ((Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊).card : ℝ) ≤ 2 * X₀ := by
        have hc1 : (Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊).card ≤ ⌊2 * Y⌋₊ := by
          rw [Nat.card_Ioc]; omega
        have hc2 : ((Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊).card : ℝ) ≤ (⌊2 * Y⌋₊ : ℝ) := by exact_mod_cast hc1
        have hc3 : (⌊2 * Y⌋₊ : ℝ) ≤ 2 * Y := Nat.floor_le (by linarith)
        linarith
      have hYpow1 : 1 ≤ Y ^ (1 - κ) := Real.one_le_rpow hY1 (by linarith)
      dsimp [C_dyad]
      nlinarith
  exact dyadic_sum_bound hκ0 hκ1 hCdyad_pos hf1 hdyad

end

end GouChowla
