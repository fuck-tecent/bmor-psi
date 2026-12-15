import Conjectures.Goldbach.Bfi1986WellFactorable4over7AndShiftedConvolution.WattProdBlock

/-!
# Smooth-Product Watt Sieve: Five Range 2 `R`-Summations (`Cases 2.1–2.5`)

This module proves all five Range 2 `R`-summations (`range2_case21_sum`, `range2_case22_sum`,
`range2_case23_sum`, `range2_case24_sum`, `range2_case25_sum`) together with the unified
`range2_single_f1_R_sum` that sums `Cases 2.1–2.5` over `R ≥ 1` and `(h₁, h₂, w, ν, ν₁)`
for fixed `(T₀, α_R, F₂, M₂, c₀, A₀, σ)`.
-/

noncomputable section

open scoped BigOperators Classical ComplexConjugate FourierTransform Topology
open Filter MeasureTheory Set Real
open Goldbach.Dyadic2k.HighModulus

namespace Bfi47Spec.Watt

/-! ### 1. Cases 2.1–2.4 `R`-Summations -/

/-- **Case 2.1 (`l = 0`)**: `R`-summation of `(T₀ / R) * (1 + α_R * R)^(-5/2) * ∑ f₂, ∑ m₂, gcd(R, A₀ f₂ m₂)`. -/
theorem range2_case21_sum {T₀ α_R F₂ M₂ : ℝ} {A₀ : ℕ}
    (hT₀ : 0 < T₀) (hα : 0 < α_R) (hF₂ : 0 < F₂) (hM₂ : 0 < M₂) (hA₀ : 1 ≤ A₀)
    {η C_τ : ℝ} (hη : 0 < η) (hC_τ : 0 < C_τ)
    (hτ : ∀ n : ℕ, 1 ≤ n → (n.divisors.card : ℝ) ≤ C_τ * (n : ℝ) ^ η) :
    let f : ℕ → ℝ := fun R =>
      if R = 0 then 0 else
        (T₀ / (R : ℝ)) * (1 + α_R * (R : ℝ)) ^ (-(5 / 2 : ℝ)) *
          ∑ f₂ ∈ Finset.Icc 1 ⌊2 * F₂⌋₊, ∑ m₂ ∈ Finset.Icc 1 ⌊2 * M₂⌋₊,
            (Nat.gcd R (A₀ * f₂ * m₂) : ℝ)
    Summable f ∧
      (∑' R : ℕ, f R) ≤
        4 * C_τ * (4 * (A₀ : ℝ) * F₂ * M₂) ^ η * (3 + Real.log (max 1 α_R⁻¹)) * T₀ * F₂ * M₂ := by
  intro f
  have hper (f₂ m₂ : ℕ) (hf₂ : f₂ ∈ Finset.Icc 1 ⌊2 * F₂⌋₊) (hm₂ : m₂ ∈ Finset.Icc 1 ⌊2 * M₂⌋₊) :
      Summable (fun R : ℕ => if R = 0 then (0 : ℝ) else
        (Nat.gcd R (A₀ * f₂ * m₂) : ℝ) / (R : ℝ) * (1 + α_R * (R : ℝ)) ^ (-(5 / 2 : ℝ))) ∧
      (∑' R : ℕ, if R = 0 then (0 : ℝ) else
        (Nat.gcd R (A₀ * f₂ * m₂) : ℝ) / (R : ℝ) * (1 + α_R * (R : ℝ)) ^ (-(5 / 2 : ℝ))) ≤
        C_τ * (4 * (A₀ : ℝ) * F₂ * M₂) ^ η * (3 + Real.log (max 1 α_R⁻¹)) := by
    have hf₂_pos : 1 ≤ f₂ := (Finset.mem_Icc.mp hf₂).1
    have hm₂_pos : 1 ≤ m₂ := (Finset.mem_Icc.mp hm₂).1
    have hprod_pos : 1 ≤ A₀ * f₂ * m₂ := Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)
    have hsumm : Summable (fun R : ℕ => if R = 0 then (0 : ℝ) else
        (Nat.gcd R (A₀ * f₂ * m₂) : ℝ) / (R : ℝ) * (1 + α_R * (R : ℝ)) ^ (-(5 / 2 : ℝ))) := by
      have hs := Real.summable_nat_rpow_inv.mpr (show (1 : ℝ) < 5 / 2 by norm_num)
      refine Summable.of_nonneg_of_le (fun R => by split_ifs <;> positivity) (fun R => ?_)
        (hs.mul_left ((A₀ * f₂ * m₂ : ℝ) * α_R ^ (-(5 / 2 : ℝ))))
      split_ifs with hR
      · positivity
      · have hR_pos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hR
        have hgcd : (Nat.gcd R (A₀ * f₂ * m₂) : ℝ) / (R : ℝ) ≤ (A₀ * f₂ * m₂ : ℝ) := by
          have h1 : (Nat.gcd R (A₀ * f₂ * m₂) : ℝ) ≤ ((A₀ * f₂ * m₂ : ℕ) : ℝ) :=
            by exact_mod_cast Nat.gcd_le_right R (by omega)
          have hR1 : (1 : ℝ) ≤ (R : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hR
          rw [div_le_iff₀ hR_pos]; push_cast at h1; nlinarith
        have hdec : (1 + α_R * (R : ℝ)) ^ (-(5 / 2 : ℝ)) ≤ α_R ^ (-(5 / 2 : ℝ)) * ((R : ℝ) ^ (5 / 2 : ℝ))⁻¹ := by
          rw [Real.rpow_neg (by positivity), Real.rpow_neg hα.le, ← mul_inv, ← Real.mul_rpow hα.le hR_pos.le]
          exact inv_anti₀ (Real.rpow_pos_of_pos (by positivity) (5 / 2))
            (Real.rpow_le_rpow (by positivity) (by linarith) (by norm_num))
        calc (Nat.gcd R (A₀ * f₂ * m₂) : ℝ) / (R : ℝ) * (1 + α_R * (R : ℝ)) ^ (-(5 / 2 : ℝ))
            ≤ (A₀ * f₂ * m₂ : ℝ) * (α_R ^ (-(5 / 2 : ℝ)) * ((R : ℝ) ^ (5 / 2 : ℝ))⁻¹) := by gcongr
          _ = (A₀ * f₂ * m₂ : ℝ) * α_R ^ (-(5 / 2 : ℝ)) * ((R : ℝ) ^ (5 / 2 : ℝ))⁻¹ := by ring
    refine ⟨hsumm, (tsum_gcd_div_rpow_le hprod_pos hα).trans ?_⟩
    have hdiv := hτ (A₀ * f₂ * m₂) hprod_pos
    have hf₂_le : (f₂ : ℝ) ≤ 2 * F₂ := (Nat.le_floor_iff (by positivity)).mp (Finset.mem_Icc.mp hf₂).2
    have hm₂_le : (m₂ : ℝ) ≤ 2 * M₂ := (Nat.le_floor_iff (by positivity)).mp (Finset.mem_Icc.mp hm₂).2
    have hprod_le : ((A₀ * f₂ * m₂ : ℕ) : ℝ) ≤ 4 * (A₀ : ℝ) * F₂ * M₂ := by
      push_cast
      calc (A₀ : ℝ) * (f₂ : ℝ) * (m₂ : ℝ) ≤ (A₀ : ℝ) * (2 * F₂) * (2 * M₂) := by gcongr
        _ = 4 * (A₀ : ℝ) * F₂ * M₂ := by ring
    have hpow := Real.rpow_le_rpow (by positivity) hprod_le hη.le
    have hlog_nn : 0 ≤ 3 + Real.log (max 1 α_R⁻¹) := by linarith [Real.log_nonneg (le_max_left (1 : ℝ) α_R⁻¹)]
    calc ((A₀ * f₂ * m₂).divisors.card : ℝ) * (3 + Real.log (max 1 α_R⁻¹))
        ≤ (C_τ * (4 * (A₀ : ℝ) * F₂ * M₂) ^ η) * (3 + Real.log (max 1 α_R⁻¹)) :=
          mul_le_mul_of_nonneg_right (hdiv.trans (mul_le_mul_of_nonneg_left hpow hC_τ.le)) hlog_nn
      _ = C_τ * (4 * (A₀ : ℝ) * F₂ * M₂) ^ η * (3 + Real.log (max 1 α_R⁻¹)) := by ring
  have hfeq (R : ℕ) :
      f R = T₀ * ∑ f₂ ∈ Finset.Icc 1 ⌊2 * F₂⌋₊, ∑ m₂ ∈ Finset.Icc 1 ⌊2 * M₂⌋₊,
        if R = 0 then (0 : ℝ) else
          (Nat.gcd R (A₀ * f₂ * m₂) : ℝ) / (R : ℝ) * (1 + α_R * (R : ℝ)) ^ (-(5 / 2 : ℝ)) := by
    unfold f; split_ifs with hR
    · simp
    · rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun f₂ _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun m₂ _ => by ring
  have hs_sum : Summable (fun R : ℕ => ∑ f₂ ∈ Finset.Icc 1 ⌊2 * F₂⌋₊, ∑ m₂ ∈ Finset.Icc 1 ⌊2 * M₂⌋₊,
      if R = 0 then (0 : ℝ) else (Nat.gcd R (A₀ * f₂ * m₂) : ℝ) / (R : ℝ) * (1 + α_R * (R : ℝ)) ^ (-(5 / 2 : ℝ))) :=
    summable_sum fun f₂ hf₂ => summable_sum fun m₂ hm₂ => (hper f₂ m₂ hf₂ hm₂).1
  have hf_summ : Summable f := (hs_sum.mul_left T₀).congr fun R => (hfeq R).symm
  refine ⟨hf_summ, ?_⟩
  rw [tsum_congr hfeq, tsum_mul_left,
    Summable.tsum_finsetSum fun f₂ hf₂ => summable_sum fun m₂ hm₂ => (hper f₂ m₂ hf₂ hm₂).1]
  have hle_sum :
      (∑ f₂ ∈ Finset.Icc 1 ⌊2 * F₂⌋₊, ∑' R : ℕ, ∑ m₂ ∈ Finset.Icc 1 ⌊2 * M₂⌋₊,
        if R = 0 then (0 : ℝ) else (Nat.gcd R (A₀ * f₂ * m₂) : ℝ) / (R : ℝ) * (1 + α_R * (R : ℝ)) ^ (-(5 / 2 : ℝ))) ≤
        4 * F₂ * M₂ * (C_τ * (4 * (A₀ : ℝ) * F₂ * M₂) ^ η * (3 + Real.log (max 1 α_R⁻¹))) := by
    calc (∑ f₂ ∈ Finset.Icc 1 ⌊2 * F₂⌋₊, ∑' R : ℕ, ∑ m₂ ∈ Finset.Icc 1 ⌊2 * M₂⌋₊, _)
        = ∑ f₂ ∈ Finset.Icc 1 ⌊2 * F₂⌋₊, ∑ m₂ ∈ Finset.Icc 1 ⌊2 * M₂⌋₊,
            ∑' R : ℕ, if R = 0 then (0 : ℝ) else
              (Nat.gcd R (A₀ * f₂ * m₂) : ℝ) / (R : ℝ) * (1 + α_R * (R : ℝ)) ^ (-(5 / 2 : ℝ)) :=
          Finset.sum_congr rfl fun f₂ hf₂ => Summable.tsum_finsetSum fun m₂ hm₂ => (hper f₂ m₂ hf₂ hm₂).1
      _ ≤ ∑ _f₂ ∈ Finset.Icc 1 ⌊2 * F₂⌋₊, ∑ _m₂ ∈ Finset.Icc 1 ⌊2 * M₂⌋₊,
            (C_τ * (4 * (A₀ : ℝ) * F₂ * M₂) ^ η * (3 + Real.log (max 1 α_R⁻¹))) :=
          Finset.sum_le_sum fun f₂ hf₂ => Finset.sum_le_sum fun m₂ hm₂ => (hper f₂ m₂ hf₂ hm₂).2
      _ = (⌊2 * F₂⌋₊ : ℝ) * (⌊2 * M₂⌋₊ : ℝ) *
            (C_τ * (4 * (A₀ : ℝ) * F₂ * M₂) ^ η * (3 + Real.log (max 1 α_R⁻¹))) := by
          simp only [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
          rw [show ⌊2 * F₂⌋₊ + 1 - 1 = ⌊2 * F₂⌋₊ by omega, show ⌊2 * M₂⌋₊ + 1 - 1 = ⌊2 * M₂⌋₊ by omega]; ring
      _ ≤ (2 * F₂) * (2 * M₂) * (C_τ * (4 * (A₀ : ℝ) * F₂ * M₂) ^ η * (3 + Real.log (max 1 α_R⁻¹))) := by
          have h1 : (⌊2 * F₂⌋₊ : ℝ) ≤ 2 * F₂ := Nat.floor_le (by positivity)
          have h2 : (⌊2 * M₂⌋₊ : ℝ) ≤ 2 * M₂ := Nat.floor_le (by positivity)
          have hlog_nn : 0 ≤ 3 + Real.log (max 1 α_R⁻¹) := by linarith [Real.log_nonneg (le_max_left (1 : ℝ) α_R⁻¹)]
          gcongr
      _ = 4 * F₂ * M₂ * (C_τ * (4 * (A₀ : ℝ) * F₂ * M₂) ^ η * (3 + Real.log (max 1 α_R⁻¹))) := by ring
  calc T₀ * _ ≤ T₀ * (4 * F₂ * M₂ * (C_τ * (4 * (A₀ : ℝ) * F₂ * M₂) ^ η * (3 + Real.log (max 1 α_R⁻¹)))) :=
        mul_le_mul_of_nonneg_left hle_sum hT₀.le
    _ = 4 * C_τ * (4 * (A₀ : ℝ) * F₂ * M₂) ^ η * (3 + Real.log (max 1 α_R⁻¹)) * T₀ * F₂ * M₂ := by ring

/-- **Case 2.2 (`l ≠ 0`, `r₂ = 0`)**: `R`-summation with exact cancellation of `T₀` and `R`. -/
theorem range2_case22_sum {T₀ α_R F₂ M₂ : ℝ} {A₀ : ℕ}
    (hT₀ : 0 < T₀) (hα : 0 < α_R) (hF₂ : 0 < F₂) (hM₂ : 0 < M₂) (hA₀ : 1 ≤ A₀)
    {η C_τ : ℝ} (hη : 0 < η) (hC_τ : 0 < C_τ)
    (hτ : ∀ n : ℕ, 1 ≤ n → (n.divisors.card : ℝ) ≤ C_τ * (n : ℝ) ^ η) :
    let f : ℕ → ℝ := fun R =>
      if R = 0 then 0 else
        (T₀ / (R : ℝ)) * (1 + α_R * (R : ℝ)) ^ (-(5 / 2 : ℝ)) *
          ∑' l : ℤ, if l = 0 then (0 : ℝ) else
            (1 + (T₀ / (R : ℝ)) * |(l : ℝ)|) ^ (-(3 / 2 : ℝ)) *
              ∑ f₂ ∈ Finset.Icc 1 ⌊2 * F₂⌋₊, if R ∣ A₀ * f₂ then 2 * M₂ * (Nat.gcd R l.natAbs : ℝ) else 0
    Summable f ∧
      (∑' R : ℕ, f R) ≤ 528 * C_τ ^ 2 * (2 * (A₀ : ℝ) * F₂) ^ (2 * η) * F₂ * M₂ := by
  intro f
  have hper_R (R : ℕ) :
      f R ≤ ∑ f₂ ∈ Finset.Icc 1 ⌊2 * F₂⌋₊,
        if R ≠ 0 ∧ R ∣ A₀ * f₂ then 264 * M₂ * (R.divisors.card : ℝ) else 0 := by
    unfold f
    by_cases hR : R = 0
    · simp [hR]
    · rw [ite_eq_right hR]
      have hR_pos : 0 < R := Nat.pos_of_ne_zero hR
      have hR_R : (0 : ℝ) < (R : ℝ) := by exact_mod_cast hR_pos
      have hA_pos : 0 < T₀ / (R : ℝ) := div_pos hT₀ hR_R
      have hdec1 : (1 + α_R * (R : ℝ)) ^ (-(5 / 2 : ℝ)) ≤ 1 := by
        rw [Real.rpow_neg (by positivity)]
        exact inv_le_one_of_one_le₀ (Real.one_le_rpow (by linarith [mul_pos hα hR_R]) (by norm_num))
      have hl_term (f₂ : ℕ) :
          Summable (fun l : ℤ => if l = 0 then (0 : ℝ) else
            (1 + (T₀ / (R : ℝ)) * |(l : ℝ)|) ^ (-(3 / 2 : ℝ)) *
              (if R ∣ A₀ * f₂ then 2 * M₂ * (Nat.gcd R l.natAbs : ℝ) else 0)) := by
        refine Summable.of_nonneg_of_le (fun l => by split_ifs <;> positivity) (fun l => ?_)
          ((summable_inv_one_add_rpow32 hA_pos).mul_right (2 * M₂ * (R : ℝ)))
        by_cases hl : l = 0
        · rw [ite_eq_left hl]; positivity
        · rw [ite_eq_right hl]
          by_cases hdvd : R ∣ A₀ * f₂
          · rw [ite_eq_left hdvd]
            have hg : (Nat.gcd R l.natAbs : ℝ) ≤ (R : ℝ) := by exact_mod_cast Nat.gcd_le_left l.natAbs hR_pos
            gcongr
          · rw [ite_eq_right hdvd, mul_zero]; positivity
      have hswap_l :
          (∑' l : ℤ, if l = 0 then (0 : ℝ) else
            (1 + (T₀ / (R : ℝ)) * |(l : ℝ)|) ^ (-(3 / 2 : ℝ)) *
              ∑ f₂ ∈ Finset.Icc 1 ⌊2 * F₂⌋₊, if R ∣ A₀ * f₂ then 2 * M₂ * (Nat.gcd R l.natAbs : ℝ) else 0) =
          ∑ f₂ ∈ Finset.Icc 1 ⌊2 * F₂⌋₊,
            if R ∣ A₀ * f₂ then
              (2 * M₂) * ∑' l : ℤ, if l = 0 then (0 : ℝ) else
                (Nat.gcd R l.natAbs : ℝ) * (1 + (T₀ / (R : ℝ)) * |(l : ℝ)|) ^ (-(3 / 2 : ℝ))
            else 0 := by
        have hcongr : (fun l : ℤ => if l = 0 then (0 : ℝ) else
            (1 + (T₀ / (R : ℝ)) * |(l : ℝ)|) ^ (-(3 / 2 : ℝ)) *
              ∑ f₂ ∈ Finset.Icc 1 ⌊2 * F₂⌋₊, if R ∣ A₀ * f₂ then 2 * M₂ * (Nat.gcd R l.natAbs : ℝ) else 0) =
            fun l : ℤ => ∑ f₂ ∈ Finset.Icc 1 ⌊2 * F₂⌋₊,
              if l = 0 then (0 : ℝ) else
                (1 + (T₀ / (R : ℝ)) * |(l : ℝ)|) ^ (-(3 / 2 : ℝ)) *
                  (if R ∣ A₀ * f₂ then 2 * M₂ * (Nat.gcd R l.natAbs : ℝ) else 0) := by
          funext l; by_cases hl : l = 0
          · simp [hl]
          · simp only [ite_eq_right hl, Finset.mul_sum]
        rw [hcongr, Summable.tsum_finsetSum fun f₂ _ => hl_term f₂]
        refine Finset.sum_congr rfl fun f₂ _ => ?_
        by_cases hdvd : R ∣ A₀ * f₂
        · rw [ite_eq_left hdvd, ← tsum_mul_left]
          refine tsum_congr fun l => by
            by_cases hl : l = 0
            · simp [hl]
            · simp only [ite_eq_right hl, ite_eq_left hdvd]; ring
        · rw [ite_eq_right hdvd]
          exact (tsum_congr fun l => by split_ifs <;> simp).trans tsum_zero
      rw [hswap_l]
      have htsum_nn : 0 ≤ ∑ f₂ ∈ Finset.Icc 1 ⌊2 * F₂⌋₊,
          if R ∣ A₀ * f₂ then (2 * M₂) * ∑' l : ℤ, if l = 0 then (0 : ℝ) else
            (Nat.gcd R l.natAbs : ℝ) * (1 + (T₀ / (R : ℝ)) * |(l : ℝ)|) ^ (-(3 / 2 : ℝ)) else 0 :=
        Finset.sum_nonneg fun f₂ _ => by split_ifs <;> [exact mul_nonneg (by positivity) (tsum_nonneg fun l => by split_ifs <;> positivity); exact le_rfl]
      have hstep1 : (T₀ / (R : ℝ)) * (1 + α_R * (R : ℝ)) ^ (-(5 / 2 : ℝ)) * _ ≤ (T₀ / (R : ℝ)) * _ :=
        mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hA_pos.le hdec1) htsum_nn
      refine hstep1.trans ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun f₂ _ => ?_
      by_cases hdvd : R ∣ A₀ * f₂
      · rw [ite_eq_left hdvd, ite_eq_left ⟨hR, hdvd⟩]
        have hgcd := tsum_gcd_mul_rpow_ne_zero (R := R) (A := T₀ / (R : ℝ)) hR_pos hA_pos
        calc (T₀ / (R : ℝ)) * ((2 * M₂) * ∑' l : ℤ, _)
            ≤ (T₀ / (R : ℝ)) * ((2 * M₂) * ((R.divisors.card : ℝ) * (132 / (T₀ / (R : ℝ))))) := by gcongr
          _ = 264 * M₂ * (R.divisors.card : ℝ) := by field_simp [hT₀.ne', hR_R.ne']; ring
      · rw [ite_eq_right hdvd, ite_eq_right (fun h => hdvd h.2), mul_zero]
  have hdom_per (f₂ : ℕ) (hf₂ : f₂ ∈ Finset.Icc 1 ⌊2 * F₂⌋₊) :
      Summable (fun R : ℕ => if R ≠ 0 ∧ R ∣ A₀ * f₂ then 264 * M₂ * (R.divisors.card : ℝ) else 0) ∧
      (∑' R : ℕ, if R ≠ 0 ∧ R ∣ A₀ * f₂ then 264 * M₂ * (R.divisors.card : ℝ) else 0) ≤
        264 * C_τ ^ 2 * (2 * (A₀ : ℝ) * F₂) ^ (2 * η) * M₂ := by
    have hf₂_pos : 1 ≤ f₂ := (Finset.mem_Icc.mp hf₂).1
    have hAf_pos : 0 < A₀ * f₂ := Nat.mul_pos (by omega) (by omega)
    have hsupp : ∀ R ∉ (A₀ * f₂).divisors,
        (if R ≠ 0 ∧ R ∣ A₀ * f₂ then 264 * M₂ * (R.divisors.card : ℝ) else 0) = 0 := fun R hR =>
      ite_eq_right fun ⟨_, hd⟩ => hR (Nat.mem_divisors.mpr ⟨hd, hAf_pos.ne'⟩)
    refine ⟨summable_of_ne_finset_zero hsupp, ?_⟩
    rw [tsum_eq_sum hsupp]
    have hAf_le : ((A₀ * f₂ : ℕ) : ℝ) ≤ 2 * (A₀ : ℝ) * F₂ := by
      have h1 : (f₂ : ℝ) ≤ 2 * F₂ := (Nat.le_floor_iff (by positivity)).mp (Finset.mem_Icc.mp hf₂).2
      push_cast; nlinarith
    have hcard_Af : ((A₀ * f₂).divisors.card : ℝ) ≤ C_τ * (2 * (A₀ : ℝ) * F₂) ^ η :=
      (hτ _ hAf_pos).trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hAf_le hη.le) hC_τ.le)
    have hper_d (R : ℕ) (hR : R ∈ (A₀ * f₂).divisors) :
        (if R ≠ 0 ∧ R ∣ A₀ * f₂ then 264 * M₂ * (R.divisors.card : ℝ) else 0) ≤
          264 * M₂ * (C_τ * (2 * (A₀ : ℝ) * F₂) ^ η) := by
      have hR_pos : 0 < R := Nat.pos_of_mem_divisors hR
      have hR_le : (R : ℝ) ≤ 2 * (A₀ : ℝ) * F₂ :=
        (show (R : ℝ) ≤ ((A₀ * f₂ : ℕ) : ℝ) by exact_mod_cast Nat.le_of_dvd hAf_pos (Nat.mem_divisors.mp hR).1).trans hAf_le
      have hdivR : (R.divisors.card : ℝ) ≤ C_τ * (2 * (A₀ : ℝ) * F₂) ^ η :=
        (hτ R hR_pos).trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hR_le hη.le) hC_τ.le)
      split_ifs <;> [gcongr; positivity]
    calc (∑ R ∈ (A₀ * f₂).divisors, _)
        ≤ ∑ _R ∈ (A₀ * f₂).divisors, (264 * M₂ * (C_τ * (2 * (A₀ : ℝ) * F₂) ^ η)) := Finset.sum_le_sum hper_d
      _ = ((A₀ * f₂).divisors.card : ℝ) * (264 * M₂ * (C_τ * (2 * (A₀ : ℝ) * F₂) ^ η)) := by simp
      _ ≤ (C_τ * (2 * (A₀ : ℝ) * F₂) ^ η) * (264 * M₂ * (C_τ * (2 * (A₀ : ℝ) * F₂) ^ η)) := by gcongr
      _ = 264 * C_τ ^ 2 * ((2 * (A₀ : ℝ) * F₂) ^ η * (2 * (A₀ : ℝ) * F₂) ^ η) * M₂ := by ring
      _ = 264 * C_τ ^ 2 * (2 * (A₀ : ℝ) * F₂) ^ (2 * η) * M₂ := by
          rw [← Real.rpow_add (by positivity), show η + η = 2 * η by ring]
  have hdom_sum : Summable (fun R : ℕ => ∑ f₂ ∈ Finset.Icc 1 ⌊2 * F₂⌋₊,
      if R ≠ 0 ∧ R ∣ A₀ * f₂ then 264 * M₂ * (R.divisors.card : ℝ) else 0) :=
    summable_sum fun f₂ hf₂ => (hdom_per f₂ hf₂).1
  have hf_nn (R : ℕ) : 0 ≤ f R := by
    unfold f; split_ifs
    · exact le_rfl
    · exact mul_nonneg (by positivity) (tsum_nonneg fun l => by
        split_ifs
        · exact le_rfl
        · exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity))
  have hf_summ : Summable f := Summable.of_nonneg_of_le hf_nn hper_R hdom_sum
  refine ⟨hf_summ, (hf_summ.tsum_le_tsum hper_R hdom_sum).trans ?_⟩
  rw [Summable.tsum_finsetSum fun f₂ hf₂ => (hdom_per f₂ hf₂).1]
  calc (∑ f₂ ∈ Finset.Icc 1 ⌊2 * F₂⌋₊, _)
      ≤ ∑ _f₂ ∈ Finset.Icc 1 ⌊2 * F₂⌋₊, (264 * C_τ ^ 2 * (2 * (A₀ : ℝ) * F₂) ^ (2 * η) * M₂) :=
        Finset.sum_le_sum fun f₂ hf₂ => (hdom_per f₂ hf₂).2
    _ = (⌊2 * F₂⌋₊ : ℝ) * (264 * C_τ ^ 2 * (2 * (A₀ : ℝ) * F₂) ^ (2 * η) * M₂) := by
        simp only [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
        rw [show ⌊2 * F₂⌋₊ + 1 - 1 = ⌊2 * F₂⌋₊ by omega]
    _ ≤ (2 * F₂) * (264 * C_τ ^ 2 * (2 * (A₀ : ℝ) * F₂) ^ (2 * η) * M₂) := by
        have h1 : (⌊2 * F₂⌋₊ : ℝ) ≤ 2 * F₂ := Nat.floor_le (by positivity)
        gcongr
    _ = 528 * C_τ ^ 2 * (2 * (A₀ : ℝ) * F₂) ^ (2 * η) * F₂ * M₂ := by ring

/-- **Case 2.3 (`l ≠ 0`, `r₂ ≠ 0`, `k_f = 0`)**: exact cancellation of `T₀`, `M₂`, `R`, `h_l`, `w`, and `ν`. -/
theorem range2_case23_sum {T₀ α_R F₂ M₂ : ℝ} {h₁ h₂ w ν : ℕ}
    (hT₀ : 0 < T₀) (hα : 0 < α_R) (hF₂ : 0 < F₂) (hM₂ : 0 < M₂)
    (hh₁ : 1 ≤ h₁) (hh₂ : 1 ≤ h₂) (hw : w ∣ h₁ * h₂) (hν : 1 ≤ ν) :
    let h := h₁ * h₂
    let h_l := h / w
    let f : ℕ → ℝ := fun R =>
      if R ≠ 0 ∧ h ∣ R ∧ ν ∣ R / h then
        let R' := R / h
        (T₀ / (R : ℝ)) * (1 + α_R * (R : ℝ)) ^ (-(5 / 2 : ℝ)) *
          (576 * (h_l : ℝ) * M₂ * (F₂ / ((h₂ : ℝ) * (ν : ℝ)))) *
            ∑' l : ℤ, if l ≠ 0 ∧ ((h_l : ℕ) : ℤ) ∣ l then
              (1 + (T₀ / (R : ℝ)) * |(l : ℝ)|) ^ (-(3 / 2 : ℝ)) *
                (if ((R' / ν : ℕ) : ℤ) ∣ (l / (h_l : ℤ)) then 8 * (R' : ℝ) / M₂ else 0)
            else 0
      else 0
    Summable f ∧
      (∑' R : ℕ, f R) ≤ 80289792 * F₂ / (α_R * (h₁ : ℝ) * (h₂ : ℝ) ^ 2 * (ν : ℝ)) := by
  intro h h_l f
  have hh_pos : 0 < h := Nat.mul_pos (by omega) (by omega)
  have hw_pos : 0 < w := Nat.pos_of_dvd_of_pos hw hh_pos
  have hhl_pos : 0 < h_l := Nat.div_pos (Nat.le_of_dvd hh_pos hw) hw_pos
  have hwh_eq : w * h_l = h := Nat.mul_div_cancel' hw
  have hν_pos : 0 < ν := by omega
  have hper_R (R : ℕ) :
      f R ≤ if R ≠ 0 ∧ (h * ν) ∣ R then
        (608256 * F₂ / (h₂ : ℝ)) * (1 + α_R * (R : ℝ)) ^ (-(5 / 2 : ℝ))
      else 0 := by
    unfold f
    have hiff : (R ≠ 0 ∧ h ∣ R ∧ ν ∣ R / h) ↔ (R ≠ 0 ∧ (h * ν) ∣ R) := by
      constructor
      · rintro ⟨hR0, ⟨R', rfl⟩, hd2⟩
        rw [Nat.mul_div_right R' hh_pos] at hd2
        rcases hd2 with ⟨R'', rfl⟩; exact ⟨hR0, ⟨R'', by ring⟩⟩
      · rintro ⟨hR0, ⟨R'', rfl⟩⟩
        refine ⟨hR0, ⟨ν * R'', by ring⟩, ?_⟩
        rw [show h * ν * R'' = h * (ν * R'') by ring, Nat.mul_div_right _ hh_pos]; exact dvd_mul_right ν R''
    by_cases hc : R ≠ 0 ∧ h ∣ R ∧ ν ∣ R / h
    · rw [ite_eq_left hc, ite_eq_left (hiff.mp hc)]
      set R' := R / h
      have hR_pos : 0 < R := Nat.pos_of_ne_zero hc.1
      have hR_R : (0 : ℝ) < (R : ℝ) := by exact_mod_cast hR_pos
      have hR'_pos : 0 < R' := Nat.div_pos (Nat.le_of_dvd hR_pos hc.2.1) hh_pos
      have hR''_pos : 0 < R' / ν := Nat.div_pos (Nat.le_of_dvd hR'_pos hc.2.2) hν_pos
      let D : ℕ := h_l * (R' / ν)
      have hD_pos : 0 < D := Nat.mul_pos hhl_pos hR''_pos
      have hDwν : D * (w * ν) = R := by
        calc D * (w * ν) = (w * h_l) * (ν * (R' / ν)) := by unfold D; ring
          _ = h * R' := by rw [hwh_eq, Nat.mul_div_cancel' hc.2.2]
          _ = R := Nat.mul_div_cancel' hc.2.1
      have hl_eq :
          (∑' l : ℤ, if l ≠ 0 ∧ ((h_l : ℕ) : ℤ) ∣ l then
              (1 + (T₀ / (R : ℝ)) * |(l : ℝ)|) ^ (-(3 / 2 : ℝ)) *
                (if ((R' / ν : ℕ) : ℤ) ∣ (l / (h_l : ℤ)) then 8 * (R' : ℝ) / M₂ else 0)
            else 0) =
          (8 * (R' : ℝ) / M₂) * ∑' l'' : ℤ, if l'' = 0 then (0 : ℝ) else
            (1 + (T₀ / ((w * ν : ℕ) : ℝ)) * |(l'' : ℝ)|) ^ (-(3 / 2 : ℝ)) := by
        have hstep1 :
            (∑' l : ℤ, if l ≠ 0 ∧ ((h_l : ℕ) : ℤ) ∣ l then
                (1 + (T₀ / (R : ℝ)) * |(l : ℝ)|) ^ (-(3 / 2 : ℝ)) *
                  (if ((R' / ν : ℕ) : ℤ) ∣ (l / (h_l : ℤ)) then 8 * (R' : ℝ) / M₂ else 0)
              else 0) =
            ∑' l : ℤ, if l ≠ 0 ∧ (D : ℤ) ∣ l then
              (8 * (R' : ℝ) / M₂) * (1 + (T₀ / (R : ℝ)) * |(l : ℝ)|) ^ (-(3 / 2 : ℝ)) else 0 := by
          refine tsum_congr fun l => ?_
          have hD_cast : (D : ℤ) = (h_l : ℤ) * ((R' / ν : ℕ) : ℤ) := by unfold D; exact Nat.cast_mul _ _
          have hdvd_iff : (((h_l : ℕ) : ℤ) ∣ l ∧ ((R' / ν : ℕ) : ℤ) ∣ (l / (h_l : ℤ))) ↔ (D : ℤ) ∣ l := by
            rw [hD_cast]
            constructor
            · rintro ⟨h1, ⟨k, hk⟩⟩
              refine ⟨k, ?_⟩
              have hmul := Int.mul_ediv_cancel' h1
              rw [hk] at hmul; linarith
            · rintro ⟨k, rfl⟩
              have hhl0 : (h_l : ℤ) ≠ 0 := by exact_mod_cast hhl_pos.ne'
              refine ⟨⟨((R' / ν : ℕ) : ℤ) * k, by ring⟩, ?_⟩
              rw [mul_assoc, Int.mul_ediv_cancel_left _ hhl0]
              exact dvd_mul_right _ _
          by_cases h1 : l ≠ 0 ∧ ((h_l : ℕ) : ℤ) ∣ l
          · rw [ite_eq_left h1]
            by_cases h2 : ((R' / ν : ℕ) : ℤ) ∣ (l / (h_l : ℤ))
            · rw [ite_eq_left h2, ite_eq_left ⟨h1.1, hdvd_iff.mp ⟨h1.2, h2⟩⟩]; ring
            · rw [ite_eq_right h2, mul_zero, ite_eq_right fun hc' => h2 (hdvd_iff.mpr hc'.2).2]
          · rw [ite_eq_right h1, ite_eq_right fun hc' => h1 ⟨hc'.1, (hdvd_iff.mpr hc'.2).1⟩]
        rw [hstep1]
        have hstep2 :
            (∑' l : ℤ, if l ≠ 0 ∧ (D : ℤ) ∣ l then
                (8 * (R' : ℝ) / M₂) * (1 + (T₀ / (R : ℝ)) * |(l : ℝ)|) ^ (-(3 / 2 : ℝ)) else 0) =
            ∑' l : ℤ, if l ≠ 0 ∧ (D : ℤ) ∣ l then
              (8 * (R' : ℝ) / M₂) * (1 + (T₀ / ((w * ν : ℕ) : ℝ)) * |((l / (D : ℤ) : ℤ) : ℝ)|) ^ (-(3 / 2 : ℝ)) else 0 := by
          refine tsum_congr fun l => ?_
          by_cases hc' : l ≠ 0 ∧ (D : ℤ) ∣ l
          · rw [ite_eq_left hc', ite_eq_left hc']
            have hl_eq' : (l : ℝ) = (D : ℝ) * ((l / (D : ℤ) : ℤ) : ℝ) := by
              exact_mod_cast (Int.mul_ediv_cancel' hc'.2).symm
            have hR_eq' : (R : ℝ) = (D : ℝ) * ((w * ν : ℕ) : ℝ) := by exact_mod_cast hDwν.symm
            have hfrac : (T₀ / (R : ℝ)) * |(l : ℝ)| = (T₀ / ((w * ν : ℕ) : ℝ)) * |((l / (D : ℤ) : ℤ) : ℝ)| := by
              rw [hl_eq', hR_eq', abs_mul, abs_of_pos (by exact_mod_cast hD_pos : (0 : ℝ) < (D : ℝ))]
              field_simp [(by exact_mod_cast hD_pos : (0 : ℝ) < (D : ℝ)).ne',
                (by exact_mod_cast (Nat.mul_pos hw_pos hν_pos) : (0 : ℝ) < ((w * ν : ℕ) : ℝ)).ne']
            rw [hfrac]
          · rw [ite_eq_right hc', ite_eq_right hc']
        rw [hstep2,
          tsum_int_ne_zero_dvd_eq (f := fun l'' => (8 * (R' : ℝ) / M₂) * (1 + (T₀ / ((w * ν : ℕ) : ℝ)) * |(l'' : ℝ)|) ^ (-(3 / 2 : ℝ))) hD_pos,
          ← tsum_mul_left]
        refine tsum_congr fun l'' => by split_ifs <;> simp
      dsimp only; rw [hl_eq]
      have hl_bd := tsum_rpow_inv_one_add_ne_zero (p := 3 / 2) (η := 0) (A := T₀ / ((w * ν : ℕ) : ℝ))
        (by positivity) le_rfl (by norm_num) (by norm_num)
      simp only [Real.rpow_zero, one_mul, mul_one] at hl_bd
      have hR_eq : (R : ℝ) = (w : ℝ) * (h_l : ℝ) * (R' : ℝ) := by
        have hnat : R = w * h_l * R' := by rw [hwh_eq]; exact (Nat.mul_div_cancel' hc.2.1).symm
        exact_mod_cast hnat
      have hwR : (0 : ℝ) < (w : ℝ) := by exact_mod_cast hw_pos
      have hhlR : (0 : ℝ) < (h_l : ℝ) := by exact_mod_cast hhl_pos
      have hR'R : (0 : ℝ) < (R' : ℝ) := by exact_mod_cast hR'_pos
      have hνR : (0 : ℝ) < (ν : ℝ) := by exact_mod_cast hν_pos
      have hh₂R : (0 : ℝ) < (h₂ : ℝ) := by exact_mod_cast (by omega : 0 < h₂)
      calc (T₀ / (R : ℝ)) * (1 + α_R * (R : ℝ)) ^ (-(5 / 2 : ℝ)) *
            (576 * (h_l : ℝ) * M₂ * (F₂ / ((h₂ : ℝ) * (ν : ℝ)))) *
            ((8 * (R' : ℝ) / M₂) * ∑' l'' : ℤ, _)
          ≤ (T₀ / (R : ℝ)) * (1 + α_R * (R : ℝ)) ^ (-(5 / 2 : ℝ)) *
              (576 * (h_l : ℝ) * M₂ * (F₂ / ((h₂ : ℝ) * (ν : ℝ)))) *
              ((8 * (R' : ℝ) / M₂) * (132 / (T₀ / ((w * ν : ℕ) : ℝ)))) := by gcongr
        _ = (608256 * F₂ / (h₂ : ℝ)) * (1 + α_R * (R : ℝ)) ^ (-(5 / 2 : ℝ)) := by
            rw [hR_eq, Nat.cast_mul]
            field_simp [hT₀.ne', hwR.ne', hhlR.ne', hR'R.ne', hM₂.ne', hh₂R.ne', hνR.ne']; ring
    · rw [ite_eq_right hc, ite_eq_right (mt hiff.mpr hc)]
  have hdom_summ : Summable (fun R : ℕ => if R ≠ 0 ∧ (h * ν) ∣ R then
      (608256 * F₂ / (h₂ : ℝ)) * (1 + α_R * (R : ℝ)) ^ (-(5 / 2 : ℝ)) else 0) := by
    have hs := Real.summable_nat_rpow_inv.mpr (show (1 : ℝ) < 5 / 2 by norm_num)
    refine Summable.of_nonneg_of_le (fun R => by split_ifs <;> positivity) (fun R => ?_)
      (hs.mul_left ((608256 * F₂ / (h₂ : ℝ)) * α_R ^ (-(5 / 2 : ℝ))))
    split_ifs with hc
    · have hR_pos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hc.1
      have hdec : (1 + α_R * (R : ℝ)) ^ (-(5 / 2 : ℝ)) ≤ α_R ^ (-(5 / 2 : ℝ)) * ((R : ℝ) ^ (5 / 2 : ℝ))⁻¹ := by
        rw [Real.rpow_neg (by positivity), Real.rpow_neg hα.le, ← mul_inv, ← Real.mul_rpow hα.le hR_pos.le]
        exact inv_anti₀ (Real.rpow_pos_of_pos (by positivity) (5 / 2))
          (Real.rpow_le_rpow (by positivity) (by linarith) (by norm_num))
      calc (608256 * F₂ / (h₂ : ℝ)) * (1 + α_R * (R : ℝ)) ^ (-(5 / 2 : ℝ))
          ≤ (608256 * F₂ / (h₂ : ℝ)) * (α_R ^ (-(5 / 2 : ℝ)) * ((R : ℝ) ^ (5 / 2 : ℝ))⁻¹) := by gcongr
        _ = (608256 * F₂ / (h₂ : ℝ)) * α_R ^ (-(5 / 2 : ℝ)) * ((R : ℝ) ^ (5 / 2 : ℝ))⁻¹ := by ring
    · positivity
  have hf_nn (R : ℕ) : 0 ≤ f R := by
    unfold f; split_ifs
    · exact mul_nonneg (by positivity) (tsum_nonneg fun l => by split_ifs <;> positivity)
    · exact le_rfl
  have hf_summ : Summable f := Summable.of_nonneg_of_le hf_nn hper_R hdom_summ
  refine ⟨hf_summ, (hf_summ.tsum_le_tsum hper_R hdom_summ).trans ?_⟩
  have hreind :
      (∑' R : ℕ, if R ≠ 0 ∧ (h * ν) ∣ R then
          (608256 * F₂ / (h₂ : ℝ)) * (1 + α_R * (R : ℝ)) ^ (-(5 / 2 : ℝ)) else 0) =
        (608256 * F₂ / (h₂ : ℝ)) * ∑' R'' : ℕ, if R'' = 0 then (0 : ℝ) else
          (1 + (α_R * ((h * ν : ℕ) : ℝ)) * (R'' : ℝ)) ^ (-(5 / 2 : ℝ)) := by
    have hstep :
        (∑' R : ℕ, if R ≠ 0 ∧ (h * ν) ∣ R then
            (608256 * F₂ / (h₂ : ℝ)) * (1 + α_R * (R : ℝ)) ^ (-(5 / 2 : ℝ)) else 0) =
        ∑' R : ℕ, if R ≠ 0 ∧ (h * ν) ∣ R then
          (608256 * F₂ / (h₂ : ℝ)) * (1 + (α_R * ((h * ν : ℕ) : ℝ)) * ((R / (h * ν) : ℕ) : ℝ)) ^ (-(5 / 2 : ℝ)) else 0 := by
      refine tsum_congr fun R => ?_
      by_cases hc : R ≠ 0 ∧ (h * ν) ∣ R
      · rw [ite_eq_left hc, ite_eq_left hc]
        have hReq : (R : ℝ) = ((h * ν : ℕ) : ℝ) * ((R / (h * ν) : ℕ) : ℝ) := by
          exact_mod_cast (Nat.mul_div_cancel' hc.2).symm
        rw [hReq, ← mul_assoc]
      · rw [ite_eq_right hc, ite_eq_right hc]
    rw [hstep,
      tsum_nat_dvd_eq (f := fun R'' => (608256 * F₂ / (h₂ : ℝ)) * (1 + (α_R * ((h * ν : ℕ) : ℝ)) * (R'' : ℝ)) ^ (-(5 / 2 : ℝ)))
        (Nat.mul_pos hh_pos hν_pos),
      ← tsum_mul_left]
    refine tsum_congr fun R'' => by split_ifs <;> simp
  rw [hreind]
  have hdec := tsum_nat_rpow_decay (η := 0) (α := α_R * ((h * ν : ℕ) : ℝ)) le_rfl (by norm_num) (by positivity)
  simp only [Real.rpow_zero, one_mul, mul_one] at hdec
  have hh₁R : (0 : ℝ) < (h₁ : ℝ) := by exact_mod_cast (by omega : 0 < h₁)
  have hh₂R : (0 : ℝ) < (h₂ : ℝ) := by exact_mod_cast (by omega : 0 < h₂)
  have hνR : (0 : ℝ) < (ν : ℝ) := by exact_mod_cast hν_pos
  calc (608256 * F₂ / (h₂ : ℝ)) * ∑' R'' : ℕ, _
      ≤ (608256 * F₂ / (h₂ : ℝ)) * (132 / (α_R * ((h * ν : ℕ) : ℝ))) := by gcongr
    _ = 80289792 * F₂ / (α_R * (h₁ : ℝ) * (h₂ : ℝ) ^ 2 * (ν : ℝ)) := by
        unfold h; push_cast
        field_simp [hα.ne', hh₁R.ne', hh₂R.ne', hνR.ne']; ring

/-- **Case 2.4 (`l ≠ 0`, `r₂ ≠ 0`, `k_f ≠ 0`, `N_c = 0`)**: exact cancellation of `T₀`, `h_l`, and `R`. -/
theorem range2_case24_sum {T₀ α_R F₂ M₂ : ℝ} {h₁ h₂ w ν B_f : ℕ}
    (hT₀ : 0 < T₀) (hα : 0 < α_R) (hF₂ : 0 < F₂) (hM₂ : 0 < M₂)
    (hh₁ : 1 ≤ h₁) (hh₂ : 1 ≤ h₂) (hw : w ∣ h₁ * h₂) (hν : 1 ≤ ν) (hBf : 1 ≤ B_f)
    {η C_τ : ℝ} (hη : 0 < η) (hη4 : η ≤ 1 / 4) (hC_τ : 0 < C_τ)
    (hτ : ∀ n : ℕ, 1 ≤ n → (n.divisors.card : ℝ) ≤ C_τ * (n : ℝ) ^ η) :
    let h := h₁ * h₂
    let h_l := h / w
    let f : ℕ → ℝ := fun R =>
      if R ≠ 0 ∧ h ∣ R ∧ ν ∣ R / h then
        (T₀ / (R : ℝ)) * (1 + α_R * (R : ℝ)) ^ (-(5 / 2 : ℝ)) *
          (576 * (h_l : ℝ) * M₂ * (F₂ / ((h₂ : ℝ) * (ν : ℝ)))) *
            ∑' l : ℤ, if l ≠ 0 ∧ ((h_l : ℕ) : ℤ) ∣ l then
              (1 + (T₀ / (R : ℝ)) * |(l : ℝ)|) ^ (-(3 / 2 : ℝ)) *
                (2 * (((l / (h_l : ℤ)) * (B_f : ℤ) * (ν : ℤ)).natAbs.divisors.card : ℝ))
            else 0
      else 0
    Summable f ∧
      (∑' R : ℕ, f R) ≤
        20072448 * C_τ * ((B_f : ℝ) * (h : ℝ) * (ν : ℝ) ^ 2) ^ η *
          (max 1 T₀⁻¹) ^ η * (max 1 α_R⁻¹) ^ η * (F₂ * M₂) / (α_R * (h₁ : ℝ) * (h₂ : ℝ) ^ 2 * (ν : ℝ) ^ 2) := by
  intro h h_l f
  have hh_pos : 0 < h := Nat.mul_pos (by omega) (by omega)
  have hw_pos : 0 < w := Nat.pos_of_dvd_of_pos hw hh_pos
  have hhl_pos : 0 < h_l := Nat.div_pos (Nat.le_of_dvd hh_pos hw) hw_pos
  have hν_pos : 0 < ν := by omega
  have hBf_pos : 0 < B_f := by omega
  have hh₁R : (0 : ℝ) < (h₁ : ℝ) := by exact_mod_cast (by omega : 0 < h₁)
  have hh₂R : (0 : ℝ) < (h₂ : ℝ) := by exact_mod_cast (by omega : 0 < h₂)
  have hνR : (0 : ℝ) < (ν : ℝ) := by exact_mod_cast hν_pos
  have hhlR : (0 : ℝ) < (h_l : ℝ) := by exact_mod_cast hhl_pos
  have hBfR : (0 : ℝ) < (B_f : ℝ) := by exact_mod_cast hBf_pos
  have hper_R (R : ℕ) :
      f R ≤ if R ≠ 0 ∧ (h * ν) ∣ R then
        (152064 * C_τ * ((B_f : ℝ) * (ν : ℝ)) ^ η * (max 1 T₀⁻¹) ^ η * (M₂ * F₂ / ((h₂ : ℝ) * (ν : ℝ)))) *
          (R : ℝ) ^ η * (1 + α_R * (R : ℝ)) ^ (-(5 / 2 : ℝ))
      else 0 := by
    unfold f
    have hiff : (R ≠ 0 ∧ h ∣ R ∧ ν ∣ R / h) ↔ (R ≠ 0 ∧ (h * ν) ∣ R) := by
      constructor
      · rintro ⟨hR0, ⟨R', rfl⟩, hd2⟩
        rw [Nat.mul_div_right R' hh_pos] at hd2
        rcases hd2 with ⟨R'', rfl⟩; exact ⟨hR0, ⟨R'', by ring⟩⟩
      · rintro ⟨hR0, ⟨R'', rfl⟩⟩
        refine ⟨hR0, ⟨ν * R'', by ring⟩, ?_⟩
        rw [show h * ν * R'' = h * (ν * R'') by ring, Nat.mul_div_right _ hh_pos]; exact dvd_mul_right ν R''
    by_cases hc : R ≠ 0 ∧ h ∣ R ∧ ν ∣ R / h
    · rw [ite_eq_left hc, ite_eq_left (hiff.mp hc)]
      have hR_pos : 0 < R := Nat.pos_of_ne_zero hc.1
      have hR_R : (0 : ℝ) < (R : ℝ) := by exact_mod_cast hR_pos
      let A' : ℝ := (T₀ * (h_l : ℝ)) / (R : ℝ)
      have hA'_pos : 0 < A' := by unfold A'; positivity
      have hl_reind :
          (∑' l : ℤ, if l ≠ 0 ∧ ((h_l : ℕ) : ℤ) ∣ l then
              (1 + (T₀ / (R : ℝ)) * |(l : ℝ)|) ^ (-(3 / 2 : ℝ)) *
                (2 * (((l / (h_l : ℤ)) * (B_f : ℤ) * (ν : ℤ)).natAbs.divisors.card : ℝ))
            else 0) =
          ∑' l' : ℤ, if l' = 0 then (0 : ℝ) else
            (1 + A' * |(l' : ℝ)|) ^ (-(3 / 2 : ℝ)) *
              (2 * ((l' * (B_f : ℤ) * (ν : ℤ)).natAbs.divisors.card : ℝ)) := by
        have hstep :
            (∑' l : ℤ, if l ≠ 0 ∧ ((h_l : ℕ) : ℤ) ∣ l then
                (1 + (T₀ / (R : ℝ)) * |(l : ℝ)|) ^ (-(3 / 2 : ℝ)) *
                  (2 * (((l / (h_l : ℤ)) * (B_f : ℤ) * (ν : ℤ)).natAbs.divisors.card : ℝ))
              else 0) =
            ∑' l : ℤ, if l ≠ 0 ∧ ((h_l : ℕ) : ℤ) ∣ l then
              (1 + A' * |((l / (h_l : ℤ) : ℤ) : ℝ)|) ^ (-(3 / 2 : ℝ)) *
                (2 * (((l / (h_l : ℤ)) * (B_f : ℤ) * (ν : ℤ)).natAbs.divisors.card : ℝ))
            else 0 := by
          refine tsum_congr fun l => ?_
          by_cases hc' : l ≠ 0 ∧ ((h_l : ℕ) : ℤ) ∣ l
          · rw [ite_eq_left hc', ite_eq_left hc']
            have hleq : (l : ℝ) = (h_l : ℝ) * ((l / (h_l : ℤ) : ℤ) : ℝ) := by
              exact_mod_cast (Int.mul_ediv_cancel' hc'.2).symm
            rw [hleq, abs_mul, abs_of_pos hhlR]; unfold A'; ring_nf
          · rw [ite_eq_right hc', ite_eq_right hc']
        rw [hstep]
        exact tsum_int_ne_zero_dvd_eq (f := fun l' =>
          (1 + A' * |(l' : ℝ)|) ^ (-(3 / 2 : ℝ)) *
            (2 * ((l' * (B_f : ℤ) * (ν : ℤ)).natAbs.divisors.card : ℝ))) hhl_pos
      rw [hl_reind]
      have hdom_l' : Summable (fun l' : ℤ => (2 * C_τ * ((B_f : ℝ) * (ν : ℝ)) ^ η) *
          (if l' = 0 then (0 : ℝ) else |(l' : ℝ)| ^ η * (1 + A' * |(l' : ℝ)|) ^ (-(3 / 2 : ℝ)))) := by
        have h1 := Real.summable_abs_int_rpow (show (1 : ℝ) < 3 / 2 - η by linarith)
        refine (Summable.of_nonneg_of_le (fun l' => by split_ifs <;> positivity) (fun l' => ?_)
          ((h1.mul_left (A' ^ (-(3 / 2 - η)))).mul_left ((max 1 A'⁻¹) ^ η))).mul_left _
        split_ifs with hl'
        · positivity
        · have hl'_pos : 0 < |(l' : ℝ)| := abs_pos.mpr (by exact_mod_cast hl')
          refine (rpow_mul_inv_one_add_le hA'_pos (abs_nonneg (l' : ℝ)) hη.le).trans ?_
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          rw [Real.rpow_neg (by positivity), Real.rpow_neg hA'_pos.le, Real.rpow_neg hl'_pos.le,
            ← mul_inv, ← Real.mul_rpow hA'_pos.le hl'_pos.le]
          exact inv_anti₀ (Real.rpow_pos_of_pos (by positivity) (3 / 2 - η))
            (Real.rpow_le_rpow (by positivity) (by linarith) (by linarith))
      have hpt_l' (l' : ℤ) :
          (if l' = 0 then (0 : ℝ) else (1 + A' * |(l' : ℝ)|) ^ (-(3 / 2 : ℝ)) *
              (2 * ((l' * (B_f : ℤ) * (ν : ℤ)).natAbs.divisors.card : ℝ))) ≤
            (2 * C_τ * ((B_f : ℝ) * (ν : ℝ)) ^ η) *
              (if l' = 0 then (0 : ℝ) else |(l' : ℝ)| ^ η * (1 + A' * |(l' : ℝ)|) ^ (-(3 / 2 : ℝ))) := by
        by_cases hl' : l' = 0
        · simp [hl']
        · rw [ite_eq_right hl', ite_eq_right hl']
          have hna : (l' * (B_f : ℤ) * (ν : ℤ)).natAbs = l'.natAbs * B_f * ν := by
            rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_natCast]
          have hpos : 1 ≤ (l' * (B_f : ℤ) * (ν : ℤ)).natAbs := by
            rw [hna]; exact Nat.mul_pos (Nat.mul_pos (Int.natAbs_pos.mpr hl') hBf_pos) hν_pos
          have hcast_na : (((l' * (B_f : ℤ) * (ν : ℤ)).natAbs : ℕ) : ℝ) = |(l' : ℝ)| * ((B_f : ℝ) * (ν : ℝ)) := by
            rw [hna, Nat.cast_mul, Nat.cast_mul, ← Int.cast_natCast l'.natAbs, ← Int.abs_eq_natAbs, Int.cast_abs]; ring
          have hdiv : (((l' * (B_f : ℤ) * (ν : ℤ)).natAbs.divisors.card : ℝ)) ≤
              C_τ * (|(l' : ℝ)| ^ η * ((B_f : ℝ) * (ν : ℝ)) ^ η) := by
            refine (hτ _ hpos).trans_eq ?_
            rw [hcast_na, Real.mul_rpow (abs_nonneg _) (by positivity)]
          calc (1 + A' * |(l' : ℝ)|) ^ (-(3 / 2 : ℝ)) * (2 * ((l' * (B_f : ℤ) * (ν : ℤ)).natAbs.divisors.card : ℝ))
              ≤ (1 + A' * |(l' : ℝ)|) ^ (-(3 / 2 : ℝ)) *
                  (2 * (C_τ * (|(l' : ℝ)| ^ η * ((B_f : ℝ) * (ν : ℝ)) ^ η))) := by gcongr
            _ = (2 * C_τ * ((B_f : ℝ) * (ν : ℝ)) ^ η) *
                  (|(l' : ℝ)| ^ η * (1 + A' * |(l' : ℝ)|) ^ (-(3 / 2 : ℝ))) := by ring
      have hs_l' := Summable.of_nonneg_of_le (fun l' => by split_ifs <;> positivity) hpt_l' hdom_l'
      have hl'_bd :
          (∑' l' : ℤ, if l' = 0 then (0 : ℝ) else (1 + A' * |(l' : ℝ)|) ^ (-(3 / 2 : ℝ)) *
              (2 * ((l' * (B_f : ℤ) * (ν : ℤ)).natAbs.divisors.card : ℝ))) ≤
            (2 * C_τ * ((B_f : ℝ) * (ν : ℝ)) ^ η) * (132 * (max 1 A'⁻¹) ^ η / A') := by
        refine (hs_l'.tsum_le_tsum hpt_l' hdom_l').trans ?_
        rw [tsum_mul_left]
        exact mul_le_mul_of_nonneg_left
          (tsum_rpow_inv_one_add_ne_zero (p := 3 / 2) hA'_pos hη.le (by linarith) (by linarith)) (by positivity)
      have hmax_le : max 1 A'⁻¹ ≤ max 1 T₀⁻¹ * (R : ℝ) := by
        have hR1 : (1 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR_pos
        have hhl1 : (1 : ℝ) ≤ (h_l : ℝ) := by exact_mod_cast hhl_pos
        refine max_le (by nlinarith [le_max_left (1 : ℝ) T₀⁻¹]) ?_
        unfold A'; rw [inv_div]
        have h1 : (R : ℝ) / (T₀ * (h_l : ℝ)) ≤ (R : ℝ) / T₀ :=
          div_le_div_of_nonneg_left hR_R.le hT₀ (by nlinarith)
        calc (R : ℝ) / (T₀ * (h_l : ℝ)) ≤ (R : ℝ) / T₀ := h1
          _ = T₀⁻¹ * (R : ℝ) := by ring
          _ ≤ max 1 T₀⁻¹ * (R : ℝ) := mul_le_mul_of_nonneg_right (le_max_right _ _) hR_R.le
      have hmax_rpow : (max 1 A'⁻¹) ^ η ≤ (max 1 T₀⁻¹) ^ η * (R : ℝ) ^ η := by
        rw [← Real.mul_rpow (by positivity) hR_R.le]
        exact Real.rpow_le_rpow (by positivity) hmax_le hη.le
      calc (T₀ / (R : ℝ)) * (1 + α_R * (R : ℝ)) ^ (-(5 / 2 : ℝ)) *
            (576 * (h_l : ℝ) * M₂ * (F₂ / ((h₂ : ℝ) * (ν : ℝ)))) * ∑' l' : ℤ, _
          ≤ (T₀ / (R : ℝ)) * (1 + α_R * (R : ℝ)) ^ (-(5 / 2 : ℝ)) *
              (576 * (h_l : ℝ) * M₂ * (F₂ / ((h₂ : ℝ) * (ν : ℝ)))) *
              ((2 * C_τ * ((B_f : ℝ) * (ν : ℝ)) ^ η) * (132 * ((max 1 T₀⁻¹) ^ η * (R : ℝ) ^ η) / A')) := by
            gcongr; exact hl'_bd.trans (by gcongr)
        _ = (152064 * C_τ * ((B_f : ℝ) * (ν : ℝ)) ^ η * (max 1 T₀⁻¹) ^ η * (M₂ * F₂ / ((h₂ : ℝ) * (ν : ℝ)))) *
              (R : ℝ) ^ η * (1 + α_R * (R : ℝ)) ^ (-(5 / 2 : ℝ)) := by
            unfold A'; field_simp [hT₀.ne', hR_R.ne', hhlR.ne', hh₂R.ne', hνR.ne']; ring
    · rw [ite_eq_right hc, ite_eq_right (mt hiff.mpr hc)]
  set K24 : ℝ := 152064 * C_τ * ((B_f : ℝ) * (ν : ℝ)) ^ η * (max 1 T₀⁻¹) ^ η * (M₂ * F₂ / ((h₂ : ℝ) * (ν : ℝ)))
  have hK24_nn : 0 ≤ K24 := by unfold K24; positivity
  have hdom_summ : Summable (fun R : ℕ => if R ≠ 0 ∧ (h * ν) ∣ R then
      K24 * (R : ℝ) ^ η * (1 + α_R * (R : ℝ)) ^ (-(5 / 2 : ℝ)) else 0) := by
    have hs := Real.summable_nat_rpow_inv.mpr (show (1 : ℝ) < 5 / 2 - η by linarith)
    refine Summable.of_nonneg_of_le (fun R => by split_ifs <;> positivity) (fun R => ?_)
      (hs.mul_left (K24 * α_R ^ (-(5 / 2 : ℝ))))
    split_ifs with hc
    · have hR_pos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hc.1
      have hdec : (1 + α_R * (R : ℝ)) ^ (-(5 / 2 : ℝ)) ≤ α_R ^ (-(5 / 2 : ℝ)) * (R : ℝ) ^ (-(5 / 2 : ℝ)) := by
        rw [Real.rpow_neg (by positivity), Real.rpow_neg hα.le, Real.rpow_neg hR_pos.le,
          ← mul_inv, ← Real.mul_rpow hα.le hR_pos.le]
        exact inv_anti₀ (Real.rpow_pos_of_pos (by positivity) (5 / 2))
          (Real.rpow_le_rpow (by positivity) (by linarith) (by norm_num))
      calc K24 * (R : ℝ) ^ η * (1 + α_R * (R : ℝ)) ^ (-(5 / 2 : ℝ))
          ≤ K24 * (R : ℝ) ^ η * (α_R ^ (-(5 / 2 : ℝ)) * (R : ℝ) ^ (-(5 / 2 : ℝ))) := by gcongr
        _ = K24 * α_R ^ (-(5 / 2 : ℝ)) * ((R : ℝ) ^ η * (R : ℝ) ^ (-(5 / 2 : ℝ))) := by ring
        _ = K24 * α_R ^ (-(5 / 2 : ℝ)) * ((R : ℝ) ^ (5 / 2 - η))⁻¹ := by
            rw [← Real.rpow_add hR_pos, show η + -(5 / 2 : ℝ) = -(5 / 2 - η) by ring, Real.rpow_neg hR_pos.le]
    · positivity
  have hf_nn (R : ℕ) : 0 ≤ f R := by
    unfold f; split_ifs
    · exact mul_nonneg (by positivity) (tsum_nonneg fun l => by split_ifs <;> positivity)
    · exact le_rfl
  have hf_summ : Summable f := Summable.of_nonneg_of_le hf_nn hper_R hdom_summ
  refine ⟨hf_summ, (hf_summ.tsum_le_tsum hper_R hdom_summ).trans ?_⟩
  have hreind :
      (∑' R : ℕ, if R ≠ 0 ∧ (h * ν) ∣ R then K24 * (R : ℝ) ^ η * (1 + α_R * (R : ℝ)) ^ (-(5 / 2 : ℝ)) else 0) =
        (K24 * ((h * ν : ℕ) : ℝ) ^ η) * ∑' R'' : ℕ, if R'' = 0 then (0 : ℝ) else
          (R'' : ℝ) ^ η * (1 + (α_R * ((h * ν : ℕ) : ℝ)) * (R'' : ℝ)) ^ (-(5 / 2 : ℝ)) := by
    have hstep :
        (∑' R : ℕ, if R ≠ 0 ∧ (h * ν) ∣ R then K24 * (R : ℝ) ^ η * (1 + α_R * (R : ℝ)) ^ (-(5 / 2 : ℝ)) else 0) =
        ∑' R : ℕ, if R ≠ 0 ∧ (h * ν) ∣ R then
          (K24 * ((h * ν : ℕ) : ℝ) ^ η) * (((R / (h * ν) : ℕ) : ℝ) ^ η *
            (1 + (α_R * ((h * ν : ℕ) : ℝ)) * ((R / (h * ν) : ℕ) : ℝ)) ^ (-(5 / 2 : ℝ))) else 0 := by
      refine tsum_congr fun R => ?_
      by_cases hc : R ≠ 0 ∧ (h * ν) ∣ R
      · rw [ite_eq_left hc, ite_eq_left hc]
        have hReq : (R : ℝ) = ((h * ν : ℕ) : ℝ) * ((R / (h * ν) : ℕ) : ℝ) := by
          exact_mod_cast (Nat.mul_div_cancel' hc.2).symm
        rw [hReq, Real.mul_rpow (by positivity) (by positivity), ← mul_assoc]; ring
      · rw [ite_eq_right hc, ite_eq_right hc]
    rw [hstep,
      tsum_nat_dvd_eq (f := fun R'' => (K24 * ((h * ν : ℕ) : ℝ) ^ η) *
        ((R'' : ℝ) ^ η * (1 + (α_R * ((h * ν : ℕ) : ℝ)) * (R'' : ℝ)) ^ (-(5 / 2 : ℝ))))
        (Nat.mul_pos hh_pos hν_pos),
      ← tsum_mul_left]
    refine tsum_congr fun R'' => by split_ifs <;> simp
  rw [hreind]
  have hdec := tsum_nat_rpow_decay (η := η) (α := α_R * ((h * ν : ℕ) : ℝ)) hη.le hη4 (by positivity)
  have hmax_α : max 1 (α_R * ((h * ν : ℕ) : ℝ))⁻¹ ≤ max 1 α_R⁻¹ := by
    have hhν1 : (1 : ℝ) ≤ ((h * ν : ℕ) : ℝ) := by exact_mod_cast Nat.mul_pos hh_pos hν_pos
    exact max_le_max_left 1 (inv_anti₀ hα (by nlinarith))
  have hpow_comb : ((B_f : ℝ) * (ν : ℝ)) ^ η * ((h * ν : ℕ) : ℝ) ^ η = ((B_f : ℝ) * (h : ℝ) * (ν : ℝ) ^ 2) ^ η := by
    rw [← Real.mul_rpow (by positivity) (by positivity), Nat.cast_mul]; congr 1; ring
  calc (K24 * ((h * ν : ℕ) : ℝ) ^ η) * ∑' R'' : ℕ, _
      ≤ (K24 * ((h * ν : ℕ) : ℝ) ^ η) * (132 * (max 1 α_R⁻¹) ^ η / (α_R * ((h * ν : ℕ) : ℝ))) := by
        gcongr; exact hdec.trans (by gcongr)
    _ = 20072448 * C_τ * (((B_f : ℝ) * (ν : ℝ)) ^ η * ((h * ν : ℕ) : ℝ) ^ η) *
          (max 1 T₀⁻¹) ^ η * (max 1 α_R⁻¹) ^ η * (F₂ * M₂) / (α_R * (h₁ : ℝ) * (h₂ : ℝ) ^ 2 * (ν : ℝ) ^ 2) := by
        unfold K24
        have hh_eq : ((h * ν : ℕ) : ℝ) = (h₁ : ℝ) * (h₂ : ℝ) * (ν : ℝ) := by unfold h; push_cast; ring
        rw [hh_eq]
        field_simp [hα.ne', hh₁R.ne', hh₂R.ne', hνR.ne']; ring
    _ = 20072448 * C_τ * ((B_f : ℝ) * (h : ℝ) * (ν : ℝ) ^ 2) ^ η *
          (max 1 T₀⁻¹) ^ η * (max 1 α_R⁻¹) ^ η * (F₂ * M₂) / (α_R * (h₁ : ℝ) * (h₂ : ℝ) ^ 2 * (ν : ℝ) ^ 2) := by
        rw [hpow_comb]

/-! ### 2. Case 2.5 Dyadic Block and Full `R`-Summation -/

private def r2c25Term (T₀ α_R F₂ M₂ : ℝ) (h₁ h₂ w ν ν₁ c₀ B_f : ℕ) (σ : ℤ) (R' : ℕ) : ℝ :=
  if R' = 0 then 0 else
    (T₀ / (((h₁ * h₂ : ℕ) : ℝ) * (R' : ℝ))) * (1 + α_R * (((h₁ * h₂ : ℕ) : ℝ) * (R' : ℝ))) ^ (-(5 / 2 : ℝ)) *
      (576 * ((h₁ * h₂ / w : ℕ) : ℝ) * M₂ * (F₂ / ((h₂ : ℝ) * (ν : ℝ)))) *
        ∑' l' : ℤ, if l' = 0 then (0 : ℝ) else
          (1 + (T₀ / ((w : ℝ) * (R' : ℝ))) * |(l' : ℝ)|) ^ (-(3 / 2 : ℝ)) *
            ∑' r₂'' : ℤ, if r₂'' = 0 then (0 : ℝ) else
              ∑' k_f' : ℤ, if k_f' = 0 then (0 : ℝ) else
                let N_c : ℤ := ((ν₁ : ℤ) * k_f') * (w : ℤ) * (((ν / ν₁ : ℕ) : ℤ) * r₂'') * (c₀ : ℤ) -
                  l' * (B_f : ℤ) * σ * (ν : ℤ)
                if N_c ≠ 0 ∧ (R' : ℤ) ∣ N_c then
                  (1 + (M₂ * ((ν / ν₁ : ℕ) : ℝ) / (R' : ℝ)) * |(r₂'' : ℝ)|)⁻¹ ^ 4 *
                    (1 + ((F₂ / ((h₂ : ℝ) * (ν : ℝ))) * (ν₁ : ℝ) / (R' : ℝ)) * |(k_f' : ℝ)|)⁻¹ ^ 4
                else 0

private def r2c25DyadTk (Ar' Ak' : ℝ) (w ν ν₁ c₀ B_f : ℕ) (σ : ℤ) (R' : ℕ) (l' r₂'' k_f' : ℤ) : ℝ :=
  if k_f' = 0 then 0 else
    if (((ν₁ : ℤ) * k_f') * (w : ℤ) * (((ν / ν₁ : ℕ) : ℤ) * r₂'') * (c₀ : ℤ) - l' * (B_f : ℤ) * σ * (ν : ℤ)) ≠ 0 ∧
        (R' : ℤ) ∣ (((ν₁ : ℤ) * k_f') * (w : ℤ) * (((ν / ν₁ : ℕ) : ℤ) * r₂'') * (c₀ : ℤ) - l' * (B_f : ℤ) * σ * (ν : ℤ))
    then (1 + Ar' * |(r₂'' : ℝ)|) ^ (-(4 : ℝ)) * (1 + Ak' * |(k_f' : ℝ)|) ^ (-(4 : ℝ)) else 0

private theorem r2c25_triple_sum_bound {Al' Ar' Ak' η C_τ : ℝ} {w ν ν₁ c₀ B_f j : ℕ} {σ : ℤ}
    (hAl' : 0 < Al') (hAr' : 0 < Ar') (hAk' : 0 < Ak')
    (hw : 1 ≤ w) (hν : 1 ≤ ν) (hν₁ : ν₁ ∣ ν) (hc₀ : 1 ≤ c₀) (hBf : 1 ≤ B_f) (hσ : |σ| = 1)
    (hη : 0 < η) (hη4 : η ≤ 1 / 4) (hC_τ : 0 < C_τ)
    (hτ : ∀ n : ℕ, 1 ≤ n → (n.divisors.card : ℝ) ≤ C_τ * (n : ℝ) ^ η) :
    (∑' l' : ℤ, if l' = 0 then (0 : ℝ) else (1 + Al' * |(l' : ℝ)|) ^ (-(3 / 2 : ℝ)) *
        ∑' r₂'' : ℤ, if r₂'' = 0 then (0 : ℝ) else
          ∑' k_f' : ℤ, ∑ R' ∈ Finset.Ico (2 ^ j) (2 ^ (j + 1)),
            r2c25DyadTk Ar' Ak' w ν ν₁ c₀ B_f σ R' l' r₂'' k_f') ≤
      C_τ * ((ν : ℝ) * ((w : ℝ) * (c₀ : ℝ) + (B_f : ℝ))) ^ η *
        (132 * (max 1 Al'⁻¹) ^ η / Al') * (132 * (max 1 Ar'⁻¹) ^ η / Ar') *
        (132 * (max 1 Ak'⁻¹) ^ η / Ak') := by
  have hν_pos : 0 < ν := by omega
  have hν₁_pos : 0 < ν₁ := Nat.pos_of_dvd_of_pos hν₁ hν_pos
  have hν₂_pos : 0 < ν / ν₁ := Nat.div_pos (Nat.le_of_dvd hν_pos hν₁) hν₁_pos
  have hν₁₂_eq : ν₁ * (ν / ν₁) = ν := Nat.mul_div_cancel' hν₁
  have hwR : (0 : ℝ) < (w : ℝ) := by exact_mod_cast (by omega : 0 < w)
  have hνR : (0 : ℝ) < (ν : ℝ) := by exact_mod_cast hν_pos
  have hν₁R : (0 : ℝ) < (ν₁ : ℝ) := by exact_mod_cast hν₁_pos
  have hν₂R : (0 : ℝ) < ((ν / ν₁ : ℕ) : ℝ) := by exact_mod_cast hν₂_pos
  have hc₀R : (0 : ℝ) < (c₀ : ℝ) := by exact_mod_cast (by omega : 0 < c₀)
  have hBfR : (0 : ℝ) < (B_f : ℝ) := by exact_mod_cast (by omega : 0 < B_f)
  let M_N : ℝ := (ν : ℝ) * ((w : ℝ) * (c₀ : ℝ) + (B_f : ℝ))
  have hMN_pos : 0 < M_N := by unfold M_N; positivity
  have hT_k_summ (R' : ℕ) (l' r₂'' : ℤ) : Summable (r2c25DyadTk Ar' Ak' w ν ν₁ c₀ B_f σ R' l' r₂'') := by
    refine Summable.of_nonneg_of_le (fun k => by unfold r2c25DyadTk; split_ifs <;> positivity) (fun k => ?_)
      ((summable_inv_one_add_pow4_nz hAk').mul_left ((1 + Ar' * |(r₂'' : ℝ)|) ^ (-(4 : ℝ))))
    unfold r2c25DyadTk; by_cases hk : k = 0
    · simp [hk]
    · rw [ite_eq_right hk, ite_eq_right hk]
      split_ifs
      · refine le_of_eq (congrArg (((1 + Ar' * |(r₂'' : ℝ)|) ^ (-(4 : ℝ))) * ·) ?_)
        rw [Real.rpow_neg (by positivity), show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, inv_pow]
      · positivity
  have hdiv_count (l' r₂'' k_f' : ℤ) (hl' : l' ≠ 0) (hr : r₂'' ≠ 0) (hk : k_f' ≠ 0) :
      (∑ R' ∈ Finset.Ico (2 ^ j) (2 ^ (j + 1)), r2c25DyadTk Ar' Ak' w ν ν₁ c₀ B_f σ R' l' r₂'' k_f') ≤
        C_τ * M_N ^ η * |(l' : ℝ)| ^ η * |(r₂'' : ℝ)| ^ η * |(k_f' : ℝ)| ^ η *
          (1 + Ar' * |(r₂'' : ℝ)|) ^ (-(4 : ℝ)) * (1 + Ak' * |(k_f' : ℝ)|) ^ (-(4 : ℝ)) := by
    let N_c : ℤ := ((ν₁ : ℤ) * k_f') * (w : ℤ) * (((ν / ν₁ : ℕ) : ℤ) * r₂'') * (c₀ : ℤ) - l' * (B_f : ℤ) * σ * (ν : ℤ)
    by_cases hNc0 : N_c = 0
    · have h0 : (∑ R' ∈ Finset.Ico (2 ^ j) (2 ^ (j + 1)), r2c25DyadTk Ar' Ak' w ν ν₁ c₀ B_f σ R' l' r₂'' k_f') = 0 :=
        Finset.sum_eq_zero fun R' _ => by
          unfold r2c25DyadTk
          change (if k_f' = 0 then 0 else if N_c ≠ 0 ∧ (R' : ℤ) ∣ N_c then _ else 0) = 0
          rw [ite_eq_right hk, ite_eq_right (fun h => h.1 hNc0)]
      rw [h0]; positivity
    · have hNc_pos : 1 ≤ N_c.natAbs := Int.natAbs_pos.mpr hNc0
      have hsum_cnt :
          (∑ R' ∈ Finset.Ico (2 ^ j) (2 ^ (j + 1)), r2c25DyadTk Ar' Ak' w ν ν₁ c₀ B_f σ R' l' r₂'' k_f') ≤
            (N_c.natAbs.divisors.card : ℝ) *
              ((1 + Ar' * |(r₂'' : ℝ)|) ^ (-(4 : ℝ)) * (1 + Ak' * |(k_f' : ℝ)|) ^ (-(4 : ℝ))) := by
        have hrew : (∑ R' ∈ Finset.Ico (2 ^ j) (2 ^ (j + 1)), r2c25DyadTk Ar' Ak' w ν ν₁ c₀ B_f σ R' l' r₂'' k_f') =
            (∑ R' ∈ (Finset.Ico (2 ^ j) (2 ^ (j + 1)) : Finset ℕ), if (R' : ℤ) ∣ N_c then (1 : ℝ) else 0) *
              ((1 + Ar' * |(r₂'' : ℝ)|) ^ (-(4 : ℝ)) * (1 + Ak' * |(k_f' : ℝ)|) ^ (-(4 : ℝ))) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun (R' : ℕ) _ => ?_
          unfold r2c25DyadTk
          change (if k_f' = 0 then 0 else if N_c ≠ 0 ∧ (R' : ℤ) ∣ N_c then _ else 0) = _
          rw [ite_eq_right hk]
          by_cases hd : (R' : ℤ) ∣ N_c
          · rw [ite_eq_left ⟨hNc0, hd⟩, ite_eq_left hd, one_mul]
          · rw [ite_eq_right (fun h => hd h.2), ite_eq_right hd, zero_mul]
        rw [hrew]
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
        have hsub : (Finset.Ico (2 ^ j) (2 ^ (j + 1))).filter (fun (R' : ℕ) => (R' : ℤ) ∣ N_c) ⊆ N_c.natAbs.divisors := by
          intro R' hR'
          exact Nat.mem_divisors.mpr ⟨Int.natCast_dvd.mp (Finset.mem_filter.mp hR').2, (Int.natAbs_pos.mpr hNc0).ne'⟩
        exact Nat.cast_le.mpr (Finset.card_le_card hsub)
      have hNc_le : (N_c.natAbs : ℝ) ≤ M_N * |(l' : ℝ)| * |(r₂'' : ℝ)| * |(k_f' : ℝ)| := by
        have hl1 : (1 : ℝ) ≤ |(l' : ℝ)| := by rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hl'
        have hr1 : (1 : ℝ) ≤ |(r₂'' : ℝ)| := by rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hr
        have hk1 : (1 : ℝ) ≤ |(k_f' : ℝ)| := by rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hk
        have hσ1 : |(σ : ℝ)| = 1 := by rw [← Int.cast_abs, hσ, Int.cast_one]
        have hcast : (N_c.natAbs : ℝ) = |(N_c : ℝ)| := by rw [← Int.cast_natCast, ← Int.abs_eq_natAbs, Int.cast_abs]
        have hNc_cast : (N_c : ℝ) = ((ν₁ : ℝ) * (k_f' : ℝ)) * (w : ℝ) * (((ν / ν₁ : ℕ) : ℝ) * (r₂'' : ℝ)) * (c₀ : ℝ) -
            (l' : ℝ) * (B_f : ℝ) * (σ : ℝ) * (ν : ℝ) := by
          unfold N_c; simp only [Int.cast_sub, Int.cast_mul, Int.cast_natCast]
        rw [hcast, hNc_cast]
        have htri := abs_sub (((ν₁ : ℝ) * (k_f' : ℝ)) * (w : ℝ) * (((ν / ν₁ : ℕ) : ℝ) * (r₂'' : ℝ)) * (c₀ : ℝ))
          ((l' : ℝ) * (B_f : ℝ) * (σ : ℝ) * (ν : ℝ))
        have hν_eq : (ν₁ : ℝ) * ((ν / ν₁ : ℕ) : ℝ) = (ν : ℝ) := by exact_mod_cast hν₁₂_eq
        have ht1 : |((ν₁ : ℝ) * (k_f' : ℝ)) * (w : ℝ) * (((ν / ν₁ : ℕ) : ℝ) * (r₂'' : ℝ)) * (c₀ : ℝ)| ≤
            ((ν : ℝ) * (w : ℝ) * (c₀ : ℝ)) * |(l' : ℝ)| * |(r₂'' : ℝ)| * |(k_f' : ℝ)| := by
          simp only [abs_mul, abs_of_pos hν₁R, abs_of_pos hwR, abs_of_pos hν₂R, abs_of_pos hc₀R]
          have h1 : (ν₁ : ℝ) * |(k_f' : ℝ)| * (w : ℝ) * (((ν / ν₁ : ℕ) : ℝ) * |(r₂'' : ℝ)|) * (c₀ : ℝ) =
              ((ν : ℝ) * (w : ℝ) * (c₀ : ℝ)) * 1 * |(r₂'' : ℝ)| * |(k_f' : ℝ)| := by rw [← hν_eq]; ring
          rw [h1]; gcongr
        have ht2 : |(l' : ℝ) * (B_f : ℝ) * (σ : ℝ) * (ν : ℝ)| ≤
            ((ν : ℝ) * (B_f : ℝ)) * |(l' : ℝ)| * |(r₂'' : ℝ)| * |(k_f' : ℝ)| := by
          simp only [abs_mul, abs_of_pos hBfR, hσ1, abs_of_pos hνR]
          have h1 : |(l' : ℝ)| * (B_f : ℝ) * 1 * (ν : ℝ) = ((ν : ℝ) * (B_f : ℝ)) * |(l' : ℝ)| * 1 * 1 := by ring
          rw [h1]; gcongr
        unfold M_N; linarith
      have hdiv_rpow : (N_c.natAbs.divisors.card : ℝ) ≤
          C_τ * M_N ^ η * |(l' : ℝ)| ^ η * |(r₂'' : ℝ)| ^ η * |(k_f' : ℝ)| ^ η := by
        refine (hτ N_c.natAbs hNc_pos).trans ?_
        have h1 := Real.rpow_le_rpow (by positivity) hNc_le hη.le
        rw [Real.mul_rpow (by positivity) (abs_nonneg _), Real.mul_rpow (by positivity) (abs_nonneg _),
          Real.mul_rpow hMN_pos.le (abs_nonneg _)] at h1
        calc C_τ * (N_c.natAbs : ℝ) ^ η
            ≤ C_τ * (M_N ^ η * |(l' : ℝ)| ^ η * |(r₂'' : ℝ)| ^ η * |(k_f' : ℝ)| ^ η) := by gcongr
          _ = C_τ * M_N ^ η * |(l' : ℝ)| ^ η * |(r₂'' : ℝ)| ^ η * |(k_f' : ℝ)| ^ η := by ring
      calc (∑ R' ∈ Finset.Ico (2 ^ j) (2 ^ (j + 1)), r2c25DyadTk Ar' Ak' w ν ν₁ c₀ B_f σ R' l' r₂'' k_f')
          ≤ (N_c.natAbs.divisors.card : ℝ) *
              ((1 + Ar' * |(r₂'' : ℝ)|) ^ (-(4 : ℝ)) * (1 + Ak' * |(k_f' : ℝ)|) ^ (-(4 : ℝ))) := hsum_cnt
        _ ≤ (C_τ * M_N ^ η * |(l' : ℝ)| ^ η * |(r₂'' : ℝ)| ^ η * |(k_f' : ℝ)| ^ η) *
              ((1 + Ar' * |(r₂'' : ℝ)|) ^ (-(4 : ℝ)) * (1 + Ak' * |(k_f' : ℝ)|) ^ (-(4 : ℝ))) := by gcongr
        _ = _ := by ring
  have hsum_rpow (p A : ℝ) (hA : 0 < A) (hp : 5 / 4 ≤ p - η) :
      Summable (fun m : ℤ => if m = 0 then (0 : ℝ) else |(m : ℝ)| ^ η * (1 + A * |(m : ℝ)|) ^ (-p)) := by
    have hs := Real.summable_abs_int_rpow (show (1 : ℝ) < p - η by linarith)
    refine Summable.of_nonneg_of_le (fun m => by split_ifs <;> positivity) (fun m => ?_)
      ((hs.mul_left (A ^ (-(p - η)))).mul_left ((max 1 A⁻¹) ^ η))
    split_ifs with hm
    · positivity
    · have hm_pos : 0 < |(m : ℝ)| := abs_pos.mpr (by exact_mod_cast hm)
      refine (rpow_mul_inv_one_add_le hA (abs_nonneg (m : ℝ)) hη.le).trans ?_
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      rw [Real.rpow_neg (by positivity), Real.rpow_neg hA.le, Real.rpow_neg hm_pos.le,
        ← mul_inv, ← Real.mul_rpow hA.le hm_pos.le]
      exact inv_anti₀ (Real.rpow_pos_of_pos (by positivity) (p - η))
        (Real.rpow_le_rpow (by positivity) (by linarith) (by linarith))
  have hk_bd (l' r₂'' : ℤ) (hl' : l' ≠ 0) (hr : r₂'' ≠ 0) :
      (∑' k_f' : ℤ, ∑ R' ∈ Finset.Ico (2 ^ j) (2 ^ (j + 1)), r2c25DyadTk Ar' Ak' w ν ν₁ c₀ B_f σ R' l' r₂'' k_f') ≤
        (C_τ * M_N ^ η * |(l' : ℝ)| ^ η * |(r₂'' : ℝ)| ^ η * (1 + Ar' * |(r₂'' : ℝ)|) ^ (-(4 : ℝ))) *
          (132 * (max 1 Ak'⁻¹) ^ η / Ak') := by
    have hdom_k := (hsum_rpow 4 Ak' hAk' (by linarith)).mul_left
      (C_τ * M_N ^ η * |(l' : ℝ)| ^ η * |(r₂'' : ℝ)| ^ η * (1 + Ar' * |(r₂'' : ℝ)|) ^ (-(4 : ℝ)))
    have hle_k (k : ℤ) :
        (∑ R' ∈ Finset.Ico (2 ^ j) (2 ^ (j + 1)), r2c25DyadTk Ar' Ak' w ν ν₁ c₀ B_f σ R' l' r₂'' k) ≤
          (C_τ * M_N ^ η * |(l' : ℝ)| ^ η * |(r₂'' : ℝ)| ^ η * (1 + Ar' * |(r₂'' : ℝ)|) ^ (-(4 : ℝ))) *
            (if k = 0 then (0 : ℝ) else |(k : ℝ)| ^ η * (1 + Ak' * |(k : ℝ)|) ^ (-(4 : ℝ))) := by
      by_cases hk : k = 0
      · rw [ite_eq_left hk, mul_zero]; exact le_of_eq (Finset.sum_eq_zero fun R' _ => by unfold r2c25DyadTk; simp [hk])
      · rw [ite_eq_right hk]; exact (hdiv_count l' r₂'' k hl' hr hk).trans_eq (by ring)
    have hs_k := summable_sum (s := Finset.Ico (2 ^ j) (2 ^ (j + 1))) fun R' _ => hT_k_summ R' l' r₂''
    refine (hs_k.tsum_le_tsum hle_k hdom_k).trans ?_
    rw [tsum_mul_left]
    exact mul_le_mul_of_nonneg_left
      (tsum_rpow_inv_one_add_ne_zero (p := 4) hAk' hη.le (by linarith) (by linarith)) (by positivity)
  have hr_bd (l' : ℤ) (hl' : l' ≠ 0) :
      (∑' r₂'' : ℤ, if r₂'' = 0 then (0 : ℝ) else
          ∑' k_f' : ℤ, ∑ R' ∈ Finset.Ico (2 ^ j) (2 ^ (j + 1)), r2c25DyadTk Ar' Ak' w ν ν₁ c₀ B_f σ R' l' r₂'' k_f') ≤
        (C_τ * M_N ^ η * |(l' : ℝ)| ^ η * (132 * (max 1 Ak'⁻¹) ^ η / Ak')) *
          (132 * (max 1 Ar'⁻¹) ^ η / Ar') := by
    have hdom_r := (hsum_rpow 4 Ar' hAr' (by linarith)).mul_left
      (C_τ * M_N ^ η * |(l' : ℝ)| ^ η * (132 * (max 1 Ak'⁻¹) ^ η / Ak'))
    have hle_r (r : ℤ) :
        (if r = 0 then (0 : ℝ) else ∑' k : ℤ, ∑ R' ∈ Finset.Ico (2 ^ j) (2 ^ (j + 1)), r2c25DyadTk Ar' Ak' w ν ν₁ c₀ B_f σ R' l' r k) ≤
          (C_τ * M_N ^ η * |(l' : ℝ)| ^ η * (132 * (max 1 Ak'⁻¹) ^ η / Ak')) *
            (if r = 0 then (0 : ℝ) else |(r : ℝ)| ^ η * (1 + Ar' * |(r : ℝ)|) ^ (-(4 : ℝ))) := by
      by_cases hr : r = 0
      · simp [hr]
      · rw [ite_eq_right hr, ite_eq_right hr]; exact (hk_bd l' r hl' hr).trans_eq (by ring)
    have hs_r := Summable.of_nonneg_of_le (fun r => by split_ifs <;> [exact le_rfl; exact tsum_nonneg fun k => Finset.sum_nonneg fun R' _ => by unfold r2c25DyadTk; split_ifs <;> positivity]) hle_r hdom_r
    refine (hs_r.tsum_le_tsum hle_r hdom_r).trans ?_
    rw [tsum_mul_left]
    exact mul_le_mul_of_nonneg_left
      (tsum_rpow_inv_one_add_ne_zero (p := 4) hAr' hη.le (by linarith) (by linarith)) (by positivity)
  have hdom_l := (hsum_rpow (3 / 2) Al' hAl' (by linarith)).mul_left
    (C_τ * M_N ^ η * (132 * (max 1 Ak'⁻¹) ^ η / Ak') * (132 * (max 1 Ar'⁻¹) ^ η / Ar'))
  have hle_l (l' : ℤ) :
      (if l' = 0 then (0 : ℝ) else (1 + Al' * |(l' : ℝ)|) ^ (-(3 / 2 : ℝ)) *
          ∑' r : ℤ, if r = 0 then (0 : ℝ) else
            ∑' k : ℤ, ∑ R' ∈ Finset.Ico (2 ^ j) (2 ^ (j + 1)), r2c25DyadTk Ar' Ak' w ν ν₁ c₀ B_f σ R' l' r k) ≤
        (C_τ * M_N ^ η * (132 * (max 1 Ak'⁻¹) ^ η / Ak') * (132 * (max 1 Ar'⁻¹) ^ η / Ar')) *
          (if l' = 0 then (0 : ℝ) else |(l' : ℝ)| ^ η * (1 + Al' * |(l' : ℝ)|) ^ (-(3 / 2 : ℝ))) := by
    by_cases hl' : l' = 0
    · simp [hl']
    · rw [ite_eq_right hl', ite_eq_right hl']
      calc (1 + Al' * |(l' : ℝ)|) ^ (-(3 / 2 : ℝ)) * ∑' r : ℤ, _
          ≤ (1 + Al' * |(l' : ℝ)|) ^ (-(3 / 2 : ℝ)) *
              ((C_τ * M_N ^ η * |(l' : ℝ)| ^ η * (132 * (max 1 Ak'⁻¹) ^ η / Ak')) *
                (132 * (max 1 Ar'⁻¹) ^ η / Ar')) := mul_le_mul_of_nonneg_left (hr_bd l' hl') (by positivity)
        _ = _ := by ring
  have hs_l := Summable.of_nonneg_of_le (fun l' => by split_ifs <;> [exact le_rfl; exact mul_nonneg (by positivity) (tsum_nonneg fun r => by split_ifs <;> [exact le_rfl; exact tsum_nonneg fun k => Finset.sum_nonneg fun R' _ => by unfold r2c25DyadTk; split_ifs <;> positivity])]) hle_l hdom_l
  refine (hs_l.tsum_le_tsum hle_l hdom_l).trans ?_
  rw [tsum_mul_left]
  calc (C_τ * M_N ^ η * (132 * (max 1 Ak'⁻¹) ^ η / Ak') * (132 * (max 1 Ar'⁻¹) ^ η / Ar')) * ∑' l' : ℤ, _
      ≤ (C_τ * M_N ^ η * (132 * (max 1 Ak'⁻¹) ^ η / Ak') * (132 * (max 1 Ar'⁻¹) ^ η / Ar')) *
          (132 * (max 1 Al'⁻¹) ^ η / Al') :=
        mul_le_mul_of_nonneg_left
          (tsum_rpow_inv_one_add_ne_zero (p := 3 / 2) hAl' hη.le (by linarith) (by linarith)) (by positivity)
    _ = C_τ * M_N ^ η * (132 * (max 1 Al'⁻¹) ^ η / Al') * (132 * (max 1 Ar'⁻¹) ^ η / Ar') *
          (132 * (max 1 Ak'⁻¹) ^ η / Ak') := by ring

private theorem r2c25_dyadic_block_bound {T₀ α_R F₂ M₂ : ℝ} {h₁ h₂ w ν ν₁ c₀ B_f j : ℕ} {σ : ℤ}
    (hT₀ : 0 < T₀) (hα : 0 < α_R) (hF₂ : 0 < F₂) (hM₂ : 0 < M₂)
    (hh₁ : 1 ≤ h₁) (hh₂ : 1 ≤ h₂) (hw : w ∣ h₁ * h₂) (hν : 1 ≤ ν) (hν₁ : ν₁ ∣ ν)
    (hc₀ : 1 ≤ c₀) (hBf : 1 ≤ B_f) (hσ : |σ| = 1)
    {η C_τ : ℝ} (hη : 0 < η) (hη4 : η ≤ 1 / 4) (hC_τ : 0 < C_τ)
    (hτ : ∀ n : ℕ, 1 ≤ n → (n.divisors.card : ℝ) ≤ C_τ * (n : ℝ) ^ η) :
    (∑ R' ∈ Finset.Ico (2 ^ j) (2 ^ (j + 1)), r2c25Term T₀ α_R F₂ M₂ h₁ h₂ w ν ν₁ c₀ B_f σ R') ≤
      (576 * 8 * 132 ^ 3 * C_τ *
          ((ν : ℝ) * ((w : ℝ) * (c₀ : ℝ) + (B_f : ℝ))) ^ η *
          (2 * (w : ℝ) * max 1 T₀⁻¹) ^ η *
          (2 * max 1 M₂⁻¹) ^ η *
          (2 * (h₂ : ℝ) * (ν : ℝ) * max 1 F₂⁻¹) ^ η / (ν : ℝ)) *
        (((2 ^ j : ℕ) : ℝ) ^ (2 + 3 * η) * (1 + (α_R * ((h₁ * h₂ : ℕ) : ℝ)) * ((2 ^ j : ℕ) : ℝ)) ^ (-(5 / 2 : ℝ))) := by
  let h := h₁ * h₂; let h_l := h / w; let ν₂ := ν / ν₁
  have hh_pos : 0 < h := Nat.mul_pos (by omega) (by omega)
  have hw_pos : 0 < w := Nat.pos_of_dvd_of_pos hw hh_pos
  have hhl_pos : 0 < h_l := Nat.div_pos (Nat.le_of_dvd hh_pos hw) hw_pos
  have hwh_eq : w * h_l = h := Nat.mul_div_cancel' hw
  have hν_pos : 0 < ν := by omega
  have hν₁_pos : 0 < ν₁ := Nat.pos_of_dvd_of_pos hν₁ hν_pos
  have hν₂_pos : 0 < ν₂ := Nat.div_pos (Nat.le_of_dvd hν_pos hν₁) hν₁_pos
  have hν₁₂_eq : ν₁ * ν₂ = ν := Nat.mul_div_cancel' hν₁
  have hh₂R : (0 : ℝ) < (h₂ : ℝ) := by exact_mod_cast (by omega : 0 < h₂)
  have hhR : (0 : ℝ) < (h : ℝ) := by exact_mod_cast hh_pos
  have hwR : (0 : ℝ) < (w : ℝ) := by exact_mod_cast hw_pos
  have hhlR : (0 : ℝ) < (h_l : ℝ) := by exact_mod_cast hhl_pos
  have hνR : (0 : ℝ) < (ν : ℝ) := by exact_mod_cast hν_pos
  have hν₁R : (0 : ℝ) < (ν₁ : ℝ) := by exact_mod_cast hν₁_pos
  have hν₂R : (0 : ℝ) < (ν₂ : ℝ) := by exact_mod_cast hν₂_pos
  let U : ℝ := ((2 ^ j : ℕ) : ℝ)
  have hU_ge1 : (1 : ℝ) ≤ U := by unfold U; exact_mod_cast Nat.one_le_pow j 2 (by omega)
  have hU_pos : 0 < U := by linarith
  let Al' : ℝ := T₀ / (2 * (w : ℝ) * U)
  let Ar' : ℝ := M₂ * (ν₂ : ℝ) / (2 * U)
  let Ak' : ℝ := (F₂ / ((h₂ : ℝ) * (ν : ℝ))) * (ν₁ : ℝ) / (2 * U)
  have hAl'_pos : 0 < Al' := by unfold Al'; positivity
  have hAr'_pos : 0 < Ar' := by unfold Ar'; positivity
  have hAk'_pos : 0 < Ak' := by unfold Ak'; positivity
  let P_U : ℝ := (T₀ / ((h : ℝ) * U)) * (1 + (α_R * (h : ℝ)) * U) ^ (-(5 / 2 : ℝ)) *
      (576 * (h_l : ℝ) * M₂ * (F₂ / ((h₂ : ℝ) * (ν : ℝ))))
  have hPU_nn : 0 ≤ P_U := by unfold P_U; positivity
  have hT_k_summ (R' : ℕ) (l' r₂'' : ℤ) : Summable (r2c25DyadTk Ar' Ak' w ν ν₁ c₀ B_f σ R' l' r₂'') := by
    refine Summable.of_nonneg_of_le (fun k => by unfold r2c25DyadTk; split_ifs <;> positivity) (fun k => ?_)
      ((summable_inv_one_add_pow4_nz hAk'_pos).mul_left ((1 + Ar' * |(r₂'' : ℝ)|) ^ (-(4 : ℝ))))
    unfold r2c25DyadTk; by_cases hk : k = 0
    · simp [hk]
    · rw [ite_eq_right hk, ite_eq_right hk]
      split_ifs
      · refine le_of_eq (congrArg (((1 + Ar' * |(r₂'' : ℝ)|) ^ (-(4 : ℝ))) * ·) ?_)
        rw [Real.rpow_neg (by positivity), show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, inv_pow]
      · positivity
  have hT_r_bd (R' : ℕ) (l' r : ℤ) :
      (∑' k : ℤ, r2c25DyadTk Ar' Ak' w ν ν₁ c₀ B_f σ R' l' r k) ≤ (1 + Ar' * |(r : ℝ)|)⁻¹ ^ 4 * (8 / Ak') := by
    have hdom_k := (summable_inv_one_add_pow4_nz hAk'_pos).mul_left ((1 + Ar' * |(r : ℝ)|)⁻¹ ^ 4)
    have hle_k (k : ℤ) : r2c25DyadTk Ar' Ak' w ν ν₁ c₀ B_f σ R' l' r k ≤
        (1 + Ar' * |(r : ℝ)|)⁻¹ ^ 4 * (if k = 0 then (0 : ℝ) else (1 + Ak' * |(k : ℝ)|)⁻¹ ^ 4) := by
      unfold r2c25DyadTk; by_cases hk : k = 0
      · simp [hk]
      · rw [ite_eq_right hk, ite_eq_right hk]
        split_ifs
        · rw [Real.rpow_neg (by positivity), Real.rpow_neg (by positivity),
            show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, Real.rpow_natCast, inv_pow, inv_pow]
        · positivity
    refine ((hT_k_summ R' l' r).tsum_le_tsum hle_k hdom_k).trans ?_
    rw [tsum_mul_left]
    exact mul_le_mul_of_nonneg_left (tsum_inv_one_add_pow4_ne_zero hAk'_pos) (by positivity)
  have hT_r_summ (R' : ℕ) (l' : ℤ) :
      Summable (fun r : ℤ => if r = 0 then (0 : ℝ) else ∑' k : ℤ, r2c25DyadTk Ar' Ak' w ν ν₁ c₀ B_f σ R' l' r k) := by
    refine Summable.of_nonneg_of_le (fun r => by split_ifs <;> [exact le_rfl; exact tsum_nonneg fun k => by unfold r2c25DyadTk; split_ifs <;> positivity])
      (fun r => ?_) ((summable_inv_one_add_pow4_nz hAr'_pos).mul_right (8 / Ak'))
    by_cases hr : r = 0
    · simp [hr]
    · rw [ite_eq_right hr, ite_eq_right hr]; exact hT_r_bd R' l' r
  have hT_l_summ (R' : ℕ) :
      Summable (fun l' : ℤ => if l' = 0 then (0 : ℝ) else
        (1 + Al' * |(l' : ℝ)|) ^ (-(3 / 2 : ℝ)) *
          ∑' r : ℤ, if r = 0 then (0 : ℝ) else ∑' k : ℤ, r2c25DyadTk Ar' Ak' w ν ν₁ c₀ B_f σ R' l' r k) := by
    refine Summable.of_nonneg_of_le (fun l' => by
      split_ifs
      · exact le_rfl
      · exact mul_nonneg (by positivity) (tsum_nonneg fun r => by split_ifs <;> [exact le_rfl; exact tsum_nonneg fun k => by unfold r2c25DyadTk; split_ifs <;> positivity]))
      (fun l' => ?_) ((summable_inv_one_add_rpow32 hAl'_pos).mul_right ((8 / Ar') * (8 / Ak')))
    by_cases hl' : l' = 0
    · rw [ite_eq_left hl']; positivity
    · rw [ite_eq_right hl']
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have hdom_r := (summable_inv_one_add_pow4_nz hAr'_pos).mul_right (8 / Ak')
      have hle_r (r : ℤ) : (if r = 0 then (0 : ℝ) else ∑' k : ℤ, r2c25DyadTk Ar' Ak' w ν ν₁ c₀ B_f σ R' l' r k) ≤
          (if r = 0 then (0 : ℝ) else (1 + Ar' * |(r : ℝ)|)⁻¹ ^ 4) * (8 / Ak') := by
        by_cases hr : r = 0
        · simp [hr]
        · rw [ite_eq_right hr, ite_eq_right hr]; exact hT_r_bd R' l' r
      refine ((hT_r_summ R' l').tsum_le_tsum hle_r hdom_r).trans ?_
      rw [tsum_mul_right]; exact mul_le_mul_of_nonneg_right (tsum_inv_one_add_pow4_ne_zero hAr'_pos) (by positivity)
  have hmono_R' (R' : ℕ) (hR' : R' ∈ Finset.Ico (2 ^ j) (2 ^ (j + 1))) :
      r2c25Term T₀ α_R F₂ M₂ h₁ h₂ w ν ν₁ c₀ B_f σ R' ≤
        P_U * ∑' l' : ℤ, if l' = 0 then (0 : ℝ) else
          (1 + Al' * |(l' : ℝ)|) ^ (-(3 / 2 : ℝ)) *
            ∑' r : ℤ, if r = 0 then (0 : ℝ) else ∑' k : ℤ, r2c25DyadTk Ar' Ak' w ν ν₁ c₀ B_f σ R' l' r k := by
    have hmem := Finset.mem_Ico.mp hR'
    have hU_le : U ≤ (R' : ℝ) := by unfold U; exact_mod_cast hmem.1
    have hR'_le : (R' : ℝ) ≤ 2 * U := by
      unfold U; exact_mod_cast (by rw [pow_succ'] at hmem; omega : R' ≤ 2 * 2 ^ j)
    have hR'_pos : 0 < R' := lt_of_lt_of_le (Nat.one_le_pow j 2 (by omega)) hmem.1
    have hR'_R : (0 : ℝ) < (R' : ℝ) := by exact_mod_cast hR'_pos
    unfold r2c25Term; rw [ite_eq_right hR'_pos.ne']
    have hP_le : (T₀ / ((h : ℝ) * (R' : ℝ))) * (1 + α_R * ((h : ℝ) * (R' : ℝ))) ^ (-(5 / 2 : ℝ)) *
        (576 * (h_l : ℝ) * M₂ * (F₂ / ((h₂ : ℝ) * (ν : ℝ)))) ≤ P_U := by
      unfold P_U
      have h1 : T₀ / ((h : ℝ) * (R' : ℝ)) ≤ T₀ / ((h : ℝ) * U) :=
        div_le_div_of_nonneg_left hT₀.le (by positivity) (by gcongr)
      have h2 : (1 + α_R * ((h : ℝ) * (R' : ℝ))) ^ (-(5 / 2 : ℝ)) ≤ (1 + (α_R * (h : ℝ)) * U) ^ (-(5 / 2 : ℝ)) := by
        rw [Real.rpow_neg (by positivity), Real.rpow_neg (by positivity)]
        exact inv_anti₀ (Real.rpow_pos_of_pos (by positivity) (5 / 2))
          (Real.rpow_le_rpow (by positivity) (by nlinarith [mul_pos hα hhR]) (by norm_num))
      gcongr
    have hAl_le : Al' ≤ T₀ / ((w : ℝ) * (R' : ℝ)) := by
      unfold Al'; exact div_le_div_of_nonneg_left hT₀.le (by positivity) (by nlinarith)
    have hAr_le : Ar' ≤ M₂ * (ν₂ : ℝ) / (R' : ℝ) := by
      unfold Ar'; exact div_le_div_of_nonneg_left (by positivity) hR'_R hR'_le
    have hAk_le : Ak' ≤ (F₂ / ((h₂ : ℝ) * (ν : ℝ))) * (ν₁ : ℝ) / (R' : ℝ) := by
      unfold Ak'; exact div_le_div_of_nonneg_left (by positivity) hR'_R hR'_le
    have hl_le (l' : ℤ) :
        (if l' = 0 then (0 : ℝ) else
          (1 + (T₀ / ((w : ℝ) * (R' : ℝ))) * |(l' : ℝ)|) ^ (-(3 / 2 : ℝ)) *
            ∑' r : ℤ, if r = 0 then (0 : ℝ) else
              ∑' k : ℤ, if k = 0 then (0 : ℝ) else
                let N_c : ℤ := ((ν₁ : ℤ) * k) * (w : ℤ) * ((ν₂ : ℤ) * r) * (c₀ : ℤ) - l' * (B_f : ℤ) * σ * (ν : ℤ)
                if N_c ≠ 0 ∧ (R' : ℤ) ∣ N_c then
                  (1 + (M₂ * (ν₂ : ℝ) / (R' : ℝ)) * |(r : ℝ)|)⁻¹ ^ 4 *
                    (1 + ((F₂ / ((h₂ : ℝ) * (ν : ℝ))) * (ν₁ : ℝ) / (R' : ℝ)) * |(k : ℝ)|)⁻¹ ^ 4
                else 0) ≤
        (if l' = 0 then (0 : ℝ) else (1 + Al' * |(l' : ℝ)|) ^ (-(3 / 2 : ℝ)) *
          ∑' r : ℤ, if r = 0 then (0 : ℝ) else ∑' k : ℤ, r2c25DyadTk Ar' Ak' w ν ν₁ c₀ B_f σ R' l' r k) := by
      by_cases hl' : l' = 0
      · simp [hl']
      · rw [ite_eq_right hl', ite_eq_right hl']
        have hdec_l : (1 + (T₀ / ((w : ℝ) * (R' : ℝ))) * |(l' : ℝ)|) ^ (-(3 / 2 : ℝ)) ≤
            (1 + Al' * |(l' : ℝ)|) ^ (-(3 / 2 : ℝ)) := by
          rw [Real.rpow_neg (by positivity), Real.rpow_neg (by positivity)]
          exact inv_anti₀ (Real.rpow_pos_of_pos (by positivity) (3 / 2))
            (Real.rpow_le_rpow (by positivity) (by nlinarith [abs_nonneg (l' : ℝ)]) (by norm_num))
        have hr_le (r : ℤ) :
            (if r = 0 then (0 : ℝ) else ∑' k : ℤ, if k = 0 then (0 : ℝ) else
              let N_c : ℤ := ((ν₁ : ℤ) * k) * (w : ℤ) * ((ν₂ : ℤ) * r) * (c₀ : ℤ) - l' * (B_f : ℤ) * σ * (ν : ℤ)
              if N_c ≠ 0 ∧ (R' : ℤ) ∣ N_c then
                (1 + (M₂ * (ν₂ : ℝ) / (R' : ℝ)) * |(r : ℝ)|)⁻¹ ^ 4 *
                  (1 + ((F₂ / ((h₂ : ℝ) * (ν : ℝ))) * (ν₁ : ℝ) / (R' : ℝ)) * |(k : ℝ)|)⁻¹ ^ 4
              else 0) ≤
            (if r = 0 then (0 : ℝ) else ∑' k : ℤ, r2c25DyadTk Ar' Ak' w ν ν₁ c₀ B_f σ R' l' r k) := by
          by_cases hr : r = 0
          · simp [hr]
          · rw [ite_eq_right hr, ite_eq_right hr]
            have hk_le (k : ℤ) :
                (if k = 0 then (0 : ℝ) else
                  let N_c : ℤ := ((ν₁ : ℤ) * k) * (w : ℤ) * ((ν₂ : ℤ) * r) * (c₀ : ℤ) - l' * (B_f : ℤ) * σ * (ν : ℤ)
                  if N_c ≠ 0 ∧ (R' : ℤ) ∣ N_c then
                    (1 + (M₂ * (ν₂ : ℝ) / (R' : ℝ)) * |(r : ℝ)|)⁻¹ ^ 4 *
                      (1 + ((F₂ / ((h₂ : ℝ) * (ν : ℝ))) * (ν₁ : ℝ) / (R' : ℝ)) * |(k : ℝ)|)⁻¹ ^ 4
                  else 0) ≤ r2c25DyadTk Ar' Ak' w ν ν₁ c₀ B_f σ R' l' r k := by
              unfold r2c25DyadTk; dsimp only
              by_cases hk : k = 0
              · simp [hk]
              · rw [ite_eq_right hk, ite_eq_right hk]
                split_ifs
                · have h4r : (1 + Ar' * |(r : ℝ)|) ^ (-(4 : ℝ)) = (1 + Ar' * |(r : ℝ)|)⁻¹ ^ 4 := by
                    rw [Real.rpow_neg (by positivity), show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, inv_pow]
                  have h4k : (1 + Ak' * |(k : ℝ)|) ^ (-(4 : ℝ)) = (1 + Ak' * |(k : ℝ)|)⁻¹ ^ 4 := by
                    rw [Real.rpow_neg (by positivity), show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, inv_pow]
                  rw [h4r, h4k]
                  have h1 : (1 + (M₂ * (ν₂ : ℝ) / (R' : ℝ)) * |(r : ℝ)|)⁻¹ ≤ (1 + Ar' * |(r : ℝ)|)⁻¹ :=
                    inv_anti₀ (by positivity) (add_le_add le_rfl (mul_le_mul_of_nonneg_right hAr_le (abs_nonneg (r : ℝ))))
                  have h2 : (1 + ((F₂ / ((h₂ : ℝ) * (ν : ℝ))) * (ν₁ : ℝ) / (R' : ℝ)) * |(k : ℝ)|)⁻¹ ≤
                      (1 + Ak' * |(k : ℝ)|)⁻¹ :=
                    inv_anti₀ (by positivity) (add_le_add le_rfl (mul_le_mul_of_nonneg_right hAk_le (abs_nonneg (k : ℝ))))
                  exact mul_le_mul (pow_le_pow_left₀ (by positivity) h1 4)
                    (pow_le_pow_left₀ (by positivity) h2 4) (by positivity) (by positivity)
                · exact le_rfl
            have hs_lk := Summable.of_nonneg_of_le (fun k => by dsimp only; split_ifs <;> positivity) hk_le (hT_k_summ R' l' r)
            exact hs_lk.tsum_le_tsum hk_le (hT_k_summ R' l' r)
        have hs_lr := Summable.of_nonneg_of_le (fun r => by split_ifs <;> [exact le_rfl; exact tsum_nonneg fun k => by dsimp only; split_ifs <;> positivity]) hr_le (hT_r_summ R' l')
        exact mul_le_mul hdec_l (hs_lr.tsum_le_tsum hr_le (hT_r_summ R' l'))
          (tsum_nonneg fun r => by split_ifs <;> [exact le_rfl; exact tsum_nonneg fun k => by dsimp only; split_ifs <;> positivity]) (by positivity)
    have hs_ll := Summable.of_nonneg_of_le (fun l' => by split_ifs <;> [exact le_rfl; exact mul_nonneg (by positivity) (tsum_nonneg fun r => by split_ifs <;> [exact le_rfl; exact tsum_nonneg fun k => by dsimp only; split_ifs <;> positivity])]) hl_le (hT_l_summ R')
    exact mul_le_mul hP_le (hs_ll.tsum_le_tsum hl_le (hT_l_summ R'))
      (tsum_nonneg fun l' => by split_ifs <;> [exact le_rfl; exact mul_nonneg (by positivity) (tsum_nonneg fun r => by split_ifs <;> [exact le_rfl; exact tsum_nonneg fun k => by dsimp only; split_ifs <;> positivity])]) hPU_nn
  have hswap_Ico :
      (∑ R' ∈ Finset.Ico (2 ^ j) (2 ^ (j + 1)),
          ∑' l' : ℤ, if l' = 0 then (0 : ℝ) else
            (1 + Al' * |(l' : ℝ)|) ^ (-(3 / 2 : ℝ)) *
              ∑' r : ℤ, if r = 0 then (0 : ℝ) else ∑' k : ℤ, r2c25DyadTk Ar' Ak' w ν ν₁ c₀ B_f σ R' l' r k) =
      ∑' l' : ℤ, if l' = 0 then (0 : ℝ) else
        (1 + Al' * |(l' : ℝ)|) ^ (-(3 / 2 : ℝ)) *
          ∑' r : ℤ, if r = 0 then (0 : ℝ) else
            ∑' k : ℤ, ∑ R' ∈ Finset.Ico (2 ^ j) (2 ^ (j + 1)), r2c25DyadTk Ar' Ak' w ν ν₁ c₀ B_f σ R' l' r k := by
    rw [← Summable.tsum_finsetSum fun R' _ => hT_l_summ R']
    refine tsum_congr fun l' => ?_
    by_cases hl' : l' = 0
    · simp [hl']
    · simp only [ite_eq_right hl', ← Finset.mul_sum]
      refine congrArg (((1 + Al' * |(l' : ℝ)|) ^ (-(3 / 2 : ℝ))) * ·) ?_
      rw [← Summable.tsum_finsetSum fun R' _ => hT_r_summ R' l']
      refine tsum_congr fun r => ?_
      by_cases hr : r = 0
      · simp [hr]
      · simp only [ite_eq_right hr]
        rw [← Summable.tsum_finsetSum fun R' _ => hT_k_summ R' l' r]
  have htriple := r2c25_triple_sum_bound (j := j) hAl'_pos hAr'_pos hAk'_pos hw_pos hν hν₁ hc₀ hBf hσ hη hη4 hC_τ hτ
  have hmax_l : (max 1 Al'⁻¹) ^ η ≤ (2 * (w : ℝ) * max 1 T₀⁻¹) ^ η * U ^ η := by
    rw [← Real.mul_rpow (by positivity) hU_pos.le]
    refine Real.rpow_le_rpow (by positivity) (max_le ?_ ?_) hη.le
    · have hw1 : (1 : ℝ) ≤ (w : ℝ) := by exact_mod_cast hw_pos
      have hm1 : (1 : ℝ) ≤ max 1 T₀⁻¹ := le_max_left _ _
      have h2w : (1 : ℝ) ≤ 2 * (w : ℝ) := by linarith
      exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le h2w hm1) hU_ge1
    · unfold Al'; rw [inv_div, show 2 * (w : ℝ) * U / T₀ = 2 * (w : ℝ) * T₀⁻¹ * U by ring]
      gcongr; exact le_max_right _ _
  have hmax_r : (max 1 Ar'⁻¹) ^ η ≤ (2 * max 1 M₂⁻¹) ^ η * U ^ η := by
    rw [← Real.mul_rpow (by positivity) hU_pos.le]
    refine Real.rpow_le_rpow (by positivity) (max_le ?_ ?_) hη.le
    · have hm1 : (1 : ℝ) ≤ max 1 M₂⁻¹ := le_max_left _ _
      exact one_le_mul_of_one_le_of_one_le (by linarith) hU_ge1
    · unfold Ar'; rw [inv_div]
      have hν2_1 : (1 : ℝ) ≤ (ν₂ : ℝ) := by exact_mod_cast hν₂_pos
      calc 2 * U / (M₂ * (ν₂ : ℝ)) ≤ 2 * U / M₂ := div_le_div_of_nonneg_left (by positivity) hM₂ (le_mul_of_one_le_right hM₂.le hν2_1)
        _ = 2 * M₂⁻¹ * U := by ring
        _ ≤ 2 * max 1 M₂⁻¹ * U := by gcongr; exact le_max_right _ _
  have hmax_k : (max 1 Ak'⁻¹) ^ η ≤ (2 * (h₂ : ℝ) * (ν : ℝ) * max 1 F₂⁻¹) ^ η * U ^ η := by
    rw [← Real.mul_rpow (by positivity) hU_pos.le]
    refine Real.rpow_le_rpow (by positivity) (max_le ?_ ?_) hη.le
    · have hh2_1 : (1 : ℝ) ≤ (h₂ : ℝ) := by exact_mod_cast (by omega : 1 ≤ h₂)
      have hν_1 : (1 : ℝ) ≤ (ν : ℝ) := by exact_mod_cast hν_pos
      have hm1 : (1 : ℝ) ≤ max 1 F₂⁻¹ := le_max_left _ _
      have h2h : (1 : ℝ) ≤ 2 * (h₂ : ℝ) := by linarith
      exact one_le_mul_of_one_le_of_one_le
        (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le h2h hν_1) hm1) hU_ge1
    · unfold Ak'; rw [inv_div]
      have hν1_1 : (1 : ℝ) ≤ (ν₁ : ℝ) := by exact_mod_cast hν₁_pos
      have hden : F₂ / ((h₂ : ℝ) * (ν : ℝ)) ≤ F₂ / ((h₂ : ℝ) * (ν : ℝ)) * (ν₁ : ℝ) :=
        le_mul_of_one_le_right (by positivity) hν1_1
      calc 2 * U / (F₂ / ((h₂ : ℝ) * (ν : ℝ)) * (ν₁ : ℝ))
          ≤ 2 * U / (F₂ / ((h₂ : ℝ) * (ν : ℝ))) := div_le_div_of_nonneg_left (by positivity) (by positivity) hden
        _ = 2 * (h₂ : ℝ) * (ν : ℝ) * F₂⁻¹ * U := by field_simp [hF₂.ne', hh₂R.ne', hνR.ne']
        _ ≤ 2 * (h₂ : ℝ) * (ν : ℝ) * max 1 F₂⁻¹ * U := by gcongr; exact le_max_right _ _
  have hU_pow : U ^ 2 * (U ^ η * U ^ η * U ^ η) = U ^ (2 + 3 * η) := by
    rw [← Real.rpow_two, ← Real.rpow_add hU_pos, ← Real.rpow_add hU_pos, ← Real.rpow_add hU_pos]
    congr 1; ring
  have halg :
      P_U * (C_τ * ((ν : ℝ) * ((w : ℝ) * (c₀ : ℝ) + (B_f : ℝ))) ^ η *
        (132 * ((2 * (w : ℝ) * max 1 T₀⁻¹) ^ η * U ^ η) / Al') *
        (132 * ((2 * max 1 M₂⁻¹) ^ η * U ^ η) / Ar') *
        (132 * ((2 * (h₂ : ℝ) * (ν : ℝ) * max 1 F₂⁻¹) ^ η * U ^ η) / Ak')) =
      (576 * 8 * 132 ^ 3 * C_τ *
        ((ν : ℝ) * ((w : ℝ) * (c₀ : ℝ) + (B_f : ℝ))) ^ η *
        (2 * (w : ℝ) * max 1 T₀⁻¹) ^ η *
        (2 * max 1 M₂⁻¹) ^ η *
        (2 * (h₂ : ℝ) * (ν : ℝ) * max 1 F₂⁻¹) ^ η / (ν : ℝ)) *
      (U ^ (2 + 3 * η) * (1 + (α_R * (h : ℝ)) * U) ^ (-(5 / 2 : ℝ))) := by
    rw [← hU_pow]
    unfold P_U Al' Ar' Ak'
    have hh_wh : (h : ℝ) = (w : ℝ) * (h_l : ℝ) := by exact_mod_cast hwh_eq.symm
    have hν_eq : (ν : ℝ) = (ν₁ : ℝ) * (ν₂ : ℝ) := by exact_mod_cast hν₁₂_eq.symm
    have hcancel : (T₀ / ((h : ℝ) * U)) * (576 * (h_l : ℝ) * M₂ * (F₂ / ((h₂ : ℝ) * (ν : ℝ)))) *
        (132 / (T₀ / (2 * (w : ℝ) * U))) * (132 / (M₂ * (ν₂ : ℝ) / (2 * U))) *
        (132 / (F₂ / ((h₂ : ℝ) * (ν : ℝ)) * (ν₁ : ℝ) / (2 * U))) =
        (576 * 8 * 132 ^ 3 / (ν : ℝ)) * U ^ 2 := by
      rw [hh_wh]
      field_simp [hT₀.ne', hwR.ne', hhlR.ne', hU_pos.ne', hM₂.ne', hF₂.ne', hh₂R.ne', hνR.ne', hν₁R.ne', hν₂R.ne']
      rw [hν_eq]; ring
    calc (T₀ / ((h : ℝ) * U)) * (1 + α_R * (h : ℝ) * U) ^ (-(5 / 2 : ℝ)) *
          (576 * (h_l : ℝ) * M₂ * (F₂ / ((h₂ : ℝ) * (ν : ℝ)))) *
          (C_τ * ((ν : ℝ) * ((w : ℝ) * (c₀ : ℝ) + (B_f : ℝ))) ^ η *
            (132 * ((2 * (w : ℝ) * max 1 T₀⁻¹) ^ η * U ^ η) / (T₀ / (2 * (w : ℝ) * U))) *
            (132 * ((2 * max 1 M₂⁻¹) ^ η * U ^ η) / (M₂ * (ν₂ : ℝ) / (2 * U))) *
            (132 * ((2 * (h₂ : ℝ) * (ν : ℝ) * max 1 F₂⁻¹) ^ η * U ^ η) /
              (F₂ / ((h₂ : ℝ) * (ν : ℝ)) * (ν₁ : ℝ) / (2 * U))))
        = ((T₀ / ((h : ℝ) * U)) * (576 * (h_l : ℝ) * M₂ * (F₂ / ((h₂ : ℝ) * (ν : ℝ)))) *
            (132 / (T₀ / (2 * (w : ℝ) * U))) * (132 / (M₂ * (ν₂ : ℝ) / (2 * U))) *
            (132 / (F₂ / ((h₂ : ℝ) * (ν : ℝ)) * (ν₁ : ℝ) / (2 * U)))) *
          (C_τ * ((ν : ℝ) * ((w : ℝ) * (c₀ : ℝ) + (B_f : ℝ))) ^ η *
            (2 * (w : ℝ) * max 1 T₀⁻¹) ^ η * (2 * max 1 M₂⁻¹) ^ η * (2 * (h₂ : ℝ) * (ν : ℝ) * max 1 F₂⁻¹) ^ η *
            (U ^ η * U ^ η * U ^ η) * (1 + α_R * (h : ℝ) * U) ^ (-(5 / 2 : ℝ))) := by ring
      _ = ((576 * 8 * 132 ^ 3 / (ν : ℝ)) * U ^ 2) * _ := by rw [hcancel]
      _ = _ := by ring
  calc (∑ R' ∈ Finset.Ico (2 ^ j) (2 ^ (j + 1)), r2c25Term T₀ α_R F₂ M₂ h₁ h₂ w ν ν₁ c₀ B_f σ R')
      ≤ ∑ R' ∈ Finset.Ico (2 ^ j) (2 ^ (j + 1)), P_U * ∑' l' : ℤ, if l' = 0 then (0 : ℝ) else
          (1 + Al' * |(l' : ℝ)|) ^ (-(3 / 2 : ℝ)) *
            ∑' r : ℤ, if r = 0 then (0 : ℝ) else ∑' k : ℤ, r2c25DyadTk Ar' Ak' w ν ν₁ c₀ B_f σ R' l' r k :=
        Finset.sum_le_sum hmono_R'
    _ = P_U * ∑ R' ∈ Finset.Ico (2 ^ j) (2 ^ (j + 1)), ∑' l' : ℤ, _ := by rw [← Finset.mul_sum]
    _ = P_U * ∑' l' : ℤ, if l' = 0 then (0 : ℝ) else (1 + Al' * |(l' : ℝ)|) ^ (-(3 / 2 : ℝ)) *
          ∑' r : ℤ, if r = 0 then (0 : ℝ) else
            ∑' k : ℤ, ∑ R' ∈ Finset.Ico (2 ^ j) (2 ^ (j + 1)), r2c25DyadTk Ar' Ak' w ν ν₁ c₀ B_f σ R' l' r k := by
        rw [hswap_Ico]
    _ ≤ P_U * (C_τ * ((ν : ℝ) * ((w : ℝ) * (c₀ : ℝ) + (B_f : ℝ))) ^ η *
          (132 * (max 1 Al'⁻¹) ^ η / Al') * (132 * (max 1 Ar'⁻¹) ^ η / Ar') *
          (132 * (max 1 Ak'⁻¹) ^ η / Ak')) := mul_le_mul_of_nonneg_left htriple hPU_nn
    _ ≤ P_U * (C_τ * ((ν : ℝ) * ((w : ℝ) * (c₀ : ℝ) + (B_f : ℝ))) ^ η *
          (132 * ((2 * (w : ℝ) * max 1 T₀⁻¹) ^ η * U ^ η) / Al') *
          (132 * ((2 * max 1 M₂⁻¹) ^ η * U ^ η) / Ar') *
          (132 * ((2 * (h₂ : ℝ) * (ν : ℝ) * max 1 F₂⁻¹) ^ η * U ^ η) / Ak')) := by gcongr
    _ = _ := halg

/-- **Case 2.5 (`l ≠ 0`, `r₂ ≠ 0`, `k_f ≠ 0`, `N_c ≠ 0`)**: full `R`-summation via dyadic
majorization (`summable_and_tsum_le_of_dyadic`) and `tsum_dyadic_rpow_decay`. -/
theorem range2_case25_sum {T₀ α_R F₂ M₂ : ℝ} {h₁ h₂ w ν ν₁ c₀ B_f : ℕ} {σ : ℤ}
    (hT₀ : 0 < T₀) (hα : 0 < α_R) (hF₂ : 0 < F₂) (hM₂ : 0 < M₂)
    (hh₁ : 1 ≤ h₁) (hh₂ : 1 ≤ h₂) (hw : w ∣ h₁ * h₂) (hν : 1 ≤ ν) (hν₁ : ν₁ ∣ ν)
    (hc₀ : 1 ≤ c₀) (hBf : 1 ≤ B_f) (hσ : |σ| = 1)
    {η C_τ : ℝ} (hη : 0 < η) (hη12 : 3 * η ≤ 1 / 4) (hC_τ : 0 < C_τ)
    (hτ : ∀ n : ℕ, 1 ≤ n → (n.divisors.card : ℝ) ≤ C_τ * (n : ℝ) ^ η) :
    let h := h₁ * h₂
    let h_l := h / w
    let ν₂ := ν / ν₁
    let f : ℕ → ℝ := fun R =>
      if R ≠ 0 ∧ h ∣ R ∧ ν ∣ R / h then
        let R' := R / h
        (T₀ / (R : ℝ)) * (1 + α_R * (R : ℝ)) ^ (-(5 / 2 : ℝ)) *
          (576 * (h_l : ℝ) * M₂ * (F₂ / ((h₂ : ℝ) * (ν : ℝ)))) *
            ∑' l : ℤ, if l ≠ 0 ∧ ((h_l : ℕ) : ℤ) ∣ l then
              (1 + (T₀ / (R : ℝ)) * |(l : ℝ)|) ^ (-(3 / 2 : ℝ)) *
                ∑' r₂'' : ℤ, if r₂'' = 0 then (0 : ℝ) else
                  ∑' k_f' : ℤ, if k_f' = 0 then (0 : ℝ) else
                    let N_c : ℤ := ((ν₁ : ℤ) * k_f') * (w : ℤ) * ((ν₂ : ℤ) * r₂'') * (c₀ : ℤ) -
                      (l / (h_l : ℤ)) * (B_f : ℤ) * σ * (ν : ℤ)
                    if N_c ≠ 0 ∧ (R' : ℤ) ∣ N_c then
                      (1 + (M₂ * (ν₂ : ℝ) / (R' : ℝ)) * |(r₂'' : ℝ)|)⁻¹ ^ 4 *
                        (1 + ((F₂ / ((h₂ : ℝ) * (ν : ℝ))) * (ν₁ : ℝ) / (R' : ℝ)) * |(k_f' : ℝ)|)⁻¹ ^ 4
                    else 0
            else 0
      else 0
    Summable f ∧
      (∑' R : ℕ, f R) ≤
        680000000000 * C_τ *
          ((ν : ℝ) * ((w : ℝ) * (c₀ : ℝ) + (B_f : ℝ))) ^ η *
          (2 * (w : ℝ) * max 1 T₀⁻¹) ^ η *
          (2 * max 1 M₂⁻¹) ^ η *
          (2 * (h₂ : ℝ) * (ν : ℝ) * max 1 F₂⁻¹) ^ η *
          (max 1 α_R⁻¹) ^ (3 * η) /
          (α_R ^ 2 * (h₁ : ℝ) ^ 2 * (h₂ : ℝ) ^ 2 * (ν : ℝ)) := by
  intro h h_l ν₂ f
  have hh_pos : 0 < h := Nat.mul_pos (by omega) (by omega)
  have hw_pos : 0 < w := Nat.pos_of_dvd_of_pos hw hh_pos
  have hhl_pos : 0 < h_l := Nat.div_pos (Nat.le_of_dvd hh_pos hw) hw_pos
  have hwh_eq : w * h_l = h := Nat.mul_div_cancel' hw
  have hν_pos : 0 < ν := by omega
  have hh₁R : (0 : ℝ) < (h₁ : ℝ) := by exact_mod_cast (by omega : 0 < h₁)
  have hh₂R : (0 : ℝ) < (h₂ : ℝ) := by exact_mod_cast (by omega : 0 < h₂)
  have hhR : (0 : ℝ) < (h : ℝ) := by exact_mod_cast hh_pos
  have hwR : (0 : ℝ) < (w : ℝ) := by exact_mod_cast hw_pos
  have hhlR : (0 : ℝ) < (h_l : ℝ) := by exact_mod_cast hhl_pos
  have hνR : (0 : ℝ) < (ν : ℝ) := by exact_mod_cast hν_pos
  let g := r2c25Term T₀ α_R F₂ M₂ h₁ h₂ w ν ν₁ c₀ B_f σ
  have hf_le_g (R : ℕ) : f R ≤ if R ≠ 0 ∧ h ∣ R then g (R / h) else 0 := by
    unfold f
    by_cases hc : R ≠ 0 ∧ h ∣ R ∧ ν ∣ R / h
    · rw [ite_eq_left hc, ite_eq_left ⟨hc.1, hc.2.1⟩]
      dsimp only
      set R' := R / h
      have hR'_pos : 0 < R' := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hc.1) hc.2.1) hh_pos
      have hReq : (R : ℝ) = (h : ℝ) * (R' : ℝ) := by exact_mod_cast (Nat.mul_div_cancel' hc.2.1).symm
      unfold g r2c25Term; rw [ite_eq_right hR'_pos.ne', ← hReq]
      refine le_of_eq (congrArg
        ((T₀ / (R : ℝ)) * (1 + α_R * (R : ℝ)) ^ (-(5 / 2 : ℝ)) *
          (576 * (h_l : ℝ) * M₂ * (F₂ / ((h₂ : ℝ) * (ν : ℝ)))) * ·) ?_)
      have hstep :
          (∑' l : ℤ, if l ≠ 0 ∧ ((h_l : ℕ) : ℤ) ∣ l then
              (1 + (T₀ / (R : ℝ)) * |(l : ℝ)|) ^ (-(3 / 2 : ℝ)) *
                ∑' r₂'' : ℤ, if r₂'' = 0 then (0 : ℝ) else
                  ∑' k_f' : ℤ, if k_f' = 0 then (0 : ℝ) else
                    let N_c : ℤ := ((ν₁ : ℤ) * k_f') * (w : ℤ) * ((ν₂ : ℤ) * r₂'') * (c₀ : ℤ) -
                      (l / (h_l : ℤ)) * (B_f : ℤ) * σ * (ν : ℤ)
                    if N_c ≠ 0 ∧ (R' : ℤ) ∣ N_c then
                      (1 + (M₂ * (ν₂ : ℝ) / (R' : ℝ)) * |(r₂'' : ℝ)|)⁻¹ ^ 4 *
                        (1 + ((F₂ / ((h₂ : ℝ) * (ν : ℝ))) * (ν₁ : ℝ) / (R' : ℝ)) * |(k_f' : ℝ)|)⁻¹ ^ 4
                    else 0
            else 0) =
          ∑' l : ℤ, if l ≠ 0 ∧ ((h_l : ℕ) : ℤ) ∣ l then
            (1 + (T₀ / ((w : ℝ) * (R' : ℝ))) * |((l / (h_l : ℤ) : ℤ) : ℝ)|) ^ (-(3 / 2 : ℝ)) *
              ∑' r₂'' : ℤ, if r₂'' = 0 then (0 : ℝ) else
                ∑' k_f' : ℤ, if k_f' = 0 then (0 : ℝ) else
                  let N_c : ℤ := ((ν₁ : ℤ) * k_f') * (w : ℤ) * ((ν₂ : ℤ) * r₂'') * (c₀ : ℤ) -
                    (l / (h_l : ℤ)) * (B_f : ℤ) * σ * (ν : ℤ)
                  if N_c ≠ 0 ∧ (R' : ℤ) ∣ N_c then
                    (1 + (M₂ * (ν₂ : ℝ) / (R' : ℝ)) * |(r₂'' : ℝ)|)⁻¹ ^ 4 *
                      (1 + ((F₂ / ((h₂ : ℝ) * (ν : ℝ))) * (ν₁ : ℝ) / (R' : ℝ)) * |(k_f' : ℝ)|)⁻¹ ^ 4
                  else 0
          else 0 := by
        refine tsum_congr fun l => ?_
        by_cases hl : l ≠ 0 ∧ ((h_l : ℕ) : ℤ) ∣ l
        · rw [ite_eq_left hl, ite_eq_left hl]
          have hleq : (l : ℝ) = (h_l : ℝ) * ((l / (h_l : ℤ) : ℤ) : ℝ) := by
            exact_mod_cast (Int.mul_ediv_cancel' hl.2).symm
          have hR_wh : (R : ℝ) = (w : ℝ) * (h_l : ℝ) * (R' : ℝ) := by
            rw [hReq, show (h : ℝ) = (w : ℝ) * (h_l : ℝ) by exact_mod_cast hwh_eq.symm]
          have hfrac : (T₀ / (R : ℝ)) * |(l : ℝ)| = (T₀ / ((w : ℝ) * (R' : ℝ))) * |((l / (h_l : ℤ) : ℤ) : ℝ)| := by
            rw [hleq, hR_wh, abs_mul, abs_of_pos hhlR]
            field_simp [hwR.ne', hhlR.ne', (by exact_mod_cast hR'_pos : (0 : ℝ) < (R' : ℝ)).ne']
          rw [hfrac]
        · rw [ite_eq_right hl, ite_eq_right hl]
      rw [hstep]
      exact tsum_int_ne_zero_dvd_eq (f := fun l' =>
        (1 + (T₀ / ((w : ℝ) * (R' : ℝ))) * |(l' : ℝ)|) ^ (-(3 / 2 : ℝ)) *
          ∑' r₂'' : ℤ, if r₂'' = 0 then (0 : ℝ) else
            ∑' k_f' : ℤ, if k_f' = 0 then (0 : ℝ) else
              let N_c : ℤ := ((ν₁ : ℤ) * k_f') * (w : ℤ) * ((ν₂ : ℤ) * r₂'') * (c₀ : ℤ) -
                l' * (B_f : ℤ) * σ * (ν : ℤ)
              if N_c ≠ 0 ∧ (R' : ℤ) ∣ N_c then
                (1 + (M₂ * (ν₂ : ℝ) / (R' : ℝ)) * |(r₂'' : ℝ)|)⁻¹ ^ 4 *
                  (1 + ((F₂ / ((h₂ : ℝ) * (ν : ℝ))) * (ν₁ : ℝ) / (R' : ℝ)) * |(k_f' : ℝ)|)⁻¹ ^ 4
              else 0) hhl_pos
    · rw [ite_eq_right hc]
      split_ifs
      · unfold g r2c25Term; split_ifs
        · exact le_rfl
        · exact mul_nonneg (by positivity) (tsum_nonneg fun l' => by
            split_ifs
            · exact le_rfl
            · exact mul_nonneg (by positivity) (tsum_nonneg fun r => by
                split_ifs <;> [exact le_rfl; exact tsum_nonneg fun k => by dsimp only; split_ifs <;> positivity]))
      · exact le_rfl
  set K_dyad : ℝ := 576 * 8 * 132 ^ 3 * C_τ *
      ((ν : ℝ) * ((w : ℝ) * (c₀ : ℝ) + (B_f : ℝ))) ^ η *
      (2 * (w : ℝ) * max 1 T₀⁻¹) ^ η *
      (2 * max 1 M₂⁻¹) ^ η *
      (2 * (h₂ : ℝ) * (ν : ℝ) * max 1 F₂⁻¹) ^ η / (ν : ℝ)
  have hKdyad_nn : 0 ≤ K_dyad := by unfold K_dyad; positivity
  have hdyad_summ : Summable (fun j : ℕ =>
      K_dyad * (((2 ^ j : ℕ) : ℝ) ^ (2 + 3 * η) * (1 + (α_R * (h : ℝ)) * ((2 ^ j : ℕ) : ℝ)) ^ (-(5 / 2 : ℝ)))) := by
    have hgeom : Summable (fun j : ℕ => ((2 : ℝ) ^ (-(1 / 4 : ℝ))) ^ j) := by
      refine summable_geometric_of_lt_one (by positivity) ?_
      rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
      exact inv_lt_one_of_one_lt₀ (Real.one_lt_rpow (by norm_num) (by norm_num))
    refine (Summable.of_nonneg_of_le (fun _ => by positivity) (fun j => ?_)
      (hgeom.mul_left ((α_R * (h : ℝ)) ^ (-(5 / 2 : ℝ))))).mul_left K_dyad
    have h2j : (0 : ℝ) < ((2 ^ j : ℕ) : ℝ) := by positivity
    have h1 : (1 + (α_R * (h : ℝ)) * ((2 ^ j : ℕ) : ℝ)) ^ (-(5 / 2 : ℝ)) ≤
        ((α_R * (h : ℝ)) * ((2 ^ j : ℕ) : ℝ)) ^ (-(5 / 2 : ℝ)) := by
      rw [Real.rpow_neg (by positivity), Real.rpow_neg (by positivity)]
      exact inv_anti₀ (Real.rpow_pos_of_pos (by positivity) (5 / 2))
        (Real.rpow_le_rpow (by positivity) (by linarith) (by norm_num))
    calc ((2 ^ j : ℕ) : ℝ) ^ (2 + 3 * η) * (1 + (α_R * (h : ℝ)) * ((2 ^ j : ℕ) : ℝ)) ^ (-(5 / 2 : ℝ))
        ≤ ((2 ^ j : ℕ) : ℝ) ^ (2 + 3 * η) * ((α_R * (h : ℝ)) * ((2 ^ j : ℕ) : ℝ)) ^ (-(5 / 2 : ℝ)) := by gcongr
      _ = (α_R * (h : ℝ)) ^ (-(5 / 2 : ℝ)) * ((2 ^ j : ℕ) : ℝ) ^ (3 * η - 1 / 2) := by
          rw [Real.mul_rpow (by positivity) h2j.le]
          calc ((2 ^ j : ℕ) : ℝ) ^ (2 + 3 * η) * ((α_R * (h : ℝ)) ^ (-(5 / 2 : ℝ)) * ((2 ^ j : ℕ) : ℝ) ^ (-(5 / 2 : ℝ)))
              = (α_R * (h : ℝ)) ^ (-(5 / 2 : ℝ)) * (((2 ^ j : ℕ) : ℝ) ^ (2 + 3 * η) * ((2 ^ j : ℕ) : ℝ) ^ (-(5 / 2 : ℝ))) := by ring
            _ = (α_R * (h : ℝ)) ^ (-(5 / 2 : ℝ)) * ((2 ^ j : ℕ) : ℝ) ^ (3 * η - 1 / 2) := by
                rw [← Real.rpow_add h2j]; congr 2; ring
      _ ≤ (α_R * (h : ℝ)) ^ (-(5 / 2 : ℝ)) * ((2 ^ j : ℕ) : ℝ) ^ (-(1 / 4 : ℝ)) := by
          gcongr
          · exact_mod_cast Nat.one_le_pow j 2 (by omega)
          · linarith
      _ = (α_R * (h : ℝ)) ^ (-(5 / 2 : ℝ)) * ((2 : ℝ) ^ (-(1 / 4 : ℝ))) ^ j := by
          congr 1
          rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
            ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), mul_comm]
  have hg_nn (R' : ℕ) : 0 ≤ g R' := by
    unfold g r2c25Term; split_ifs
    · exact le_rfl
    · exact mul_nonneg (by positivity) (tsum_nonneg fun l' => by
        split_ifs
        · exact le_rfl
        · exact mul_nonneg (by positivity) (tsum_nonneg fun r => by
            split_ifs <;> [exact le_rfl; exact tsum_nonneg fun k => by dsimp only; split_ifs <;> positivity]))
  obtain ⟨hg_summ, hg_le⟩ := summable_and_tsum_le_of_dyadic (by simp [g, r2c25Term]) hg_nn
    (fun _ => by positivity) hdyad_summ fun j =>
      r2c25_dyadic_block_bound (j := j) hT₀ hα hF₂ hM₂ hh₁ hh₂ hw hν hν₁ hc₀ hBf hσ hη (by linarith) hC_τ hτ
  have hg_pull_summ : Summable (fun R : ℕ => if R ≠ 0 ∧ h ∣ R then g (R / h) else 0) := by
    have hinj : Function.Injective (fun R' : ℕ => h * R') := mul_right_injective₀ hh_pos.ne'
    rw [← hinj.summable_iff (fun R hR => by
      by_cases hc : R ≠ 0 ∧ h ∣ R
      · rcases hc.2 with ⟨R', rfl⟩; exact absurd ⟨R', rfl⟩ hR
      · exact ite_eq_right hc)]
    exact hg_summ.congr fun R' => by
      dsimp only [Function.comp_apply]
      rcases eq_or_ne R' 0 with rfl | hR'
      · simp [g, r2c25Term]
      · have hcond : h * R' ≠ 0 ∧ h ∣ h * R' :=
          ⟨(Nat.mul_pos hh_pos (Nat.pos_of_ne_zero hR')).ne', dvd_mul_right h R'⟩
        rw [ite_eq_left hcond, Nat.mul_div_right R' hh_pos]
  have hf_nn (R : ℕ) : 0 ≤ f R := by
    unfold f; split_ifs
    · exact mul_nonneg (by positivity) (tsum_nonneg fun l => by
        split_ifs
        · exact mul_nonneg (by positivity) (tsum_nonneg fun r => by
            split_ifs <;> [exact le_rfl; exact tsum_nonneg fun k => by dsimp only; split_ifs <;> positivity])
        · exact le_rfl)
    · exact le_rfl
  have hf_summ : Summable f := Summable.of_nonneg_of_le hf_nn hf_le_g hg_pull_summ
  refine ⟨hf_summ, ?_⟩
  have htsum_eq : (∑' R : ℕ, if R ≠ 0 ∧ h ∣ R then g (R / h) else 0) = ∑' R' : ℕ, g R' := by
    rw [tsum_nat_dvd_eq (f := g) hh_pos]
    refine tsum_congr fun R' => ?_
    rcases eq_or_ne R' 0 with rfl | hR'
    · simp [g, r2c25Term]
    · rw [ite_eq_right hR']
  have hdyad_bd := tsum_dyadic_rpow_decay (η := 3 * η) (α := α_R * (h : ℝ)) (by linarith) hη12 (by positivity)
  have hmax_α : max 1 (α_R * (h : ℝ))⁻¹ ≤ max 1 α_R⁻¹ := by
    have hh1 : (1 : ℝ) ≤ (h : ℝ) := by exact_mod_cast hh_pos
    exact max_le_max_left 1 (inv_anti₀ hα (by nlinarith))
  have hconst : (576 * 8 * 132 ^ 3 * 64 : ℝ) ≤ 680000000000 := by norm_num
  calc (∑' R : ℕ, f R)
      ≤ ∑' R : ℕ, if R ≠ 0 ∧ h ∣ R then g (R / h) else 0 := hf_summ.tsum_le_tsum hf_le_g hg_pull_summ
    _ = ∑' R' : ℕ, g R' := htsum_eq
    _ ≤ ∑' j : ℕ, K_dyad * (((2 ^ j : ℕ) : ℝ) ^ (2 + 3 * η) * (1 + (α_R * (h : ℝ)) * ((2 ^ j : ℕ) : ℝ)) ^ (-(5 / 2 : ℝ))) := hg_le
    _ = K_dyad * ∑' j : ℕ, ((2 ^ j : ℕ) : ℝ) ^ (2 + 3 * η) * (1 + (α_R * (h : ℝ)) * ((2 ^ j : ℕ) : ℝ)) ^ (-(5 / 2 : ℝ)) := tsum_mul_left
    _ ≤ K_dyad * (64 * (max 1 α_R⁻¹) ^ (3 * η) * (α_R * (h : ℝ))⁻¹ ^ 2) := by
        gcongr; exact hdyad_bd.trans (by gcongr)
    _ = (576 * 8 * 132 ^ 3 * 64) * C_τ *
          ((ν : ℝ) * ((w : ℝ) * (c₀ : ℝ) + (B_f : ℝ))) ^ η *
          (2 * (w : ℝ) * max 1 T₀⁻¹) ^ η *
          (2 * max 1 M₂⁻¹) ^ η *
          (2 * (h₂ : ℝ) * (ν : ℝ) * max 1 F₂⁻¹) ^ η *
          (max 1 α_R⁻¹) ^ (3 * η) /
          (α_R ^ 2 * (h₁ : ℝ) ^ 2 * (h₂ : ℝ) ^ 2 * (ν : ℝ)) := by
        unfold K_dyad h; push_cast
        field_simp [hα.ne', hh₁R.ne', hh₂R.ne', hνR.ne']
    _ ≤ _ := by gcongr

end Bfi47Spec.Watt
end
