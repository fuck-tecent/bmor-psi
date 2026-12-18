import Mathlib

open Finset


theorem Conjectures.TriangleLogSaving.F065 :
∀ (B δ : ℝ), 0 ≤ B → 0 < δ →
  let τ : ℝ := min (1 / 8) (δ / 4)
  let ξ : ℝ := δ / (4 * (B + 1))
  ∀ (C1 C2 C3 : ℝ), 0 < C1 → 0 < C2 → 0 < C3 →
    ∃ C : ℝ, 0 < C ∧
      ∀ (H a M : ℕ) (ca normD : ℕ → ℝ),
        1 ≤ H → 1 ≤ a → (a : ℝ) ≤ Real.rpow (H : ℝ) B → 1 ≤ M →
        (∀ d ∈ Finset.Icc 1 M, 0 ≤ normD d) →
        (∀ d ∈ Finset.Icc 1 M, d ≤ H → normD d ≤ C1 * Real.rpow ((H : ℝ) / (d : ℝ)) (1 / 4 + τ)) →
        (∀ d ∈ Finset.Icc 1 M, H < d → normD d ≤ C2 * Real.sqrt ((H : ℝ) / (d : ℝ))) →
        (∑ d ∈ Finset.Icc 1 M, |ca d| * Real.rpow (d : ℝ) (-(1 / 4 + τ))) ≤ C3 * Real.rpow (a : ℝ) ξ →
        (∑ d ∈ Finset.Icc 1 M, |ca d| * Real.rpow (d : ℝ) (-(1 / 2 : ℝ))) ≤ C3 * Real.rpow (a : ℝ) ξ →
        (∑ d ∈ Finset.Icc 1 M, |ca d| * normD d) ^ 2 ≤ C * Real.rpow (H : ℝ) (1 / 2 + δ) := by
  intro B δ hB hδ τ ξ C1 C2 C3 hC1 hC2 hC3
  have hτ_le1 : τ ≤ 1 / 8 := min_le_left _ _
  have hτ_le2 : τ ≤ δ / 4 := min_le_right _ _
  have hτ_nonneg : 0 ≤ τ :=
    (lt_min (by norm_num : (0 : ℝ) < 1 / 8)
      (div_pos hδ (by norm_num : (0 : ℝ) < 4))).le
  have hB1 : 0 < B + 1 := by linarith
  have hξ_pos : 0 < ξ := by
    dsimp only [ξ]
    positivity
  have hKpos : 0 < (C1 + C2) * C3 := by positivity
  refine ⟨((C1 + C2) * C3) ^ 2, by positivity, ?_⟩
  intro H a M ca normD hH1 ha1 haH hM hDnonneg hleBound hgtBound hca1 hca2
  have hHpos : (0 : ℝ) < (H : ℝ) := by
    have : (1 : ℝ) ≤ (H : ℝ) := by exact_mod_cast hH1
    linarith
  have hHge1 : (1 : ℝ) ≤ (H : ℝ) := by exact_mod_cast hH1
  have hapos : (0 : ℝ) < (a : ℝ) := by
    have : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha1
    linarith
  have hdiv_rpow_eq : ∀ (x y : ℝ), 0 < x → 0 < y → ∀ r : ℝ,
      (x / y) ^ r = x ^ r * y ^ (-r) := by
    intro x y hx hy r
    rw [Real.div_rpow (le_of_lt hx) (le_of_lt hy), Real.rpow_neg (le_of_lt hy),
      div_eq_mul_inv]
  have hHpow_nonneg : 0 ≤ (H : ℝ) ^ (1 / 4 + τ) :=
    Real.rpow_nonneg (le_of_lt hHpos) _
  have hDpoint : ∀ d ∈ Finset.Icc 1 M,
      normD d ≤ (C1 + C2) * (H : ℝ) ^ (1 / 4 + τ) *
        (d : ℝ) ^ (-(1 / 4 + τ)) := by
    intro d hd
    have hdI := Finset.mem_Icc.mp hd
    have hd1 : 1 ≤ d := hdI.1
    have hdpos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
    have hdneg_nonneg : 0 ≤ (d : ℝ) ^ (-(1 / 4 + τ)) :=
      Real.rpow_nonneg (le_of_lt hdpos) _
    have hprod_nonneg : 0 ≤ (H : ℝ) ^ (1 / 4 + τ) *
        (d : ℝ) ^ (-(1 / 4 + τ)) := mul_nonneg hHpow_nonneg hdneg_nonneg
    by_cases hdH : d ≤ H
    · have hb := hleBound d hd hdH
      have heq := hdiv_rpow_eq (H : ℝ) (d : ℝ) hHpos hdpos (1 / 4 + τ)
      calc
        normD d ≤ C1 * ((H : ℝ) / (d : ℝ)) ^ (1 / 4 + τ) := hb
        _ = C1 * ((H : ℝ) ^ (1 / 4 + τ) *
              (d : ℝ) ^ (-(1 / 4 + τ))) := by rw [heq]
        _ ≤ (C1 + C2) * ((H : ℝ) ^ (1 / 4 + τ) *
              (d : ℝ) ^ (-(1 / 4 + τ))) := by
              exact mul_le_mul_of_nonneg_right (by linarith : C1 ≤ C1 + C2)
                hprod_nonneg
        _ = (C1 + C2) * (H : ℝ) ^ (1 / 4 + τ) *
              (d : ℝ) ^ (-(1 / 4 + τ)) := by ring
    · have hdHgt : H < d := by omega
      have hb := hgtBound d hd hdHgt
      have hratio_pos : 0 < (H : ℝ) / (d : ℝ) := div_pos hHpos hdpos
      have hratio_le1 : (H : ℝ) / (d : ℝ) ≤ 1 := by
        rw [div_le_one hdpos]
        exact_mod_cast (le_of_lt hdHgt)
      have hαle : (1 / 4 + τ) ≤ 1 / 2 := by linarith
      have hpowle : ((H : ℝ) / (d : ℝ)) ^ (1 / 2 : ℝ) ≤
          ((H : ℝ) / (d : ℝ)) ^ (1 / 4 + τ) :=
        Real.rpow_le_rpow_of_exponent_ge hratio_pos hratio_le1 hαle
      have heq := hdiv_rpow_eq (H : ℝ) (d : ℝ) hHpos hdpos (1 / 4 + τ)
      calc
        normD d ≤ C2 * Real.sqrt ((H : ℝ) / (d : ℝ)) := hb
        _ = C2 * (((H : ℝ) / (d : ℝ)) ^ (1 / 2 : ℝ)) := by
              rw [Real.sqrt_eq_rpow]
        _ ≤ C2 * (((H : ℝ) / (d : ℝ)) ^ (1 / 4 + τ)) :=
              mul_le_mul_of_nonneg_left hpowle (le_of_lt hC2)
        _ = C2 * ((H : ℝ) ^ (1 / 4 + τ) *
              (d : ℝ) ^ (-(1 / 4 + τ))) := by rw [heq]
        _ ≤ (C1 + C2) * ((H : ℝ) ^ (1 / 4 + τ) *
              (d : ℝ) ^ (-(1 / 4 + τ))) := by
              exact mul_le_mul_of_nonneg_right (by linarith : C2 ≤ C1 + C2)
                hprod_nonneg
        _ = (C1 + C2) * (H : ℝ) ^ (1 / 4 + τ) *
              (d : ℝ) ^ (-(1 / 4 + τ)) := by ring
  have hsum_bound :
      (∑ d ∈ Finset.Icc 1 M, |ca d| * normD d) ≤
      (C1 + C2) * (H : ℝ) ^ (1 / 4 + τ) *
        (∑ d ∈ Finset.Icc 1 M,
          |ca d| * (d : ℝ) ^ (-(1 / 4 + τ))) := by
    calc
      (∑ d ∈ Finset.Icc 1 M, |ca d| * normD d)
          ≤ ∑ d ∈ Finset.Icc 1 M,
              |ca d| * ((C1 + C2) * (H : ℝ) ^ (1 / 4 + τ) *
                (d : ℝ) ^ (-(1 / 4 + τ))) := by
              apply Finset.sum_le_sum
              intro d hd
              exact mul_le_mul_of_nonneg_left (hDpoint d hd) (abs_nonneg _)
      _ = ((C1 + C2) * (H : ℝ) ^ (1 / 4 + τ)) *
              ∑ d ∈ Finset.Icc 1 M,
                |ca d| * (d : ℝ) ^ (-(1 / 4 + τ)) := by
              rw [Finset.mul_sum]
              apply Finset.sum_congr rfl
              intro d hd
              ring
      _ = (C1 + C2) * (H : ℝ) ^ (1 / 4 + τ) *
              ∑ d ∈ Finset.Icc 1 M,
                |ca d| * (d : ℝ) ^ (-(1 / 4 + τ)) := by ring
  have hK2pos : 0 < (C1 + C2) * (H : ℝ) ^ (1 / 4 + τ) := by positivity
  have hS_le :
      (∑ d ∈ Finset.Icc 1 M, |ca d| * normD d) ≤
      (C1 + C2) * (H : ℝ) ^ (1 / 4 + τ) *
        (C3 * (a : ℝ) ^ ξ) := by
    calc
      (∑ d ∈ Finset.Icc 1 M, |ca d| * normD d)
          ≤ (C1 + C2) * (H : ℝ) ^ (1 / 4 + τ) *
              (∑ d ∈ Finset.Icc 1 M,
                |ca d| * (d : ℝ) ^ (-(1 / 4 + τ))) := hsum_bound
      _ ≤ (C1 + C2) * (H : ℝ) ^ (1 / 4 + τ) *
              (C3 * (a : ℝ) ^ ξ) := by
              exact mul_le_mul_of_nonneg_left hca1 (le_of_lt hK2pos)
  have hS_nonneg : 0 ≤ ∑ d ∈ Finset.Icc 1 M, |ca d| * normD d := by
    apply Finset.sum_nonneg
    intro d hd
    exact mul_nonneg (abs_nonneg _) (hDnonneg d hd)
  have hS_sq :
      (∑ d ∈ Finset.Icc 1 M, |ca d| * normD d) ^ 2 ≤
      (((C1 + C2) * (H : ℝ) ^ (1 / 4 + τ) *
        (C3 * (a : ℝ) ^ ξ)) ^ 2) := by
    exact pow_le_pow_left₀ hS_nonneg hS_le 2
  have hHsq : ((H : ℝ) ^ (1 / 4 + τ)) ^ 2 ≤
      (H : ℝ) ^ (1 / 2 + δ / 2) := by
    have heq : ((H : ℝ) ^ (1 / 4 + τ)) ^ 2 =
        (H : ℝ) ^ ((1 / 4 + τ) + (1 / 4 + τ)) := by
      rw [pow_two, ← Real.rpow_add hHpos (1 / 4 + τ) (1 / 4 + τ)]
    rw [heq]
    apply Real.rpow_le_rpow_of_exponent_le hHge1
    linarith
  have hξexp : B * (2 * ξ) ≤ δ / 2 := by
    dsimp only [ξ]
    field_simp [hB1.ne']
    nlinarith [hB, hδ]
  have hAsq : ((a : ℝ) ^ ξ) ^ 2 ≤ (H : ℝ) ^ (δ / 2) := by
    have heq : ((a : ℝ) ^ ξ) ^ 2 = (a : ℝ) ^ (ξ + ξ) := by
      rw [pow_two, ← Real.rpow_add hapos ξ ξ]
    have h2ξ_nonneg : 0 ≤ ξ + ξ := by linarith
    have hstep1 : (a : ℝ) ^ (ξ + ξ) ≤ ((H : ℝ) ^ B) ^ (ξ + ξ) :=
      Real.rpow_le_rpow (le_of_lt hapos) haH h2ξ_nonneg
    have hstep2 : ((H : ℝ) ^ B) ^ (ξ + ξ) =
        (H : ℝ) ^ (B * (ξ + ξ)) := by
      rw [Real.rpow_mul (le_of_lt hHpos) B (ξ + ξ)]
    have hexp_le : B * (ξ + ξ) ≤ δ / 2 := by
      have : ξ + ξ = 2 * ξ := by ring
      rw [this]
      exact hξexp
    have hstep3 : (H : ℝ) ^ (B * (ξ + ξ)) ≤ (H : ℝ) ^ (δ / 2) :=
      Real.rpow_le_rpow_of_exponent_le hHge1 hexp_le
    calc
      ((a : ℝ) ^ ξ) ^ 2 = (a : ℝ) ^ (ξ + ξ) := heq
      _ ≤ ((H : ℝ) ^ B) ^ (ξ + ξ) := hstep1
      _ = (H : ℝ) ^ (B * (ξ + ξ)) := hstep2
      _ ≤ (H : ℝ) ^ (δ / 2) := hstep3
  have hHs_nonneg : 0 ≤ (H : ℝ) ^ (1 / 4 + τ) := hHpow_nonneg
  have hAs_nonneg : 0 ≤ (a : ℝ) ^ ξ := Real.rpow_nonneg (le_of_lt hapos) _
  have hprod_sq :
      ((H : ℝ) ^ (1 / 4 + τ) * (a : ℝ) ^ ξ) ^ 2 ≤
      (H : ℝ) ^ (1 / 2 + δ) := by
    have hsquare : ((H : ℝ) ^ (1 / 4 + τ) * (a : ℝ) ^ ξ) ^ 2 =
        ((H : ℝ) ^ (1 / 4 + τ)) ^ 2 * ((a : ℝ) ^ ξ) ^ 2 := by
      rw [mul_pow]
    calc
      ((H : ℝ) ^ (1 / 4 + τ) * (a : ℝ) ^ ξ) ^ 2
          = ((H : ℝ) ^ (1 / 4 + τ)) ^ 2 * ((a : ℝ) ^ ξ) ^ 2 := hsquare
      _ ≤ (H : ℝ) ^ (1 / 2 + δ / 2) * (H : ℝ) ^ (δ / 2) :=
            mul_le_mul hHsq hAsq (by positivity) (Real.rpow_nonneg (le_of_lt hHpos) _)
      _ = (H : ℝ) ^ ((1 / 2 + δ / 2) + δ / 2) := by
            rw [← Real.rpow_add hHpos]
      _ = (H : ℝ) ^ (1 / 2 + δ) := by
            congr 1
            ring
  have hcollapse :
      ((C1 + C2) * (H : ℝ) ^ (1 / 4 + τ) * (C3 * (a : ℝ) ^ ξ)) ^ 2 =
      ((C1 + C2) * C3) ^ 2 *
        ((H : ℝ) ^ (1 / 4 + τ) * (a : ℝ) ^ ξ) ^ 2 := by
    rw [mul_pow]
    ring
  calc
    (∑ d ∈ Finset.Icc 1 M, |ca d| * normD d) ^ 2
        ≤ ((C1 + C2) * (H : ℝ) ^ (1 / 4 + τ) *
            (C3 * (a : ℝ) ^ ξ)) ^ 2 := hS_sq
    _ = ((C1 + C2) * C3) ^ 2 *
          ((H : ℝ) ^ (1 / 4 + τ) * (a : ℝ) ^ ξ) ^ 2 := hcollapse
    _ ≤ ((C1 + C2) * C3) ^ 2 * (H : ℝ) ^ (1 / 2 + δ) :=
          mul_le_mul_of_nonneg_left hprod_sq (sq_nonneg _)
