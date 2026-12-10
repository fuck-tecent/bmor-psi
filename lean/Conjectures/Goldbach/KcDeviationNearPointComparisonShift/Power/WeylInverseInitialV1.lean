import Mathlib
import Conjectures.Goldbach.KcDeviationNearPointComparisonShift.Power.WeylInverseParametersV1
import Conjectures.Goldbach.KcDeviationNearPointComparisonShift.Power.WeylInverseBudgetV1
import Conjectures.Goldbach.KcDeviationNearPointComparisonShift.Power.WeylInitialIntervalV1
import Conjectures.Goldbach.KcDeviationNearPointComparisonShift.Power.WeylLinearBaseV1
import Conjectures.Goldbach.KcDeviationNearPointComparisonShift.Power.WeylCommonDenominatorV1

open Finset
open scoped Classical

noncomputable section
namespace KcNpcShift

theorem inverse_weyl_initial :
    ∀ d : ℕ, 1 ≤ d → ∀ P : Polynomial ℝ, P.natDegree ≤ d →
    ∀ N ℓ : ℕ, 1 ≤ N → ℓ ≤ N → ∀ T : ℝ, 2 ≤ T →
    (N : ℝ) / T ≤ ‖polyNatWave P ℓ‖ →
    ∃ r : ℕ, ∃ a : ℤ, 1 ≤ r ∧ (r : ℝ) ≤ T ^ (inverseExponent d) ∧
      |(r : ℝ) * P.coeff d - (a : ℝ)| ≤
        T ^ (inverseExponent d) / (N : ℝ) ^ d := by
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro hd P hP N ℓ hN hℓ T hT hlarge
    have hT0 : 0 < T := by linarith
    have hT1 : 1 ≤ T := by linarith
    have hNr : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
    by_cases hd1 : d = 1
    · subst d
      obtain ⟨a, ha⟩ := inverse_linear_polynomial P ℓ N T hP hN hT0
        (by simpa only [polyNatWave] using hlarge)
      refine ⟨1, a, by decide, ?_, ?_⟩
      · simpa only [Nat.cast_one, inverseExponent_one, pow_one] using hT1
      · simpa only [Nat.cast_one, one_mul, inverseExponent_one, pow_one] using ha
    have hd2 : 2 ≤ d := by omega
    let D : ℕ := inverseExponent (d - 1)
    let Q : ℝ := T ^ (5 * D)
    let L : ℝ := 4 * T ^ 2 * Q
    have hDrec : inverseExponent d = 32 * d * (D + 1) := by
      have hh := inverseExponent_step (d - 1) (by omega)
      have he : d - 1 + 1 = d := by omega
      simpa only [he] using hh
    have hQ1 : 1 ≤ Q := by dsimp only [Q]; exact one_le_pow₀ hT1
    have hQ0 : 0 < Q := by linarith
    have hL0 : 0 < L := by dsimp only [L]; positivity
    have hQsq : Q ^ 2 = T ^ (10 * D) := by
      dsimp only [Q]
      rw [← pow_mul]
      congr 1
      omega
    have hQfour : Q ^ 4 = T ^ (20 * D) := by
      dsimp only [Q]
      rw [← pow_mul]
      congr 1
      omega
    have h14 : 14 * L * Q = 56 * T ^ (2 + 10 * D) := by
      calc
        _ = 56 * T ^ 2 * Q ^ 2 := by dsimp only [L]; ring
        _ = 56 * T ^ 2 * T ^ (10 * D) := by rw [hQsq]
        _ = _ := by rw [pow_add]; ring
    by_cases hsmall : (N : ℝ) < 14 * L * Q
    · have hscale : (N : ℝ) ≤ 448 * T ^ (2 + 10 * D) := by
        calc
          _ ≤ 14 * L * Q := hsmall.le
          _ = 56 * T ^ (2 + 10 * D) := h14
          _ ≤ _ := mul_le_mul_of_nonneg_right (by norm_num : (56 : ℝ) ≤ 448)
            (pow_nonneg hT0.le _)
      have hratio : 1 ≤ T ^ (inverseExponent d) / (N : ℝ) ^ d := by
        rw [hDrec]
        exact small_scale_ratio T (N : ℝ) d D hT hNr hscale
      have hnear := abs_sub_round (P.coeff d)
      refine ⟨1, round (P.coeff d), by decide, ?_, ?_⟩
      · simpa only [Nat.cast_one] using (one_le_pow₀ hT1 : 1 ≤ T ^ (inverseExponent d))
      · simp only [Nat.cast_one, one_mul]
        exact hnear.trans (by linarith [hratio])
    have hNL : 14 * L * Q ≤ (N : ℝ) := le_of_not_gt hsmall
    have hLQ : L ≤ L * Q := le_mul_of_one_le_right hL0.le hQ1
    have hL4 : 4 * T ^ 2 ≤ L := by
      dsimp only [L]
      exact le_mul_of_one_le_right (by positivity) hQ1
    have hN4 : 4 * T ^ 2 ≤ (N : ℝ) := by nlinarith [hNL, hLQ, hL4]
    let G := (Icc (1 : ℕ) N).filter (fun h : ℕ => (N : ℝ) / (8 * T ^ 2) ≤
      ‖polyNatWave (polyForwardDiff P (h : ℝ)) (ℓ - h)‖)
    have hGc : (N : ℝ) / (4 * T ^ 2) ≤ (G.card : ℝ) :=
      many_good_polynomial_differences P ℓ N T hℓ hT0 hN4 hlarge
    have hG : G.Nonempty := by
      have hh : (0 : ℝ) < G.card := lt_of_lt_of_le (by positivity) hGc
      exact Finset.card_pos.mp (by exact_mod_cast hh)
    have hprev : (8 * T ^ 2) ^ D ≤ Q := next_parameter_bound T D hT
    have hgood : ∀ h ∈ G, ∃ q : ℕ, ∃ a : ℤ, 1 ≤ q ∧ (q : ℝ) ≤ Q ∧
        |(q : ℝ) * ((d : ℝ) * (h : ℝ) * P.coeff d) - (a : ℝ)| ≤
          Q / (N : ℝ) ^ (d - 1) := by
      intro h hh
      have hhlarge := (Finset.mem_filter.mp hh).2
      have hDiffDeg := polyForwardDiff_natDegree P d hP (h : ℝ)
      have hlen : ℓ - h ≤ N := (Nat.sub_le ℓ h).trans hℓ
      have hTnext : 2 ≤ 8 * T ^ 2 := by nlinarith [sq_nonneg (T - 2)]
      obtain ⟨q, a, hq1, hq, ha⟩ := ih (d - 1) (by omega) (by omega)
        (polyForwardDiff P (h : ℝ)) hDiffDeg N (ℓ - h) hN hlen
        (8 * T ^ 2) hTnext hhlarge
      have hq' : (q : ℝ) ≤ Q := hq.trans hprev
      rw [polyForwardDiff_leading_slot P d (by omega) hP (h : ℝ)] at ha
      refine ⟨q, a, hq1, hq', ?_⟩
      exact ha.trans (div_le_div_of_nonneg_right hprev (pow_nonneg hNr.le _))
    have hchoices : ∀ h : ℕ, ∃ q : ℕ, ∃ a : ℤ, h ∈ G →
        1 ≤ q ∧ (q : ℝ) ≤ Q ∧
          |(q : ℝ) * ((d : ℝ) * (h : ℝ) * P.coeff d) - (a : ℝ)| ≤
            Q / (N : ℝ) ^ (d - 1) := by
      intro h
      by_cases hh : h ∈ G
      · obtain ⟨q, a, hq⟩ := hgood h hh
        exact ⟨q, a, fun _ => hq⟩
      · exact ⟨1, 0, fun hh' => False.elim (hh hh')⟩
    choose q a hspec using hchoices
    obtain ⟨q₀, hq₀1, hq₀Q, hqc⟩ := exists_bounded_nat_fiber G q Q hQ0 hG
      (fun h hh => ⟨(hspec h hh).1, (hspec h hh).2.1⟩)
    let H := G.filter (fun h => q h = q₀)
    have hH : H ⊆ Icc 1 N := by
      intro h hh
      exact (Finset.mem_filter.mp (Finset.mem_filter.mp hh).1).1
    have hHc : (N : ℝ) / L ≤ (H.card : ℝ) := by
      calc
        (N : ℝ) / L = ((N : ℝ) / (4 * T ^ 2)) / Q := by
          dsimp only [L]
          field_simp [ne_of_gt hT0, ne_of_gt hQ0] <;> ring
        _ ≤ (G.card : ℝ) / Q := div_le_div_of_nonneg_right hGc hQ0.le
        _ ≤ _ := hqc
    let θ : ℝ := (q₀ : ℝ) * (d : ℝ) * P.coeff d
    have hHa : ∀ h ∈ H, |rationalError θ (h : ℤ) (a h)| ≤
        Q / (N : ℝ) ^ (d - 1) := by
      intro h hh
      have hhG := (Finset.mem_filter.mp hh).1
      have hqeq := (Finset.mem_filter.mp hh).2
      have he := (hspec h hhG).2.2
      rw [hqeq] at he
      have hid : rationalError θ (h : ℤ) (a h) =
          (q₀ : ℝ) * ((d : ℝ) * (h : ℝ) * P.coeff d) - (a h : ℝ) := by
        dsimp only [rationalError, θ]
        push_cast
        ring
      rw [hid]
      exact he
    obtain ⟨s, b, hs1, hsL, hsError⟩ :=
      reconstruct_common_denominator d N θ Q L H a hd2 hQ1 hL0 hNL hH hHc hHa
    let r : ℕ := s * q₀ * d
    have hr1 : 1 ≤ r := by
      apply Nat.succ_le_of_lt
      exact Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)
    have hdenEq : (2 * L) * Q * (d : ℝ) =
        8 * (d : ℝ) * T ^ (2 + 10 * D) := by
      calc
        _ = 8 * (d : ℝ) * T ^ 2 * Q ^ 2 := by dsimp only [L]; ring
        _ = 8 * (d : ℝ) * T ^ 2 * T ^ (10 * D) := by rw [hQsq]
        _ = _ := by rw [pow_add]; ring
    have hrBound : (r : ℝ) ≤ T ^ (inverseExponent d) := by
      calc
        (r : ℝ) = (s : ℝ) * (q₀ : ℝ) * (d : ℝ) := by dsimp only [r]; push_cast; rfl
        _ ≤ (2 * L) * Q * (d : ℝ) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul hsL hq₀Q (Nat.cast_nonneg _) (by positivity)) (Nat.cast_nonneg _)
        _ = 8 * (d : ℝ) * T ^ (2 + 10 * D) := hdenEq
        _ ≤ T ^ (32 * d * (D + 1)) := inverse_denominator_budget T d D hT (by omega)
        _ = _ := by rw [hDrec]
    have hnum : 28 * (s : ℝ) * L * Q ^ 2 ≤ 896 * T ^ (4 + 20 * D) := by
      calc
        _ ≤ 56 * L ^ 2 * Q ^ 2 := by
          have hh := mul_le_mul_of_nonneg_right hsL (by positivity : 0 ≤ 28 * L * Q ^ 2)
          nlinarith only [hh]
        _ = 896 * T ^ 4 * Q ^ 4 := by dsimp only [L]; ring
        _ = 896 * T ^ 4 * T ^ (20 * D) := by rw [hQfour]
        _ = _ := by rw [pow_add]; ring
    refine ⟨r, b, hr1, hrBound, ?_⟩
    have hid : (r : ℝ) * P.coeff d - (b : ℝ) = rationalError θ (s : ℤ) b := by
      dsimp only [r, rationalError, θ]
      push_cast
      ring
    rw [hid]
    calc
      _ ≤ 28 * (s : ℝ) * L * Q ^ 2 / (N : ℝ) ^ d := hsError
      _ ≤ 896 * T ^ (4 + 20 * D) / (N : ℝ) ^ d :=
        div_le_div_of_nonneg_right hnum (pow_nonneg hNr.le _)
      _ ≤ T ^ (32 * d * (D + 1)) / (N : ℝ) ^ d :=
        div_le_div_of_nonneg_right (inverse_error_budget T d D hT hd2) (pow_nonneg hNr.le _)
      _ = _ := by rw [hDrec]

end KcNpcShift
