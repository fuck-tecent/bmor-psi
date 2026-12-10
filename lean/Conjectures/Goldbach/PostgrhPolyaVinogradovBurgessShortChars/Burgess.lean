import Conjectures.Goldbach.PostgrhPolyaVinogradovBurgessShortChars.BurgessAux

/-!
# Burgess Short Character Sum Bound (, Part 2)

Combines the auxiliary lemmas in  (prime density, multiplicity moments,
2r-th moment via ) with 3-factor Hölder and strong induction on 
to prove .
-/

namespace Conjectures.Goldbach.PostgrhPolyaVinogradovBurgessShortChars

noncomputable section

open Finset BigOperators Real
open scoped Classical

section MainBurgessTheorem

private lemma burgess_holder_step {ι : Type*} (s : Finset ι) {r : ℕ} (hr : 2 ≤ r)
    (ν f : ι → ℝ) (hν : ∀ i, 0 ≤ ν i) (hf : ∀ i, 0 ≤ f i) :
    ∑ i ∈ s, ν i * f i ≤
      (∑ i ∈ s, ν i) ^ (1 - 1 / (r : ℝ)) *
        (∑ i ∈ s, ν i ^ 2) ^ (1 / (2 * (r : ℝ))) *
          (∑ i ∈ s, f i ^ (2 * r)) ^ (1 / (2 * (r : ℝ))) := by
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
  have hr_ge1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast (by omega : 1 ≤ r)
  have h1 := Real.inner_le_weight_mul_Lp_of_nonneg s hr_ge1 ν f hν hf
  have h2 : ∑ i ∈ s, ν i * f i ^ (r : ℝ) ≤
      (∑ i ∈ s, ν i ^ 2) ^ (1 / (2 : ℝ)) *
        (∑ i ∈ s, f i ^ (2 * r)) ^ (1 / (2 : ℝ)) := by
    have hconj : Real.HolderConjugate (2 : ℝ) 2 := by
      rw [Real.holderConjugate_iff]; norm_num
    have hcs := Real.inner_le_Lp_mul_Lq_of_nonneg (s := s) (f := ν) (g := fun i => f i ^ (r : ℝ))
      hconj (fun i _ => hν i) (fun i _ => Real.rpow_nonneg (hf i) _)
    refine hcs.trans_eq ?_
    congr 1
    · congr 1; refine Finset.sum_congr rfl fun i _ => by rw [Real.rpow_two]
    · congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Real.rpow_mul (hf i), ← Real.rpow_natCast (f i) (2 * r)]
      push_cast; ring_nf
  have hpow : (∑ i ∈ s, ν i * f i ^ (r : ℝ)) ^ ((r : ℝ)⁻¹) ≤
      (∑ i ∈ s, ν i ^ 2) ^ (1 / (2 * (r : ℝ))) *
        (∑ i ∈ s, f i ^ (2 * r)) ^ (1 / (2 * (r : ℝ))) := by
    have hnonneg1 : 0 ≤ ∑ i ∈ s, ν i * f i ^ (r : ℝ) :=
      Finset.sum_nonneg fun i _ => mul_nonneg (hν i) (Real.rpow_nonneg (hf i) _)
    have hnonneg2 : 0 ≤ ∑ i ∈ s, ν i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
    have hnonneg3 : 0 ≤ ∑ i ∈ s, f i ^ (2 * r) :=
      Finset.sum_nonneg fun i _ => pow_nonneg (hf i) _
    calc
      (∑ i ∈ s, ν i * f i ^ (r : ℝ)) ^ ((r : ℝ)⁻¹)
        ≤ ((∑ i ∈ s, ν i ^ 2) ^ (1 / (2 : ℝ)) *
            (∑ i ∈ s, f i ^ (2 * r)) ^ (1 / (2 : ℝ))) ^ ((r : ℝ)⁻¹) :=
            Real.rpow_le_rpow hnonneg1 h2 (inv_nonneg.mpr hr_pos.le)
      _ = ((∑ i ∈ s, ν i ^ 2) ^ (1 / (2 : ℝ))) ^ ((r : ℝ)⁻¹) *
            ((∑ i ∈ s, f i ^ (2 * r)) ^ (1 / (2 : ℝ))) ^ ((r : ℝ)⁻¹) :=
            Real.mul_rpow (Real.rpow_nonneg hnonneg2 _) (Real.rpow_nonneg hnonneg3 _)
      _ = (∑ i ∈ s, ν i ^ 2) ^ (1 / (2 * (r : ℝ))) *
            (∑ i ∈ s, f i ^ (2 * r)) ^ (1 / (2 * (r : ℝ))) := by
            rw [← Real.rpow_mul hnonneg2, ← Real.rpow_mul hnonneg3]
            have hexp : (1 / (2 : ℝ)) * (r : ℝ)⁻¹ = 1 / (2 * (r : ℝ)) := by field_simp
            rw [hexp]
  have hsum_nonneg : 0 ≤ (∑ i ∈ s, ν i) ^ (1 - (r : ℝ)⁻¹) :=
    Real.rpow_nonneg (Finset.sum_nonneg fun i _ => hν i) _
  calc
    ∑ i ∈ s, ν i * f i
      ≤ (∑ i ∈ s, ν i) ^ (1 - (r : ℝ)⁻¹) * (∑ i ∈ s, ν i * f i ^ (r : ℝ)) ^ ((r : ℝ)⁻¹) := h1
    _ ≤ (∑ i ∈ s, ν i) ^ (1 - (r : ℝ)⁻¹) *
          ((∑ i ∈ s, ν i ^ 2) ^ (1 / (2 * (r : ℝ))) *
            (∑ i ∈ s, f i ^ (2 * r)) ^ (1 / (2 * (r : ℝ)))) :=
          mul_le_mul_of_nonneg_left hpow hsum_nonneg
    _ = (∑ i ∈ s, ν i) ^ (1 - 1 / (r : ℝ)) *
          (∑ i ∈ s, ν i ^ 2) ^ (1 / (2 * (r : ℝ))) *
            (∑ i ∈ s, f i ^ (2 * r)) ^ (1 / (2 * (r : ℝ))) := by
          simp only [one_div, mul_assoc]

private lemma burgess_algebra_step {r : ℕ} (hr : 2 ≤ r) {P_card N B q K_r : ℝ}
    (hP_pos : 0 < P_card) (hN_pos : 0 < N) (hB_pos : 0 < B) (hq_pos : 0 < q) (hK_pos : 0 < K_r)
    (hlog_pos : 0 < Real.log q)
    (hP_lb : N / (1280 * B * Real.log q) ≤ P_card)
    (hB_lb : (1 / 2 : ℝ) * q ^ (1 / (2 * (r : ℝ))) ≤ B)
    (_hB_ub : B ≤ q ^ (1 / (2 * (r : ℝ)))) :
    ((P_card * N) ^ (1 - 1 / (r : ℝ)) * (4 * P_card * N) ^ (1 / (2 * (r : ℝ))) *
        (K_r * B ^ r * q) ^ (1 / (2 * (r : ℝ)))) / (P_card * B) ≤
      (4 * K_r * 1280 * Real.log q) ^ (1 / (2 * (r : ℝ))) * 2 *
        N ^ (1 - 1 / (r : ℝ)) * q ^ (((r : ℝ) + 1) / (4 * (r : ℝ) ^ 2)) := by
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
  have h2r_pos : (0 : ℝ) < 2 * (r : ℝ) := by positivity
  have h1 : (P_card * N) ^ (1 - 1 / (r : ℝ)) =
      P_card ^ (1 - 1 / (r : ℝ)) * N ^ (1 - 1 / (r : ℝ)) :=
    Real.mul_rpow hP_pos.le hN_pos.le
  have h2 : (4 * P_card * N) ^ (1 / (2 * (r : ℝ))) =
      (4 : ℝ) ^ (1 / (2 * (r : ℝ))) * P_card ^ (1 / (2 * (r : ℝ))) * N ^ (1 / (2 * (r : ℝ))) := by
    rw [Real.mul_rpow (by positivity) hN_pos.le, Real.mul_rpow (by positivity) hP_pos.le]
  have h3 : (K_r * B ^ r * q) ^ (1 / (2 * (r : ℝ))) =
      K_r ^ (1 / (2 * (r : ℝ))) * B ^ (1 / (2 : ℝ)) * q ^ (1 / (2 * (r : ℝ))) := by
    rw [Real.mul_rpow (by positivity) hq_pos.le, Real.mul_rpow hK_pos.le (by positivity),
      ← Real.rpow_natCast B r, ← Real.rpow_mul hB_pos.le]
    have hexp : (r : ℝ) * (1 / (2 * (r : ℝ))) = 1 / 2 := by field_simp
    rw [hexp]
  have hP_comb : P_card ^ (1 - 1 / (r : ℝ)) * P_card ^ (1 / (2 * (r : ℝ))) / P_card =
      P_card ^ (-(1 / (2 * (r : ℝ)))) := by
    rw [← Real.rpow_add hP_pos, div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add hP_pos]
    congr 1; field_simp; ring
  have hB_comb : B ^ (1 / (2 : ℝ)) / B = B ^ (-(1 / (2 : ℝ))) := by
    rw [div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add hB_pos]
    congr 1; norm_num
  have hN_comb : N ^ (1 - 1 / (r : ℝ)) * N ^ (1 / (2 * (r : ℝ))) =
      N ^ (1 - 1 / (2 * (r : ℝ))) := by
    rw [← Real.rpow_add hN_pos]
    congr 1; field_simp; ring
  have hP_neg : P_card ^ (-(1 / (2 * (r : ℝ)))) ≤
      (1280 * Real.log q) ^ (1 / (2 * (r : ℝ))) * B ^ (1 / (2 * (r : ℝ))) *
        N ^ (-(1 / (2 * (r : ℝ)))) := by
    have hinv : P_card⁻¹ ≤ (1280 * B * Real.log q) / N := by
      have hpos : 0 < N / (1280 * B * Real.log q) := by positivity
      have := inv_anti₀ hpos hP_lb
      rwa [inv_div] at this
    rw [Real.rpow_neg hP_pos.le, ← Real.inv_rpow hP_pos.le]
    calc
      (P_card⁻¹) ^ (1 / (2 * (r : ℝ)))
        ≤ ((1280 * B * Real.log q) / N) ^ (1 / (2 * (r : ℝ))) :=
            Real.rpow_le_rpow (inv_nonneg.mpr hP_pos.le) hinv (by positivity)
      _ = ((1280 * Real.log q) * B * N⁻¹) ^ (1 / (2 * (r : ℝ))) := by
            congr 1; ring
      _ = (1280 * Real.log q) ^ (1 / (2 * (r : ℝ))) * B ^ (1 / (2 * (r : ℝ))) *
            N ^ (-(1 / (2 * (r : ℝ)))) := by
            rw [Real.mul_rpow (by positivity) (inv_nonneg.mpr hN_pos.le),
              Real.mul_rpow (by positivity) hB_pos.le, Real.inv_rpow hN_pos.le,
              ← Real.rpow_neg hN_pos.le]
  have hB_exp_neg : -(1 / (2 : ℝ)) + 1 / (2 * (r : ℝ)) = -(((r : ℝ) - 1) / (2 * (r : ℝ))) := by
    field_simp; ring
  have hr_sub_pos : (0 : ℝ) < ((r : ℝ) - 1) / (2 * (r : ℝ)) := by
    have : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
    exact div_pos (by linarith) h2r_pos
  have hB_neg : B ^ (-(((r : ℝ) - 1) / (2 * (r : ℝ)))) ≤
      2 * q ^ (-(((r : ℝ) - 1) / (4 * (r : ℝ) ^ 2))) := by
    have hinv : B⁻¹ ≤ 2 * (q ^ (1 / (2 * (r : ℝ))))⁻¹ := by
      have hpos : 0 < (1 / 2 : ℝ) * q ^ (1 / (2 * (r : ℝ))) := by positivity
      have := inv_anti₀ hpos hB_lb
      calc
        B⁻¹ ≤ ((1 / 2 : ℝ) * q ^ (1 / (2 * (r : ℝ))))⁻¹ := this
        _ = 2 * (q ^ (1 / (2 * (r : ℝ))))⁻¹ := by field_simp
    have h2_le : (2 : ℝ) ^ (((r : ℝ) - 1) / (2 * (r : ℝ))) ≤ 2 := by
      have hle1 : ((r : ℝ) - 1) / (2 * (r : ℝ)) ≤ 1 := by
        rw [div_le_one h2r_pos]; linarith
      calc
        (2 : ℝ) ^ (((r : ℝ) - 1) / (2 * (r : ℝ))) ≤ (2 : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) hle1
        _ = 2 := Real.rpow_one 2
    rw [Real.rpow_neg hB_pos.le, ← Real.inv_rpow hB_pos.le]
    calc
      (B⁻¹) ^ (((r : ℝ) - 1) / (2 * (r : ℝ)))
        ≤ (2 * (q ^ (1 / (2 * (r : ℝ))))⁻¹) ^ (((r : ℝ) - 1) / (2 * (r : ℝ))) :=
            Real.rpow_le_rpow (inv_nonneg.mpr hB_pos.le) hinv hr_sub_pos.le
      _ = (2 : ℝ) ^ (((r : ℝ) - 1) / (2 * (r : ℝ))) *
            ((q ^ (1 / (2 * (r : ℝ))))⁻¹) ^ (((r : ℝ) - 1) / (2 * (r : ℝ))) :=
            Real.mul_rpow (by positivity) (inv_nonneg.mpr (Real.rpow_nonneg hq_pos.le _))
      _ ≤ 2 * ((q ^ (1 / (2 * (r : ℝ))))⁻¹) ^ (((r : ℝ) - 1) / (2 * (r : ℝ))) := by gcongr
      _ = 2 * q ^ (-(((r : ℝ) - 1) / (4 * (r : ℝ) ^ 2))) := by
            congr 1
            rw [Real.inv_rpow (Real.rpow_nonneg hq_pos.le _),
              ← Real.rpow_neg (Real.rpow_nonneg hq_pos.le _), ← Real.rpow_mul hq_pos.le]
            congr 1; field_simp; ring
  have hLHS : ((P_card * N) ^ (1 - 1 / (r : ℝ)) * (4 * P_card * N) ^ (1 / (2 * (r : ℝ))) *
      (K_r * B ^ r * q) ^ (1 / (2 * (r : ℝ)))) / (P_card * B) =
      (4 : ℝ) ^ (1 / (2 * (r : ℝ))) * K_r ^ (1 / (2 * (r : ℝ))) *
        P_card ^ (-(1 / (2 * (r : ℝ)))) * N ^ (1 - 1 / (2 * (r : ℝ))) *
          B ^ (-(1 / (2 : ℝ))) * q ^ (1 / (2 * (r : ℝ))) := by
    rw [h1, h2, h3]
    calc
      (P_card ^ (1 - 1 / (r : ℝ)) * N ^ (1 - 1 / (r : ℝ)) *
          ((4 : ℝ) ^ (1 / (2 * (r : ℝ))) * P_card ^ (1 / (2 * (r : ℝ))) * N ^ (1 / (2 * (r : ℝ)))) *
          (K_r ^ (1 / (2 * (r : ℝ))) * B ^ (1 / (2 : ℝ)) * q ^ (1 / (2 * (r : ℝ))))) / (P_card * B)
        = (4 : ℝ) ^ (1 / (2 * (r : ℝ))) * K_r ^ (1 / (2 * (r : ℝ))) *
            (P_card ^ (1 - 1 / (r : ℝ)) * P_card ^ (1 / (2 * (r : ℝ))) / P_card) *
            (N ^ (1 - 1 / (r : ℝ)) * N ^ (1 / (2 * (r : ℝ)))) *
            (B ^ (1 / (2 : ℝ)) / B) * q ^ (1 / (2 * (r : ℝ))) := by ring
      _ = _ := by rw [hP_comb, hN_comb, hB_comb]
  have hC_comb : (4 : ℝ) ^ (1 / (2 * (r : ℝ))) * K_r ^ (1 / (2 * (r : ℝ))) *
      (1280 * Real.log q) ^ (1 / (2 * (r : ℝ))) =
      (4 * K_r * 1280 * Real.log q) ^ (1 / (2 * (r : ℝ))) := by
    rw [← Real.mul_rpow (by positivity) hK_pos.le,
      ← Real.mul_rpow (by positivity) (by positivity)]
    congr 1; ring
  have hN_fin : N ^ (1 - 1 / (2 * (r : ℝ))) * N ^ (-(1 / (2 * (r : ℝ)))) =
      N ^ (1 - 1 / (r : ℝ)) := by
    rw [← Real.rpow_add hN_pos]
    congr 1; field_simp; ring
  have hB_fin : B ^ (-(1 / (2 : ℝ))) * B ^ (1 / (2 * (r : ℝ))) =
      B ^ (-(((r : ℝ) - 1) / (2 * (r : ℝ)))) := by
    rw [← Real.rpow_add hB_pos, hB_exp_neg]
  have hq_fin : q ^ (1 / (2 * (r : ℝ))) * q ^ (-(((r : ℝ) - 1) / (4 * (r : ℝ) ^ 2))) =
      q ^ (((r : ℝ) + 1) / (4 * (r : ℝ) ^ 2)) := by
    rw [← Real.rpow_add hq_pos]
    congr 1; field_simp; ring
  rw [hLHS]
  calc
    (4 : ℝ) ^ (1 / (2 * (r : ℝ))) * K_r ^ (1 / (2 * (r : ℝ))) *
        P_card ^ (-(1 / (2 * (r : ℝ)))) * N ^ (1 - 1 / (2 * (r : ℝ))) *
          B ^ (-(1 / (2 : ℝ))) * q ^ (1 / (2 * (r : ℝ)))
      ≤ (4 : ℝ) ^ (1 / (2 * (r : ℝ))) * K_r ^ (1 / (2 * (r : ℝ))) *
          ((1280 * Real.log q) ^ (1 / (2 * (r : ℝ))) * B ^ (1 / (2 * (r : ℝ))) *
            N ^ (-(1 / (2 * (r : ℝ))))) *
          N ^ (1 - 1 / (2 * (r : ℝ))) * B ^ (-(1 / (2 : ℝ))) * q ^ (1 / (2 * (r : ℝ))) := by
          gcongr
    _ = ((4 : ℝ) ^ (1 / (2 * (r : ℝ))) * K_r ^ (1 / (2 * (r : ℝ))) *
          (1280 * Real.log q) ^ (1 / (2 * (r : ℝ)))) *
        (N ^ (1 - 1 / (2 * (r : ℝ))) * N ^ (-(1 / (2 * (r : ℝ))))) *
        (B ^ (-(1 / (2 : ℝ))) * B ^ (1 / (2 * (r : ℝ)))) * q ^ (1 / (2 * (r : ℝ))) := by ring
    _ = (4 * K_r * 1280 * Real.log q) ^ (1 / (2 * (r : ℝ))) * N ^ (1 - 1 / (r : ℝ)) *
          B ^ (-(((r : ℝ) - 1) / (2 * (r : ℝ)))) * q ^ (1 / (2 * (r : ℝ))) := by
          rw [hC_comb, hN_fin, hB_fin]
    _ ≤ (4 * K_r * 1280 * Real.log q) ^ (1 / (2 * (r : ℝ))) * N ^ (1 - 1 / (r : ℝ)) *
          (2 * q ^ (-(((r : ℝ) - 1) / (4 * (r : ℝ) ^ 2)))) * q ^ (1 / (2 * (r : ℝ))) := by
          gcongr
    _ = (4 * K_r * 1280 * Real.log q) ^ (1 / (2 * (r : ℝ))) * 2 * N ^ (1 - 1 / (r : ℝ)) *
          (q ^ (1 / (2 * (r : ℝ))) * q ^ (-(((r : ℝ) - 1) / (4 * (r : ℝ) ^ 2)))) := by ring
    _ = (4 * K_r * 1280 * Real.log q) ^ (1 / (2 * (r : ℝ))) * 2 *
          N ^ (1 - 1 / (r : ℝ)) * q ^ (((r : ℝ) + 1) / (4 * (r : ℝ) ^ 2)) := by rw [hq_fin]

private lemma burgess_shift_avg_step {q r M₀ K A B : ℕ} [NeZero q] (hq : Nat.Prime q)
    (hr2 : 2 ≤ r) {ε C_B : ℝ} (hC_B_pos : 0 < C_B)
    {χ : DirichletCharacter ℂ q} (hKq : K < q) (hK1 : 1 ≤ K) (hB1 : 1 ≤ B)
    (hAB_le : A * B ≤ K / 64)
    (hp_unit : ∀ p ∈ (Finset.Icc (A / 2 + 1) A).filter Nat.Prime, IsUnit (p : ZMod q))
    (ih : ∀ m < K, 1 ≤ m → m < q → ∀ M₁ : ℕ,
      ‖∑ n ∈ Finset.Icc (M₁ + 1) (M₁ + m), χ (n : ZMod q)‖ ≤
        C_B * (m : ℝ) ^ (1 - 1 / (r : ℝ)) *
          (q : ℝ) ^ (((r : ℝ) + 1) / (4 * (r : ℝ) ^ 2) + ε)) :
    let P_set := (Finset.Icc (A / 2 + 1) A).filter Nat.Prime
    let S := P_set ×ˢ Finset.Icc (M₀ + 1) (M₀ + K)
    let ν : ZMod q → ℕ := fun x =>
      (S.filter fun pn => (pn.2 : ZMod q) * (pn.1 : ZMod q)⁻¹ = x).card
    (P_set.card : ℝ) * (B : ℝ) *
        ‖∑ n ∈ Finset.Icc (M₀ + 1) (M₀ + K), χ (n : ZMod q)‖ ≤
      (P_set.card : ℝ) * (B : ℝ) *
        ((1 / 4 : ℝ) * C_B * (K : ℝ) ^ (1 - 1 / (r : ℝ)) *
          (q : ℝ) ^ (((r : ℝ) + 1) / (4 * (r : ℝ) ^ 2) + ε)) +
      ∑ x : ZMod q, (ν x : ℝ) * ‖∑ b ∈ Finset.Icc 1 B, χ (x + (b : ZMod q))‖ := by
  intro P_set S ν
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
  have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK1
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq.pos
  have hexpN_nn : 0 ≤ 1 - 1 / (r : ℝ) := by
    have : 1 / (r : ℝ) ≤ 1 := by rw [div_le_one hr_pos]; exact_mod_cast (by omega : 1 ≤ r)
    linarith
  have hPB_sum : ((P_set.card : ℝ) * (B : ℝ) : ℂ) *
        (∑ n ∈ Finset.Icc (M₀ + 1) (M₀ + K), χ (n : ZMod q)) =
      (∑ p ∈ P_set, ∑ n ∈ Finset.Icc (M₀ + 1) (M₀ + K),
          ∑ b ∈ Finset.Icc 1 B, χ ((n + p * b : ℕ) : ZMod q)) +
      (∑ p ∈ P_set, ∑ b ∈ Finset.Icc 1 B,
        (∑ n ∈ Finset.Icc (M₀ + 1) (M₀ + p * b), χ (n : ZMod q) -
          ∑ n ∈ Finset.Icc (M₀ + K + 1) (M₀ + K + p * b), χ (n : ZMod q))) := by
    have hcard_PB : ((P_set.card : ℝ) * (B : ℝ) : ℂ) *
        (∑ n ∈ Finset.Icc (M₀ + 1) (M₀ + K), χ (n : ZMod q)) =
        ∑ _p ∈ P_set, ∑ _b ∈ Finset.Icc 1 B,
          ∑ n ∈ Finset.Icc (M₀ + 1) (M₀ + K), χ (n : ZMod q) := by
      simp only [Finset.sum_const, nsmul_eq_mul, Nat.card_Icc]
      have hBcard : B + 1 - 1 = B := by omega
      rw [hBcard]
      push_cast; ring
    rw [hcard_PB]
    have hterm : ∀ p ∈ P_set, ∀ b ∈ Finset.Icc 1 B,
        ∑ n ∈ Finset.Icc (M₀ + 1) (M₀ + K), χ (n : ZMod q) =
          (∑ n ∈ Finset.Icc (M₀ + 1) (M₀ + K), χ ((n + p * b : ℕ) : ZMod q)) +
            (∑ n ∈ Finset.Icc (M₀ + 1) (M₀ + p * b), χ (n : ZMod q) -
              ∑ n ∈ Finset.Icc (M₀ + K + 1) (M₀ + K + p * b), χ (n : ZMod q)) := by
      intro p hp b hb
      have hp_le : p ≤ A := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).2
      have hb_le : b ≤ B := (Finset.mem_Icc.mp hb).2
      have hpb_le : p * b ≤ K := by
        have h1 : p * b ≤ A * B := Nat.mul_le_mul hp_le hb_le
        have h2 : K / 64 ≤ K := Nat.div_le_self K 64
        omega
      have hsh := charSum_Icc_shift χ M₀ K (p * b) hpb_le
      linear_combination hsh
    calc
      ∑ p ∈ P_set, ∑ b ∈ Finset.Icc 1 B, ∑ n ∈ Finset.Icc (M₀ + 1) (M₀ + K), χ (n : ZMod q)
        = ∑ p ∈ P_set, ∑ b ∈ Finset.Icc 1 B,
            ((∑ n ∈ Finset.Icc (M₀ + 1) (M₀ + K), χ ((n + p * b : ℕ) : ZMod q)) +
              (∑ n ∈ Finset.Icc (M₀ + 1) (M₀ + p * b), χ (n : ZMod q) -
                ∑ n ∈ Finset.Icc (M₀ + K + 1) (M₀ + K + p * b), χ (n : ZMod q))) :=
          Finset.sum_congr rfl fun p hp => Finset.sum_congr rfl fun b hb => hterm p hp b hb
      _ = (∑ p ∈ P_set, ∑ b ∈ Finset.Icc 1 B,
            ∑ n ∈ Finset.Icc (M₀ + 1) (M₀ + K), χ ((n + p * b : ℕ) : ZMod q)) +
          (∑ p ∈ P_set, ∑ b ∈ Finset.Icc 1 B,
            (∑ n ∈ Finset.Icc (M₀ + 1) (M₀ + p * b), χ (n : ZMod q) -
              ∑ n ∈ Finset.Icc (M₀ + K + 1) (M₀ + K + p * b), χ (n : ZMod q))) := by
          simp_rw [Finset.sum_add_distrib]
      _ = _ := by
          congr 1
          refine Finset.sum_congr rfl fun p _ => Finset.sum_comm
  have hnorm_LHS : (P_set.card : ℝ) * (B : ℝ) *
      ‖∑ n ∈ Finset.Icc (M₀ + 1) (M₀ + K), χ (n : ZMod q)‖ =
      ‖((P_set.card : ℝ) * (B : ℝ) : ℂ) *
        (∑ n ∈ Finset.Icc (M₀ + 1) (M₀ + K), χ (n : ZMod q))‖ := by
    rw [norm_mul, ← Complex.ofReal_mul, Complex.norm_real,
      Real.norm_of_nonneg (by positivity)]
  have hmain_part : ‖∑ p ∈ P_set, ∑ n ∈ Finset.Icc (M₀ + 1) (M₀ + K),
        ∑ b ∈ Finset.Icc 1 B, χ ((n + p * b : ℕ) : ZMod q)‖ ≤
      ∑ x : ZMod q, (ν x : ℝ) * ‖∑ b ∈ Finset.Icc 1 B, χ (x + (b : ZMod q))‖ := by
    have hstep1 : ‖∑ p ∈ P_set, ∑ n ∈ Finset.Icc (M₀ + 1) (M₀ + K),
          ∑ b ∈ Finset.Icc 1 B, χ ((n + p * b : ℕ) : ZMod q)‖ ≤
        ∑ pn ∈ S, ‖∑ b ∈ Finset.Icc 1 B, χ ((pn.2 : ZMod q) * (pn.1 : ZMod q)⁻¹ + (b : ZMod q))‖ := by
      rw [← Finset.sum_product']
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun pn hpn => ?_)
      have hp : pn.1 ∈ P_set := (Finset.mem_product.mp hpn).1
      have : Fact q.Prime := ⟨hq⟩
      have hp_nz : (pn.1 : ZMod q) ≠ 0 := isUnit_iff_ne_zero.mp (hp_unit pn.1 hp)
      have hfac : ∑ b ∈ Finset.Icc 1 B, χ ((pn.2 + pn.1 * b : ℕ) : ZMod q) =
          χ (pn.1 : ZMod q) *
            ∑ b ∈ Finset.Icc 1 B, χ ((pn.2 : ZMod q) * (pn.1 : ZMod q)⁻¹ + (b : ZMod q)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [← map_mul]
        congr 1
        push_cast
        calc
          (pn.2 : ZMod q) + (pn.1 : ZMod q) * (b : ZMod q)
            = (pn.1 : ZMod q) * (pn.1 : ZMod q)⁻¹ * (pn.2 : ZMod q) +
                (pn.1 : ZMod q) * (b : ZMod q) := by
                rw [mul_inv_cancel₀ hp_nz, one_mul]
          _ = (pn.1 : ZMod q) * ((pn.2 : ZMod q) * (pn.1 : ZMod q)⁻¹ + (b : ZMod q)) := by ring
      rw [hfac, norm_mul, dirichlet_norm_eq_one_of_isUnit χ (hp_unit pn.1 hp), one_mul]
    refine hstep1.trans_eq ?_
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun pn : ℕ × ℕ => (pn.2 : ZMod q) * (pn.1 : ZMod q)⁻¹)
      (t := (Finset.univ : Finset (ZMod q))) (fun _ _ => Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun x _ => ?_
    have hconst : ∑ pn ∈ S.filter (fun pn => (pn.2 : ZMod q) * (pn.1 : ZMod q)⁻¹ = x),
        ‖∑ b ∈ Finset.Icc 1 B, χ ((pn.2 : ZMod q) * (pn.1 : ZMod q)⁻¹ + (b : ZMod q))‖ =
        ∑ _pn ∈ S.filter (fun pn => (pn.2 : ZMod q) * (pn.1 : ZMod q)⁻¹ = x),
          ‖∑ b ∈ Finset.Icc 1 B, χ (x + (b : ZMod q))‖ :=
      Finset.sum_congr rfl fun pn hpn => by rw [(Finset.mem_filter.mp hpn).2]
    rw [hconst, Finset.sum_const, nsmul_eq_mul]
  have herr_part : ‖∑ p ∈ P_set, ∑ b ∈ Finset.Icc 1 B,
        (∑ n ∈ Finset.Icc (M₀ + 1) (M₀ + p * b), χ (n : ZMod q) -
          ∑ n ∈ Finset.Icc (M₀ + K + 1) (M₀ + K + p * b), χ (n : ZMod q))‖ ≤
      (P_set.card : ℝ) * (B : ℝ) *
        ((1 / 4 : ℝ) * C_B * (K : ℝ) ^ (1 - 1 / (r : ℝ)) *
          (q : ℝ) ^ (((r : ℝ) + 1) / (4 * (r : ℝ) ^ 2) + ε)) := by
    have hterm_err : ∀ p ∈ P_set, ∀ b ∈ Finset.Icc 1 B,
        ‖∑ n ∈ Finset.Icc (M₀ + 1) (M₀ + p * b), χ (n : ZMod q) -
          ∑ n ∈ Finset.Icc (M₀ + K + 1) (M₀ + K + p * b), χ (n : ZMod q)‖ ≤
          (1 / 4 : ℝ) * C_B * (K : ℝ) ^ (1 - 1 / (r : ℝ)) *
            (q : ℝ) ^ (((r : ℝ) + 1) / (4 * (r : ℝ) ^ 2) + ε) := by
      intro p hp b hb
      have hp_prime : Nat.Prime p := (Finset.mem_filter.mp hp).2
      have hp_le : p ≤ A := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).2
      have hb_mem := Finset.mem_Icc.mp hb
      have hpb1 : 1 ≤ p * b := Nat.mul_pos hp_prime.pos hb_mem.1
      have hpb_le_64 : p * b ≤ K / 64 := (Nat.mul_le_mul hp_le hb_mem.2).trans hAB_le
      have hpb_lt_K : p * b < K := by omega
      have hih1 := ih (p * b) hpb_lt_K hpb1 (hpb_lt_K.trans hKq) M₀
      have hih2 := ih (p * b) hpb_lt_K hpb1 (hpb_lt_K.trans hKq) (M₀ + K)
      have hpb_pow : ((p * b : ℕ) : ℝ) ^ (1 - 1 / (r : ℝ)) ≤
          (1 / 8 : ℝ) * (K : ℝ) ^ (1 - 1 / (r : ℝ)) := by
        have hpb_R : ((p * b : ℕ) : ℝ) ≤ (1 / 64 : ℝ) * (K : ℝ) := by
          have h64 : 64 * (p * b) ≤ K :=
            (Nat.mul_le_mul_left 64 hpb_le_64).trans (Nat.mul_div_le K 64)
          have h64R : 64 * ((p * b : ℕ) : ℝ) ≤ (K : ℝ) := by exact_mod_cast h64
          linarith
        have h64_pow : ((1 / 64 : ℝ) ^ (1 - 1 / (r : ℝ))) ≤ 1 / 8 := by
          have hexp_ge : (1 / 2 : ℝ) ≤ 1 - 1 / (r : ℝ) := by
            have h2r : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr2
            have : 1 / (r : ℝ) ≤ 1 / 2 := by
              rw [div_le_div_iff₀ hr_pos (by norm_num)]; linarith
            linarith
          calc
            (1 / 64 : ℝ) ^ (1 - 1 / (r : ℝ)) ≤ (1 / 64 : ℝ) ^ (1 / 2 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_ge (by positivity) (by norm_num) hexp_ge
            _ = 1 / 8 := by
              rw [← Real.sqrt_eq_rpow]
              have : (1 / 64 : ℝ) = (1 / 8 : ℝ) ^ 2 := by norm_num
              rw [this, Real.sqrt_sq (by norm_num)]
        calc
          ((p * b : ℕ) : ℝ) ^ (1 - 1 / (r : ℝ))
            ≤ ((1 / 64 : ℝ) * (K : ℝ)) ^ (1 - 1 / (r : ℝ)) :=
                Real.rpow_le_rpow (by positivity) hpb_R hexpN_nn
          _ = (1 / 64 : ℝ) ^ (1 - 1 / (r : ℝ)) * (K : ℝ) ^ (1 - 1 / (r : ℝ)) :=
                Real.mul_rpow (by positivity) hK_pos.le
          _ ≤ (1 / 8 : ℝ) * (K : ℝ) ^ (1 - 1 / (r : ℝ)) := by gcongr
      calc
        ‖∑ n ∈ Finset.Icc (M₀ + 1) (M₀ + p * b), χ (n : ZMod q) -
            ∑ n ∈ Finset.Icc (M₀ + K + 1) (M₀ + K + p * b), χ (n : ZMod q)‖
          ≤ ‖∑ n ∈ Finset.Icc (M₀ + 1) (M₀ + p * b), χ (n : ZMod q)‖ +
              ‖∑ n ∈ Finset.Icc (M₀ + K + 1) (M₀ + K + p * b), χ (n : ZMod q)‖ :=
              norm_sub_le _ _
        _ ≤ 2 * (C_B * ((p * b : ℕ) : ℝ) ^ (1 - 1 / (r : ℝ)) *
              (q : ℝ) ^ (((r : ℝ) + 1) / (4 * (r : ℝ) ^ 2) + ε)) := by linarith
        _ ≤ 2 * (C_B * ((1 / 8 : ℝ) * (K : ℝ) ^ (1 - 1 / (r : ℝ))) *
              (q : ℝ) ^ (((r : ℝ) + 1) / (4 * (r : ℝ) ^ 2) + ε)) := by gcongr
        _ = (1 / 4 : ℝ) * C_B * (K : ℝ) ^ (1 - 1 / (r : ℝ)) *
              (q : ℝ) ^ (((r : ℝ) + 1) / (4 * (r : ℝ) ^ 2) + ε) := by ring
    calc
      ‖∑ p ∈ P_set, ∑ b ∈ Finset.Icc 1 B,
          (∑ n ∈ Finset.Icc (M₀ + 1) (M₀ + p * b), χ (n : ZMod q) -
            ∑ n ∈ Finset.Icc (M₀ + K + 1) (M₀ + K + p * b), χ (n : ZMod q))‖
        ≤ ∑ p ∈ P_set, ‖∑ b ∈ Finset.Icc 1 B,
            (∑ n ∈ Finset.Icc (M₀ + 1) (M₀ + p * b), χ (n : ZMod q) -
              ∑ n ∈ Finset.Icc (M₀ + K + 1) (M₀ + K + p * b), χ (n : ZMod q))‖ :=
            norm_sum_le _ _
      _ ≤ ∑ p ∈ P_set, ∑ b ∈ Finset.Icc 1 B,
            ‖∑ n ∈ Finset.Icc (M₀ + 1) (M₀ + p * b), χ (n : ZMod q) -
              ∑ n ∈ Finset.Icc (M₀ + K + 1) (M₀ + K + p * b), χ (n : ZMod q)‖ :=
            Finset.sum_le_sum fun p _ => norm_sum_le _ _
      _ ≤ ∑ _p ∈ P_set, ∑ _b ∈ Finset.Icc 1 B,
            ((1 / 4 : ℝ) * C_B * (K : ℝ) ^ (1 - 1 / (r : ℝ)) *
              (q : ℝ) ^ (((r : ℝ) + 1) / (4 * (r : ℝ) ^ 2) + ε)) :=
            Finset.sum_le_sum fun p hp => Finset.sum_le_sum fun b hb => hterm_err p hp b hb
      _ = (P_set.card : ℝ) * (B : ℝ) *
            ((1 / 4 : ℝ) * C_B * (K : ℝ) ^ (1 - 1 / (r : ℝ)) *
              (q : ℝ) ^ (((r : ℝ) + 1) / (4 * (r : ℝ) ^ 2) + ε)) := by
            simp only [Finset.sum_const, nsmul_eq_mul, Nat.card_Icc]
            have hBcard : B + 1 - 1 = B := by omega
            rw [hBcard]; ring
  rw [hnorm_LHS, hPB_sum]
  exact (norm_add_le _ _).trans (by linarith)

private lemma burgess_C_eps_step {r : ℕ} (hr2 : 2 ≤ r) {ε K_r q : ℝ}
    (hε : 0 < ε) (hKr_pos : 0 < K_r) (hq_pos : 0 < q) (hlog_nn : 0 ≤ Real.log q)
    (hq_ge_Q2 : (2 * ((4 * K_r * 1280 * (1 / ε)) ^ (1 / (2 * (r : ℝ))) * 2)) ^ (2 / ε) ≤ q) :
    (4 * K_r * 1280 * Real.log q) ^ (1 / (2 * (r : ℝ))) * 2 ≤ (1 / 2 : ℝ) * q ^ ε := by
  let C_log : ℝ := (4 * K_r * 1280 * (1 / ε)) ^ (1 / (2 * (r : ℝ))) * 2
  have hC_log_pos : 0 < C_log := by positivity
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
  have hlog_eps : Real.log q ≤ q ^ (ε * (r : ℝ)) / (ε * (r : ℝ)) :=
    log_le_rpow_div_of_pos hq_pos (by positivity)
  have hlog_le : Real.log q ≤ (1 / ε) * q ^ (ε * (r : ℝ)) := by
    have hr1_le : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast (by omega : 1 ≤ r)
    have hinv : 1 / (ε * (r : ℝ)) ≤ 1 / ε := by
      rw [div_le_div_iff₀ (by positivity) hε]; nlinarith
    calc
      Real.log q ≤ (1 / (ε * (r : ℝ))) * q ^ (ε * (r : ℝ)) := by
        linarith [show q ^ (ε * (r : ℝ)) / (ε * (r : ℝ)) =
          (1 / (ε * (r : ℝ))) * q ^ (ε * (r : ℝ)) by ring]
      _ ≤ (1 / ε) * q ^ (ε * (r : ℝ)) := by gcongr
  have hC_le_half : C_log ≤ (1 / 2 : ℝ) * q ^ (ε / 2) := by
    have hpow := Real.rpow_le_rpow (by positivity) hq_ge_Q2 (show (0 : ℝ) ≤ ε / 2 by positivity)
    rw [← Real.rpow_mul (by positivity)] at hpow
    have hexp : (2 / ε) * (ε / 2) = 1 := by field_simp
    rw [hexp, Real.rpow_one] at hpow
    change 2 * C_log ≤ q ^ (ε / 2) at hpow
    linarith
  calc
    (4 * K_r * 1280 * Real.log q) ^ (1 / (2 * (r : ℝ))) * 2
      ≤ (4 * K_r * 1280 * ((1 / ε) * q ^ (ε * (r : ℝ)))) ^ (1 / (2 * (r : ℝ))) * 2 := by
          gcongr
    _ = C_log * (q ^ (ε * (r : ℝ))) ^ (1 / (2 * (r : ℝ))) := by
          rw [show 4 * K_r * 1280 * ((1 / ε) * q ^ (ε * (r : ℝ))) =
              (4 * K_r * 1280 * (1 / ε)) * q ^ (ε * (r : ℝ)) by ring,
            Real.mul_rpow (by positivity) (by positivity)]
          dsimp [C_log]; ring
    _ = C_log * q ^ (ε / 2) := by
          congr 1; rw [← Real.rpow_mul hq_pos.le]; congr 1; field_simp
    _ ≤ ((1 / 2 : ℝ) * q ^ (ε / 2)) * q ^ (ε / 2) := by gcongr
    _ = (1 / 2 : ℝ) * q ^ ε := by
          rw [mul_assoc, ← Real.rpow_add hq_pos]; congr 2; ring

theorem burgess_r_step :
    ∀ (r : ℕ) (ε : ℝ), 1 ≤ r → 0 < ε →
      ∃ C_B : ℝ, 0 < C_B ∧
        ∀ (q : ℕ) [NeZero q], Nat.Prime q →
          ∀ (χ : DirichletCharacter ℂ q), χ ≠ 1 →
            ∀ (M N : ℕ), 1 ≤ N →
              ‖Finset.sum (Finset.Icc (M + 1) (M + N)) (fun n => χ (n : ZMod q))‖ ≤
                C_B * (N : ℝ) ^ (1 - 1 / (r : ℝ)) *
                  (q : ℝ) ^ (((r : ℝ) + 1) / (4 * (r : ℝ) ^ 2) + ε) := by
  intro r ε hr hε
  obtain ⟨C_PV, hC_PV_pos, hPV⟩ := polya_vinogradov
  have hlog2q : ∀ (q : ℕ), 1 ≤ q →
      Real.log (2 * (q : ℝ)) ≤ ((2 : ℝ) ^ ε / ε) * (q : ℝ) ^ ε := by
    intro q hq1
    have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq1
    calc
      Real.log (2 * (q : ℝ)) ≤ (2 * (q : ℝ)) ^ ε / ε :=
        log_le_rpow_div_of_pos (by positivity) hε
      _ = ((2 : ℝ) ^ ε * (q : ℝ) ^ ε) / ε := by rw [Real.mul_rpow (by positivity) hq_pos.le]
      _ = ((2 : ℝ) ^ ε / ε) * (q : ℝ) ^ ε := by ring
  by_cases hr1 : r = 1
  · subst hr1
    refine ⟨C_PV * ((2 : ℝ) ^ ε / ε), by positivity, fun q _ hq χ hχ M N _ => ?_⟩
    have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq.pos
    have h1 := hPV q χ hχ M N
    have h2 := hlog2q q hq.one_le
    calc
      ‖∑ n ∈ Finset.Icc (M + 1) (M + N), χ (n : ZMod q)‖
        ≤ C_PV * Real.sqrt (q : ℝ) * Real.log (2 * (q : ℝ)) := h1
      _ ≤ C_PV * Real.sqrt (q : ℝ) * (((2 : ℝ) ^ ε / ε) * (q : ℝ) ^ ε) := by gcongr
      _ = C_PV * ((2 : ℝ) ^ ε / ε) * ((q : ℝ) ^ (1 / (2 : ℝ)) * (q : ℝ) ^ ε) := by
          rw [Real.sqrt_eq_rpow]; ring
      _ = C_PV * ((2 : ℝ) ^ ε / ε) * (N : ℝ) ^ (1 - 1 / ((1 : ℕ) : ℝ)) *
            (q : ℝ) ^ ((((1 : ℕ) : ℝ) + 1) / (4 * ((1 : ℕ) : ℝ) ^ 2) + ε) := by
          rw [← Real.rpow_add hq_pos]
          simp only [Nat.cast_one, div_one, sub_self, Real.rpow_zero, mul_one]
          congr 2; norm_num
  have hr2 : 2 ≤ r := by omega
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
  obtain ⟨A₀, hA₀_1000, hP_density⟩ := exists_dyadic_primes_lower_bound
  let K_r : ℝ := (r ^ (2 * r) : ℝ) + 2 * (r : ℝ)
  have hKr_pos : 0 < K_r := by positivity
  let C_log : ℝ := (4 * K_r * 1280 * (1 / ε)) ^ (1 / (2 * (r : ℝ))) * 2
  have hC_log_pos : 0 < C_log := by positivity
  let Q₁ : ℝ := (max (4 : ℝ) (2 * (A₀ : ℝ))) ^ (8 * r)
  let Q₂ : ℝ := (2 * C_log) ^ (2 / ε)
  let Q₀ : ℕ := ⌈max (max Q₁ Q₂) 16⌉₊
  let C_PV' : ℝ := C_PV * ((2 : ℝ) ^ ε / ε)
  let C_B : ℝ := max (max (Q₀ : ℝ) 128) (max C_PV' 1)
  have hC_B_pos : 0 < C_B := lt_of_lt_of_le (by norm_num) ((le_max_right _ _).trans (le_max_right _ _))
  refine ⟨C_B, hC_B_pos, fun q _ hq χ hχ M N hN1 => ?_⟩
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq.pos
  have hq_ge2 : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq.two_le
  have hexpN_nn : 0 ≤ 1 - 1 / (r : ℝ) := by
    have : 1 / (r : ℝ) ≤ 1 := by rw [div_le_one hr_pos]; exact_mod_cast (by omega : 1 ≤ r)
    linarith
  have hexpq_pos : 0 < ((r : ℝ) + 1) / (4 * (r : ℝ) ^ 2) + ε := by positivity
  by_cases hq_small : q ≤ Q₀
  · have hmod := charSum_Icc_mod hχ M N
    rw [hmod]
    have htriv : ‖∑ n ∈ Finset.Icc (M + 1) (M + N % q), χ (n : ZMod q)‖ ≤ (q : ℝ) := by
      refine (norm_charSum_Icc_le_length χ M (N % q)).trans ?_
      exact_mod_cast (Nat.mod_lt N hq.pos).le
    have hNpow : (1 : ℝ) ≤ (N : ℝ) ^ (1 - 1 / (r : ℝ)) :=
      Real.one_le_rpow (by exact_mod_cast hN1) hexpN_nn
    have hqpow : (1 : ℝ) ≤ (q : ℝ) ^ (((r : ℝ) + 1) / (4 * (r : ℝ) ^ 2) + ε) :=
      Real.one_le_rpow (by exact_mod_cast hq.one_le) hexpq_pos.le
    have hq_le_CB : (q : ℝ) ≤ C_B :=
      (by exact_mod_cast hq_small : (q : ℝ) ≤ (Q₀ : ℝ)).trans
        ((le_max_left _ _).trans (le_max_left _ _))
    calc
      ‖∑ n ∈ Finset.Icc (M + 1) (M + N % q), χ (n : ZMod q)‖
        ≤ (q : ℝ) := htriv
      _ ≤ C_B * 1 * 1 := by linarith
      _ ≤ C_B * (N : ℝ) ^ (1 - 1 / (r : ℝ)) *
            (q : ℝ) ^ (((r : ℝ) + 1) / (4 * (r : ℝ) ^ 2) + ε) := by gcongr
  have hq_gt_Q0 : (Q₀ : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : Q₀ < q)
  have hq_ge_Q1 : Q₁ ≤ (q : ℝ) := by
    have : max (max Q₁ Q₂) 16 ≤ (Q₀ : ℝ) := Nat.le_ceil _
    linarith [le_max_left Q₁ Q₂, le_max_left (max Q₁ Q₂) 16]
  have hq_ge_Q2 : Q₂ ≤ (q : ℝ) := by
    have : max (max Q₁ Q₂) 16 ≤ (Q₀ : ℝ) := Nat.le_ceil _
    linarith [le_max_right Q₁ Q₂, le_max_left (max Q₁ Q₂) 16]
  have hq_ge16 : (16 : ℝ) ≤ (q : ℝ) := by
    have : max (max Q₁ Q₂) 16 ≤ (Q₀ : ℝ) := Nat.le_ceil _
    linarith [le_max_right (max Q₁ Q₂) 16]
  have hmain_lt : ∀ K : ℕ, 1 ≤ K → K < q → ∀ M₀ : ℕ,
      ‖∑ n ∈ Finset.Icc (M₀ + 1) (M₀ + K), χ (n : ZMod q)‖ ≤
        C_B * (K : ℝ) ^ (1 - 1 / (r : ℝ)) *
          (q : ℝ) ^ (((r : ℝ) + 1) / (4 * (r : ℝ) ^ 2) + ε) := by
    intro K
    induction K using Nat.strong_induction_on with
    | ind K ih =>
      intro hK1 hKq M₀
      have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK1
      by_cases hK_small : (K : ℝ) ≤ 128 * (q : ℝ) ^ ((1 : ℝ) / 4 + 1 / (4 * (r : ℝ)))
      · have h128_CB : (128 : ℝ) ≤ C_B := (le_max_right _ _).trans (le_max_left _ _)
        have hK_pow : (K : ℝ) ^ (1 / (r : ℝ)) ≤
            128 * (q : ℝ) ^ (((r : ℝ) + 1) / (4 * (r : ℝ) ^ 2)) := by
          have h128_pow : (128 : ℝ) ^ (1 / (r : ℝ)) ≤ 128 := by
            have hle1 : 1 / (r : ℝ) ≤ 1 := by rw [div_le_one hr_pos]; exact_mod_cast (by omega : 1 ≤ r)
            calc (128 : ℝ) ^ (1 / (r : ℝ)) ≤ (128 : ℝ) ^ (1 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le (by norm_num) hle1
              _ = 128 := Real.rpow_one 128
          calc
            (K : ℝ) ^ (1 / (r : ℝ))
              ≤ (128 * (q : ℝ) ^ ((1 : ℝ) / 4 + 1 / (4 * (r : ℝ)))) ^ (1 / (r : ℝ)) :=
                  Real.rpow_le_rpow hK_pos.le hK_small (by positivity)
            _ = (128 : ℝ) ^ (1 / (r : ℝ)) *
                  ((q : ℝ) ^ ((1 : ℝ) / 4 + 1 / (4 * (r : ℝ)))) ^ (1 / (r : ℝ)) :=
                  Real.mul_rpow (by positivity) (by positivity)
            _ ≤ 128 * ((q : ℝ) ^ ((1 : ℝ) / 4 + 1 / (4 * (r : ℝ)))) ^ (1 / (r : ℝ)) := by gcongr
            _ = 128 * (q : ℝ) ^ (((r : ℝ) + 1) / (4 * (r : ℝ) ^ 2)) := by
                  congr 1; rw [← Real.rpow_mul hq_pos.le]; congr 1; field_simp
        have hq_eps : (q : ℝ) ^ (((r : ℝ) + 1) / (4 * (r : ℝ) ^ 2)) ≤
            (q : ℝ) ^ (((r : ℝ) + 1) / (4 * (r : ℝ) ^ 2) + ε) :=
          Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hq.one_le) (by linarith)
        calc
          ‖∑ n ∈ Finset.Icc (M₀ + 1) (M₀ + K), χ (n : ZMod q)‖
            ≤ (K : ℝ) := norm_charSum_Icc_le_length χ M₀ K
          _ = (K : ℝ) ^ (1 - 1 / (r : ℝ)) * (K : ℝ) ^ (1 / (r : ℝ)) := by
                rw [← Real.rpow_add hK_pos, sub_add_cancel, Real.rpow_one]
          _ ≤ (K : ℝ) ^ (1 - 1 / (r : ℝ)) *
                (128 * (q : ℝ) ^ (((r : ℝ) + 1) / (4 * (r : ℝ) ^ 2))) := by gcongr
          _ ≤ C_B * (K : ℝ) ^ (1 - 1 / (r : ℝ)) *
                (q : ℝ) ^ (((r : ℝ) + 1) / (4 * (r : ℝ) ^ 2) + ε) := by
                have h1 : 128 * (K : ℝ) ^ (1 - 1 / (r : ℝ)) *
                    (q : ℝ) ^ (((r : ℝ) + 1) / (4 * (r : ℝ) ^ 2)) ≤
                    C_B * (K : ℝ) ^ (1 - 1 / (r : ℝ)) *
                      (q : ℝ) ^ (((r : ℝ) + 1) / (4 * (r : ℝ) ^ 2) + ε) := by gcongr
                linarith
      push Not at hK_small
      by_cases hK_large : (q : ℝ) ^ ((1 : ℝ) / 2 + 1 / (4 * (r : ℝ))) ≤ (K : ℝ)
      · have hCPV_CB : C_PV' ≤ C_B := (le_max_left _ _).trans (le_max_right _ _)
        have h1 := hPV q χ hχ M₀ K
        have h2 := hlog2q q hq.one_le
        have hK_pow : (q : ℝ) ^ (((1 : ℝ) / 2 + 1 / (4 * (r : ℝ))) * (1 - 1 / (r : ℝ))) ≤
            (K : ℝ) ^ (1 - 1 / (r : ℝ)) := by
          rw [Real.rpow_mul hq_pos.le]
          exact Real.rpow_le_rpow (by positivity) hK_large hexpN_nn
        have hexp_eq : ((1 : ℝ) / 2 + 1 / (4 * (r : ℝ))) * (1 - 1 / (r : ℝ)) +
            (((r : ℝ) + 1) / (4 * (r : ℝ) ^ 2) + ε) = 1 / 2 + ε := by
          field_simp; ring
        calc
          ‖∑ n ∈ Finset.Icc (M₀ + 1) (M₀ + K), χ (n : ZMod q)‖
            ≤ C_PV * Real.sqrt (q : ℝ) * Real.log (2 * (q : ℝ)) := h1
          _ ≤ C_PV * Real.sqrt (q : ℝ) * (((2 : ℝ) ^ ε / ε) * (q : ℝ) ^ ε) := by gcongr
          _ = C_PV' * (q : ℝ) ^ (1 / 2 + ε) := by
                rw [Real.sqrt_eq_rpow, Real.rpow_add hq_pos]; dsimp [C_PV']; ring
          _ = C_PV' * (q : ℝ) ^ (((1 : ℝ) / 2 + 1 / (4 * (r : ℝ))) * (1 - 1 / (r : ℝ))) *
                (q : ℝ) ^ (((r : ℝ) + 1) / (4 * (r : ℝ) ^ 2) + ε) := by
                symm; rw [mul_assoc, ← Real.rpow_add hq_pos, hexp_eq]
          _ ≤ C_B * (K : ℝ) ^ (1 - 1 / (r : ℝ)) *
                (q : ℝ) ^ (((r : ℝ) + 1) / (4 * (r : ℝ) ^ 2) + ε) := by gcongr
      push Not at hK_large
      let B : ℕ := ⌊(q : ℝ) ^ (1 / (2 * (r : ℝ)))⌋₊
      have hq_2r_ge4 : (4 : ℝ) ≤ (q : ℝ) ^ (1 / (2 * (r : ℝ))) := by
        have h4_le : (4 : ℝ) ^ (8 * r) ≤ (q : ℝ) := by
          have h1 : (4 : ℝ) ≤ max (4 : ℝ) (2 * (A₀ : ℝ)) := le_max_left _ _
          calc (4 : ℝ) ^ (8 * r) ≤ (max (4 : ℝ) (2 * (A₀ : ℝ))) ^ (8 * r) := by gcongr
            _ = Q₁ := rfl
            _ ≤ (q : ℝ) := hq_ge_Q1
        have hpow_le := Real.rpow_le_rpow (by positivity) h4_le (show (0 : ℝ) ≤ 1 / (2 * (r : ℝ)) by positivity)
        rw [← Real.rpow_natCast (4 : ℝ) (8 * r), ← Real.rpow_mul (by positivity)] at hpow_le
        have h4 : (8 * r : ℕ) * (1 / (2 * (r : ℝ))) = (4 : ℝ) := by push_cast; field_simp; ring
        rw [h4] at hpow_le
        have h41 : (4 : ℝ) ≤ (4 : ℝ) ^ (4 : ℝ) := by
          calc (4 : ℝ) = (4 : ℝ) ^ (1 : ℝ) := (Real.rpow_one 4).symm
            _ ≤ (4 : ℝ) ^ (4 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        exact h41.trans hpow_le
      have hB_ub : (B : ℝ) ≤ (q : ℝ) ^ (1 / (2 * (r : ℝ))) := Nat.floor_le (by positivity)
      have hB_lb : (1 / 2 : ℝ) * (q : ℝ) ^ (1 / (2 * (r : ℝ))) ≤ (B : ℝ) := by
        have hlt := Nat.lt_floor_add_one ((q : ℝ) ^ (1 / (2 * (r : ℝ))))
        change (q : ℝ) ^ (1 / (2 * (r : ℝ))) < (B : ℝ) + 1 at hlt
        linarith
      have hB_ge2 : 2 ≤ B := by
        have : (2 : ℝ) ≤ (B : ℝ) := by linarith
        exact_mod_cast this
      have hB_pos : (0 : ℝ) < (B : ℝ) := by exact_mod_cast (by omega : 0 < B)
      have hB_lt_q : B < q := by
        have h1 : (q : ℝ) ^ (1 / (2 * (r : ℝ))) < (q : ℝ) := by
          have hlt1 : 1 / (2 * (r : ℝ)) < 1 := by
            rw [div_lt_one (by positivity)]; exact_mod_cast (by omega : 1 < 2 * r)
          calc (q : ℝ) ^ (1 / (2 * (r : ℝ))) < (q : ℝ) ^ (1 : ℝ) :=
              Real.rpow_lt_rpow_of_exponent_lt (by exact_mod_cast hq.one_lt) hlt1
            _ = (q : ℝ) := Real.rpow_one _
        have : (B : ℝ) < (q : ℝ) := hB_ub.trans_lt h1
        exact_mod_cast this
      let A : ℕ := ⌊(K : ℝ) / (64 * (B : ℝ))⌋₊
      have hA_ratio_ge : 2 * (A₀ : ℝ) ≤ (K : ℝ) / (64 * (B : ℝ)) := by
        have hq8_ge : 2 * (A₀ : ℝ) ≤ (q : ℝ) ^ (1 / (8 : ℝ)) := by
          have h1 : (2 * (A₀ : ℝ)) ^ (8 * r) ≤ (q : ℝ) := by
            have : 2 * (A₀ : ℝ) ≤ max (4 : ℝ) (2 * (A₀ : ℝ)) := le_max_right _ _
            calc (2 * (A₀ : ℝ)) ^ (8 * r) ≤ (max (4 : ℝ) (2 * (A₀ : ℝ))) ^ (8 * r) := by gcongr
              _ = Q₁ := rfl
              _ ≤ (q : ℝ) := hq_ge_Q1
          have h2 := Real.rpow_le_rpow (by positivity) h1 (show (0 : ℝ) ≤ 1 / (8 * (r : ℝ)) by positivity)
          rw [← Real.rpow_natCast _ (8 * r), ← Real.rpow_mul (by positivity)] at h2
          have hexp1 : (8 * r : ℕ) * (1 / (8 * (r : ℝ))) = 1 := by push_cast; field_simp
          rw [hexp1, Real.rpow_one] at h2
          have hle8 : 1 / (8 * (r : ℝ)) ≤ 1 / 8 := by
            rw [div_le_div_iff₀ (by positivity) (by norm_num)]
            have : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
            linarith
          exact h2.trans (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hq.one_le) hle8)
        have h8_le : (q : ℝ) ^ (1 / (8 : ℝ)) ≤ (q : ℝ) ^ ((1 : ℝ) / 4 - 1 / (4 * (r : ℝ))) := by
          apply Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hq.one_le)
          have h2r : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr2
          have : 1 / (4 * (r : ℝ)) ≤ 1 / 8 := by
            rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
          linarith
        have hdiv : 2 * (q : ℝ) ^ ((1 : ℝ) / 4 - 1 / (4 * (r : ℝ))) ≤ (K : ℝ) / (64 * (B : ℝ)) := by
          rw [le_div_iff₀ (by positivity)]
          calc
            2 * (q : ℝ) ^ ((1 : ℝ) / 4 - 1 / (4 * (r : ℝ))) * (64 * (B : ℝ))
              ≤ 2 * (q : ℝ) ^ ((1 : ℝ) / 4 - 1 / (4 * (r : ℝ))) *
                  (64 * (q : ℝ) ^ (1 / (2 * (r : ℝ)))) := by gcongr
            _ = 128 * ((q : ℝ) ^ ((1 : ℝ) / 4 - 1 / (4 * (r : ℝ))) *
                  (q : ℝ) ^ (1 / (2 * (r : ℝ)))) := by ring
            _ = 128 * (q : ℝ) ^ ((1 : ℝ) / 4 + 1 / (4 * (r : ℝ))) := by
                  rw [← Real.rpow_add hq_pos]; congr 2; field_simp; ring
            _ ≤ (K : ℝ) := hK_small.le
        linarith [hq8_ge.trans h8_le]
      have hA_ub : (A : ℝ) ≤ (K : ℝ) / (64 * (B : ℝ)) := Nat.floor_le (by positivity)
      have hA_lb : (1 / 2 : ℝ) * ((K : ℝ) / (64 * (B : ℝ))) ≤ (A : ℝ) := by
        have hlt := Nat.lt_floor_add_one ((K : ℝ) / (64 * (B : ℝ)))
        change (K : ℝ) / (64 * (B : ℝ)) < (A : ℝ) + 1 at hlt
        have hA0_pos : (1000 : ℝ) ≤ (A₀ : ℝ) := by exact_mod_cast hA₀_1000
        linarith
      have hA_ge_A0 : A₀ ≤ A := by
        have : (A₀ : ℝ) ≤ (A : ℝ) := by linarith
        exact_mod_cast this
      have hA_pos : 0 < A := by omega
      have hAB_le : A * B ≤ K / 64 := by
        have h1 : (A : ℝ) * (B : ℝ) ≤ (K : ℝ) / 64 := by
          have := (le_div_iff₀ (by positivity : (0 : ℝ) < 64 * (B : ℝ))).mp hA_ub
          linarith
        have h2 : 64 * (A * B) ≤ K := by
          have : (64 * (A * B) : ℝ) ≤ (K : ℝ) := by linarith
          exact_mod_cast this
        exact (Nat.le_div_iff_mul_le (by norm_num)).mpr (by linarith)
      have h2A_le_K : 2 * A ≤ K := by
        have : A * 2 ≤ A * B := Nat.mul_le_mul_left A hB_ge2
        have : K / 64 ≤ K := Nat.div_le_self K 64
        omega
      have h2AK_lt_q : 2 * A * K < q := by
        have h1 : (2 * A * K : ℝ) < (q : ℝ) := by
          have hK2 : (K : ℝ) ^ 2 < (q : ℝ) ^ (1 + 1 / (2 * (r : ℝ))) := by
            calc
              (K : ℝ) ^ 2 < ((q : ℝ) ^ ((1 : ℝ) / 2 + 1 / (4 * (r : ℝ)))) ^ 2 := by gcongr
              _ = (q : ℝ) ^ (1 + 1 / (2 * (r : ℝ))) := by
                    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hq_pos.le]
                    congr 1; push_cast; field_simp; ring
          have hB_inv : (K : ℝ) / (64 * (B : ℝ)) ≤
              (K : ℝ) / (32 * (q : ℝ) ^ (1 / (2 * (r : ℝ)))) := by
            exact div_le_div_of_nonneg_left hK_pos.le (by positivity) (by linarith)
          calc
            (2 * A * K : ℝ) = 2 * (A : ℝ) * (K : ℝ) := by ring
            _ ≤ 2 * ((K : ℝ) / (32 * (q : ℝ) ^ (1 / (2 * (r : ℝ))))) * (K : ℝ) := by
                  gcongr; exact hA_ub.trans hB_inv
            _ = (K : ℝ) ^ 2 / (16 * (q : ℝ) ^ (1 / (2 * (r : ℝ)))) := by ring
            _ < (q : ℝ) ^ (1 + 1 / (2 * (r : ℝ))) / (16 * (q : ℝ) ^ (1 / (2 * (r : ℝ)))) := by
                  gcongr
            _ = (q : ℝ) / 16 := by
                  rw [Real.rpow_add hq_pos, Real.rpow_one]
                  field_simp
            _ < (q : ℝ) := by linarith
        exact_mod_cast h1
      let P_set := (Finset.Icc (A / 2 + 1) A).filter Nat.Prime
      have hP_lb_log : (A : ℝ) / (10 * Real.log (A : ℝ)) ≤ (P_set.card : ℝ) :=
        hP_density A hA_ge_A0
      have hA_lt_q : (A : ℝ) < (q : ℝ) := by
        have : A < K := by omega
        exact_mod_cast (this.trans hKq)
      have hlogA_le : Real.log (A : ℝ) ≤ Real.log (q : ℝ) :=
        Real.log_le_log (by exact_mod_cast hA_pos) hA_lt_q.le
      have hlogA_pos : 0 < Real.log (A : ℝ) :=
        Real.log_pos (by exact_mod_cast (by omega : 1 < A))
      have hlogq_pos : 0 < Real.log (q : ℝ) :=
        Real.log_pos (by exact_mod_cast hq.one_lt)
      have hP_lb : (K : ℝ) / (1280 * (B : ℝ) * Real.log (q : ℝ)) ≤ (P_set.card : ℝ) := by
        calc
          (K : ℝ) / (1280 * (B : ℝ) * Real.log (q : ℝ))
            = ((1 / 2 : ℝ) * ((K : ℝ) / (64 * (B : ℝ)))) / (10 * Real.log (q : ℝ)) := by ring
          _ ≤ (A : ℝ) / (10 * Real.log (q : ℝ)) := by gcongr
          _ ≤ (A : ℝ) / (10 * Real.log (A : ℝ)) := by gcongr
          _ ≤ (P_set.card : ℝ) := hP_lb_log
      have hP_pos : (0 : ℝ) < (P_set.card : ℝ) :=
        lt_of_lt_of_le (by positivity) hP_lb
      have hP_ne0 : P_set.card ≠ 0 := by
        intro h0; rw [h0, Nat.cast_zero] at hP_pos; exact lt_irrefl 0 hP_pos
      have hp_unit : ∀ p ∈ P_set, IsUnit (p : ZMod q) := by
        intro p hp
        have hp_mem := Finset.mem_filter.mp hp
        have hp_le : p ≤ A := (Finset.mem_Icc.mp hp_mem.1).2
        have hp_pos : 0 < p := hp_mem.2.pos
        have : Fact q.Prime := ⟨hq⟩
        apply isUnit_iff_ne_zero.mpr
        intro h0
        have hdvd := (ZMod.natCast_eq_zero_iff p q).mp h0
        have := Nat.le_of_dvd hp_pos hdvd
        have : A < q := by exact_mod_cast hA_lt_q
        omega
      let S := P_set ×ˢ Finset.Icc (M₀ + 1) (M₀ + K)
      let ν : ZMod q → ℕ := fun x =>
        (S.filter fun pn => (pn.2 : ZMod q) * (pn.1 : ZMod q)⁻¹ = x).card
      have hshift_avg := burgess_shift_avg_step (M₀ := M₀) hq hr2 hC_B_pos hKq hK1
        (by omega : 1 ≤ B) hAB_le hp_unit ih
      have hν_moms := burgess_nu_first_and_second_moment (M := M₀) hq hA_pos hKq h2AK_lt_q h2A_le_K
      have hν1 : ∑ x : ZMod q, (ν x : ℝ) = (P_set.card : ℝ) * (K : ℝ) := by
        have := hν_moms.1; exact_mod_cast this
      have hν2 : ∑ x : ZMod q, (ν x : ℝ) ^ 2 ≤ 4 * (P_set.card : ℝ) * (K : ℝ) := by
        have := hν_moms.2; exact_mod_cast this
      have hmom2r : ∑ x : ZMod q, ‖∑ b ∈ Finset.Icc 1 B, χ (x + (b : ZMod q))‖ ^ (2 * r) ≤
          K_r * (B : ℝ) ^ r * (q : ℝ) := by
        have h1 := burgess_2r_moment_bound (r := r) (B := B) hq hr hB_lt_q hχ
        have hBr_le : (B : ℝ) ^ r ≤ Real.sqrt (q : ℝ) := by
          calc
            (B : ℝ) ^ r ≤ ((q : ℝ) ^ (1 / (2 * (r : ℝ)))) ^ r := by gcongr
            _ = (q : ℝ) ^ (1 / (2 : ℝ)) := by
                  rw [← Real.rpow_natCast _ r, ← Real.rpow_mul hq_pos.le]
                  congr 1; field_simp
            _ = Real.sqrt (q : ℝ) := (Real.sqrt_eq_rpow _).symm
        have hB2r_le : (B : ℝ) ^ (2 * r) * Real.sqrt (q : ℝ) ≤ (B : ℝ) ^ r * (q : ℝ) := by
          have hsplit : (B : ℝ) ^ (2 * r) = (B : ℝ) ^ r * (B : ℝ) ^ r := by
            rw [two_mul, pow_add]
          rw [hsplit]
          calc
            (B : ℝ) ^ r * (B : ℝ) ^ r * Real.sqrt (q : ℝ)
              ≤ (B : ℝ) ^ r * Real.sqrt (q : ℝ) * Real.sqrt (q : ℝ) := by gcongr
            _ = (B : ℝ) ^ r * (Real.sqrt (q : ℝ) * Real.sqrt (q : ℝ)) := by ring
            _ = (B : ℝ) ^ r * (q : ℝ) := by rw [Real.mul_self_sqrt hq_pos.le]
        calc
          ∑ x : ZMod q, ‖∑ b ∈ Finset.Icc 1 B, χ (x + (b : ZMod q))‖ ^ (2 * r)
            ≤ (r ^ (2 * r) : ℝ) * (B : ℝ) ^ r * (q : ℝ) +
                (2 * r : ℝ) * ((B : ℝ) ^ (2 * r) * Real.sqrt (q : ℝ)) := by linarith
          _ ≤ (r ^ (2 * r) : ℝ) * (B : ℝ) ^ r * (q : ℝ) +
                (2 * r : ℝ) * ((B : ℝ) ^ r * (q : ℝ)) := by gcongr
          _ = K_r * (B : ℝ) ^ r * (q : ℝ) := by dsimp [K_r]; ring
      have hW_holder := burgess_holder_step (Finset.univ : Finset (ZMod q)) hr2
        (fun x => (ν x : ℝ)) (fun x => ‖∑ b ∈ Finset.Icc 1 B, χ (x + (b : ZMod q))‖)
        (fun _ => Nat.cast_nonneg _) (fun _ => norm_nonneg _)
      have hW_bound : (∑ x : ZMod q, (ν x : ℝ) * ‖∑ b ∈ Finset.Icc 1 B, χ (x + (b : ZMod q))‖) /
            ((P_set.card : ℝ) * (B : ℝ)) ≤
          (1 / 2 : ℝ) * (K : ℝ) ^ (1 - 1 / (r : ℝ)) *
            (q : ℝ) ^ (((r : ℝ) + 1) / (4 * (r : ℝ) ^ 2) + ε) := by
        have hW_num : ∑ x : ZMod q, (ν x : ℝ) * ‖∑ b ∈ Finset.Icc 1 B, χ (x + (b : ZMod q))‖ ≤
            ((P_set.card : ℝ) * (K : ℝ)) ^ (1 - 1 / (r : ℝ)) *
              (4 * (P_set.card : ℝ) * (K : ℝ)) ^ (1 / (2 * (r : ℝ))) *
              (K_r * (B : ℝ) ^ r * (q : ℝ)) ^ (1 / (2 * (r : ℝ))) := by
          refine hW_holder.trans ?_
          rw [hν1]
          have h1 : (∑ x : ZMod q, (ν x : ℝ) ^ 2) ^ (1 / (2 * (r : ℝ))) ≤
              (4 * (P_set.card : ℝ) * (K : ℝ)) ^ (1 / (2 * (r : ℝ))) :=
            Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ => sq_nonneg _) hν2 (by positivity)
          have h2 : (∑ x : ZMod q, ‖∑ b ∈ Finset.Icc 1 B, χ (x + (b : ZMod q))‖ ^ (2 * r)) ^
                (1 / (2 * (r : ℝ))) ≤
              (K_r * (B : ℝ) ^ r * (q : ℝ)) ^ (1 / (2 * (r : ℝ))) :=
            Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ => pow_nonneg (norm_nonneg _) _)
              hmom2r (by positivity)
          have h12 : ((P_set.card : ℝ) * (K : ℝ)) ^ (1 - 1 / (r : ℝ)) *
                (∑ x : ZMod q, (ν x : ℝ) ^ 2) ^ (1 / (2 * (r : ℝ))) ≤
              ((P_set.card : ℝ) * (K : ℝ)) ^ (1 - 1 / (r : ℝ)) *
                (4 * (P_set.card : ℝ) * (K : ℝ)) ^ (1 / (2 * (r : ℝ))) :=
            mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg (by positivity) _)
          exact mul_le_mul h12 h2
            (Real.rpow_nonneg (Finset.sum_nonneg fun _ _ => pow_nonneg (norm_nonneg _) _) _)
            (mul_nonneg (Real.rpow_nonneg (by positivity) _) (Real.rpow_nonneg (by positivity) _))
        have halg := burgess_algebra_step hr2 hP_pos hK_pos hB_pos hq_pos hKr_pos hlogq_pos
          hP_lb hB_lb hB_ub
        have hC_eps : (4 * K_r * 1280 * Real.log (q : ℝ)) ^ (1 / (2 * (r : ℝ))) * 2 ≤
            (1 / 2 : ℝ) * (q : ℝ) ^ ε :=
          burgess_C_eps_step hr2 hε hKr_pos hq_pos hlogq_pos.le hq_ge_Q2
        calc
          (∑ x : ZMod q, (ν x : ℝ) * ‖∑ b ∈ Finset.Icc 1 B, χ (x + (b : ZMod q))‖) /
              ((P_set.card : ℝ) * (B : ℝ))
            ≤ (((P_set.card : ℝ) * (K : ℝ)) ^ (1 - 1 / (r : ℝ)) *
                (4 * (P_set.card : ℝ) * (K : ℝ)) ^ (1 / (2 * (r : ℝ))) *
                (K_r * (B : ℝ) ^ r * (q : ℝ)) ^ (1 / (2 * (r : ℝ)))) /
                ((P_set.card : ℝ) * (B : ℝ)) := by gcongr
          _ ≤ (4 * K_r * 1280 * Real.log (q : ℝ)) ^ (1 / (2 * (r : ℝ))) * 2 *
                (K : ℝ) ^ (1 - 1 / (r : ℝ)) * (q : ℝ) ^ (((r : ℝ) + 1) / (4 * (r : ℝ) ^ 2)) := halg
          _ ≤ ((1 / 2 : ℝ) * (q : ℝ) ^ ε) *
                (K : ℝ) ^ (1 - 1 / (r : ℝ)) * (q : ℝ) ^ (((r : ℝ) + 1) / (4 * (r : ℝ) ^ 2)) := by
                gcongr
          _ = (1 / 2 : ℝ) * (K : ℝ) ^ (1 - 1 / (r : ℝ)) *
                (q : ℝ) ^ (((r : ℝ) + 1) / (4 * (r : ℝ) ^ 2) + ε) := by
                rw [Real.rpow_add hq_pos]; ring
      have hCB_ge1 : (1 : ℝ) ≤ C_B := (le_max_right _ _).trans (le_max_right _ _)
      have hPB_pos : 0 < (P_set.card : ℝ) * (B : ℝ) := mul_pos hP_pos hB_pos
      have hdiv_avg : ‖∑ n ∈ Finset.Icc (M₀ + 1) (M₀ + K), χ (n : ZMod q)‖ ≤
          (1 / 4 : ℝ) * C_B * (K : ℝ) ^ (1 - 1 / (r : ℝ)) *
            (q : ℝ) ^ (((r : ℝ) + 1) / (4 * (r : ℝ) ^ 2) + ε) +
          (∑ x : ZMod q, (ν x : ℝ) * ‖∑ b ∈ Finset.Icc 1 B, χ (x + (b : ZMod q))‖) /
            ((P_set.card : ℝ) * (B : ℝ)) := by
        have h1 : (P_set.card : ℝ) * (B : ℝ) *
              ‖∑ n ∈ Finset.Icc (M₀ + 1) (M₀ + K), χ (n : ZMod q)‖ ≤
            (P_set.card : ℝ) * (B : ℝ) *
              ((1 / 4 : ℝ) * C_B * (K : ℝ) ^ (1 - 1 / (r : ℝ)) *
                (q : ℝ) ^ (((r : ℝ) + 1) / (4 * (r : ℝ) ^ 2) + ε) +
              (∑ x : ZMod q, (ν x : ℝ) * ‖∑ b ∈ Finset.Icc 1 B, χ (x + (b : ZMod q))‖) /
                ((P_set.card : ℝ) * (B : ℝ))) := by
          rw [mul_add, mul_div_cancel₀ _ hPB_pos.ne']
          exact hshift_avg
        exact le_of_mul_le_mul_left h1 hPB_pos
      have hT_nn : 0 ≤ (K : ℝ) ^ (1 - 1 / (r : ℝ)) *
          (q : ℝ) ^ (((r : ℝ) + 1) / (4 * (r : ℝ) ^ 2) + ε) :=
        mul_nonneg (Real.rpow_nonneg hK_pos.le _) (Real.rpow_nonneg hq_pos.le _)
      have hhalf_le : (1 / 2 : ℝ) * ((K : ℝ) ^ (1 - 1 / (r : ℝ)) *
            (q : ℝ) ^ (((r : ℝ) + 1) / (4 * (r : ℝ) ^ 2) + ε)) ≤
          (1 / 2 : ℝ) * C_B * ((K : ℝ) ^ (1 - 1 / (r : ℝ)) *
            (q : ℝ) ^ (((r : ℝ) + 1) / (4 * (r : ℝ) ^ 2) + ε)) := by
        nlinarith only [hCB_ge1, hT_nn]
      have hCT_nn : 0 ≤ C_B * ((K : ℝ) ^ (1 - 1 / (r : ℝ)) *
          (q : ℝ) ^ (((r : ℝ) + 1) / (4 * (r : ℝ) ^ 2) + ε)) :=
        mul_nonneg hC_B_pos.le hT_nn
      linarith only [hdiv_avg, hW_bound, hhalf_le, hCT_nn]
  rw [charSum_Icc_mod hχ M N]
  by_cases hmod0 : N % q = 0
  · rw [hmod0, show Finset.Icc (M + 1) (M + 0) = ∅ by simp, Finset.sum_empty, norm_zero]
    positivity
  · have hmod1 : 1 ≤ N % q := by omega
    have hmod_lt : N % q < q := Nat.mod_lt N hq.pos
    have hmod_le : ((N % q : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast Nat.mod_le N q
    calc
      ‖∑ n ∈ Finset.Icc (M + 1) (M + N % q), χ (n : ZMod q)‖
        ≤ C_B * ((N % q : ℕ) : ℝ) ^ (1 - 1 / (r : ℝ)) *
            (q : ℝ) ^ (((r : ℝ) + 1) / (4 * (r : ℝ) ^ 2) + ε) := hmain_lt (N % q) hmod1 hmod_lt M
      _ ≤ C_B * (N : ℝ) ^ (1 - 1 / (r : ℝ)) *
            (q : ℝ) ^ (((r : ℝ) + 1) / (4 * (r : ℝ) ^ 2) + ε) := by gcongr

end MainBurgessTheorem

end

end Conjectures.Goldbach.PostgrhPolyaVinogradovBurgessShortChars
