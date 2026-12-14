import Mathlib
import Conjectures.Goldbach.BettinChandee2018TrilinearKloostermanFractions.Common
import Conjectures.Goldbach.BettinChandee2018TrilinearKloostermanFractions.IncompleteKloosterman
import Conjectures.Goldbach.FouvryRadziwill2022PrimeModuliUnbalancedConvolutions.Defs
import Conjectures.Goldbach.FouvryRadziwill2022PrimeModuliUnbalancedConvolutions.DivisorMoments
import Conjectures.Goldbach.FouvryRadziwill2022PrimeModuliUnbalancedConvolutions.PhaseTransform
import Conjectures.Goldbach.FouvryRadziwill2022PrimeModuliUnbalancedConvolutions.Branch2WeilHelpers

open Finset BigOperators

namespace FouvryRadziwill

section InnerCauchySchwarzAndWeil

private noncomputable def q1Block (Q : ℝ) (d d₁ r₁ q₂ : ℕ) : Finset ℕ :=
  (Finset.Icc ⌊Q⌋₊ ⌊2 * Q⌋₊).filter (fun q₁ : ℕ =>
    (q₁ : ℤ) ≡ (r₁ : ℤ) [ZMOD ((d * d₁ : ℕ) : ℤ)] ∧ Nat.Coprime q₁ q₂)

private noncomputable def kernelSum (M Q : ℝ) (a : ℤ) (t : ℝ) (d d₁ r₁ q₂ : ℕ)
    (p₁ p₂ : ℤ × ℕ × ℕ) : ℂ :=
  ∑ q₁ ∈ (Finset.Icc ⌊Q⌋₊ ⌊2 * Q⌋₊).filter (fun q₁ : ℕ =>
      (q₁ : ℤ) ≡ (r₁ : ℤ) [ZMOD ((d * d₁ : ℕ) : ℤ)] ∧
      Nat.Coprime q₁ (Nat.lcm p₁.2.1 p₂.2.1 * q₂)),
    BettinChandee.eC (((combAlpha a d d₁ q₂ p₁ p₂ *
      (BettinChandee.invVal q₁ (Nat.lcm p₁.2.1 p₂.2.1 * q₂) : ℤ) : ℤ) : ℝ) /
      ((Nat.lcm p₁.2.1 p₂.2.1 * q₂ : ℕ) : ℝ)) *
    BettinChandee.eC ((phaseSlope M a t d d₁ p₁.2.1 * (p₁.1 : ℝ) -
      phaseSlope M a t d d₁ p₂.2.1 * (p₂.1 : ℝ)) / ((q₁ : ℝ) * (q₂ : ℝ)))

private lemma sum_norm_sq_innerSum_eq (M N Q : ℝ) (a : ℤ) (t : ℝ) (β : ℕ → ℂ)
    (H d d₁ r₁ r₃ q₂ : ℕ) (hq₂ : 1 ≤ q₂) :
    ∑ q₁ ∈ q1Block Q d d₁ r₁ q₂, ‖innerSum M a t β N H d d₁ r₁ r₃ q₂ q₁‖ ^ 2 =
      ‖∑ pair ∈ validTriples N H d d₁ r₃ ×ˢ validTriples N H d d₁ r₃,
        tripleWeight a β d d₁ r₁ r₃ q₂ pair.1 *
        starRingEnd ℂ (tripleWeight a β d d₁ r₁ r₃ q₂ pair.2) *
        kernelSum M Q a t d d₁ r₁ q₂ pair.1 pair.2‖ := by
  have hreal_sum :
      (((∑ q₁ ∈ q1Block Q d d₁ r₁ q₂, ‖innerSum M a t β N H d d₁ r₁ r₃ q₂ q₁‖ ^ 2 : ℝ) : ℂ)) =
      ∑ pair ∈ validTriples N H d d₁ r₃ ×ˢ validTriples N H d d₁ r₃,
        tripleWeight a β d d₁ r₁ r₃ q₂ pair.1 *
        starRingEnd ℂ (tripleWeight a β d d₁ r₁ r₃ q₂ pair.2) *
        kernelSum M Q a t d d₁ r₁ q₂ pair.1 pair.2 := by
    have h1 :
        (((∑ q₁ ∈ q1Block Q d d₁ r₁ q₂, ‖innerSum M a t β N H d d₁ r₁ r₃ q₂ q₁‖ ^ 2 : ℝ) : ℂ)) =
        ∑ q₁ ∈ q1Block Q d d₁ r₁ q₂,
          innerSum M a t β N H d d₁ r₁ r₃ q₂ q₁ *
            starRingEnd ℂ (innerSum M a t β N H d d₁ r₁ r₃ q₂ q₁) := by
      rw [Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun q₁ _ => ?_
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [h1]
    have h2 : ∀ q₁ ∈ q1Block Q d d₁ r₁ q₂,
        innerSum M a t β N H d d₁ r₁ r₃ q₂ q₁ *
          starRingEnd ℂ (innerSum M a t β N H d d₁ r₁ r₃ q₂ q₁) =
        ∑ pair ∈ validTriples N H d d₁ r₃ ×ˢ validTriples N H d d₁ r₃,
          if Nat.Coprime q₁ pair.1.2.1 ∧ Nat.Coprime q₁ pair.2.2.1 then
            tripleWeight a β d d₁ r₁ r₃ q₂ pair.1 *
            starRingEnd ℂ (tripleWeight a β d d₁ r₁ r₃ q₂ pair.2) *
            (BettinChandee.eC (((combAlpha a d d₁ q₂ pair.1 pair.2 *
              (BettinChandee.invVal q₁ (Nat.lcm pair.1.2.1 pair.2.2.1 * q₂) : ℤ) : ℤ) : ℝ) /
              ((Nat.lcm pair.1.2.1 pair.2.2.1 * q₂ : ℕ) : ℝ)) *
            BettinChandee.eC ((phaseSlope M a t d d₁ pair.1.2.1 * (pair.1.1 : ℝ) -
              phaseSlope M a t d d₁ pair.2.2.1 * (pair.2.1 : ℝ)) / ((q₁ : ℝ) * (q₂ : ℝ))))
          else 0 := by
      intro q₁ hq₁
      have hcop_q2 : Nat.Coprime q₁ q₂ := (Finset.mem_filter.mp hq₁).2.2
      unfold innerSum
      rw [map_sum, Finset.sum_mul_sum, ← Finset.sum_product']
      refine Finset.sum_congr rfl fun pair hpair => ?_
      obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hpair
      have hnu1_pos : 1 ≤ pair.1.2.1 := (validTriples_mem_props hp1).2.1
      have hnu2_pos : 1 ≤ pair.2.2.1 := (validTriples_mem_props hp2).2.1
      by_cases hc1 : Nat.Coprime q₁ pair.1.2.1
      · by_cases hc2 : Nat.Coprime q₁ pair.2.2.1
        · rw [ite_eq_left hc1, ite_eq_left hc2, ite_eq_left ⟨hc1, hc2⟩]
          simp only [map_mul]
          have hcop_R : Nat.Coprime q₁ (Nat.lcm pair.1.2.1 pair.2.2.1 * q₂) :=
            (coprime_lcm_mul_iff q₁ pair.1.2.1 pair.2.2.1 q₂).mpr ⟨hcop_q2, hc1, hc2⟩
          have hcomb := eC_invVal_comb (A₁ := tripleCoeff a d d₁ q₂ pair.1)
            (A₂ := tripleCoeff a d d₁ q₂ pair.2) hnu1_pos hnu2_pos hq₂ hcop_R
          have hph :
              BettinChandee.eC (phaseSlope M a t d d₁ pair.1.2.1 * (pair.1.1 : ℝ) /
                  ((q₁ : ℝ) * (q₂ : ℝ))) *
                starRingEnd ℂ (BettinChandee.eC (phaseSlope M a t d d₁ pair.2.2.1 * (pair.2.1 : ℝ) /
                  ((q₁ : ℝ) * (q₂ : ℝ)))) =
              BettinChandee.eC ((phaseSlope M a t d d₁ pair.1.2.1 * (pair.1.1 : ℝ) -
                phaseSlope M a t d d₁ pair.2.2.1 * (pair.2.1 : ℝ)) / ((q₁ : ℝ) * (q₂ : ℝ))) := by
            rw [BettinChandee.star_eC, ← BettinChandee.eC_add]
            congr 1; ring
          unfold combAlpha
          rw [← hcomb, ← hph]
          ring
        · rw [ite_eq_left hc1, ite_eq_right hc2, map_zero, mul_zero,
            ite_eq_right (fun h => hc2 h.2)]
      · rw [ite_eq_right hc1, zero_mul, ite_eq_right (fun h => hc1 h.1)]
    rw [Finset.sum_congr rfl h2, Finset.sum_comm]
    refine Finset.sum_congr rfl fun pair _ => ?_
    unfold kernelSum
    rw [Finset.mul_sum, Finset.sum_filter]
    have hfilt_eq :
        ∑ q₁ ∈ q1Block Q d d₁ r₁ q₂,
          (if Nat.Coprime q₁ pair.1.2.1 ∧ Nat.Coprime q₁ pair.2.2.1 then
            tripleWeight a β d d₁ r₁ r₃ q₂ pair.1 *
            starRingEnd ℂ (tripleWeight a β d d₁ r₁ r₃ q₂ pair.2) *
            (BettinChandee.eC (((combAlpha a d d₁ q₂ pair.1 pair.2 *
              (BettinChandee.invVal q₁ (Nat.lcm pair.1.2.1 pair.2.2.1 * q₂) : ℤ) : ℤ) : ℝ) /
              ((Nat.lcm pair.1.2.1 pair.2.2.1 * q₂ : ℕ) : ℝ)) *
            BettinChandee.eC ((phaseSlope M a t d d₁ pair.1.2.1 * (pair.1.1 : ℝ) -
              phaseSlope M a t d d₁ pair.2.2.1 * (pair.2.1 : ℝ)) / ((q₁ : ℝ) * (q₂ : ℝ))))
          else 0) =
        ∑ q₁ ∈ Finset.Icc ⌊Q⌋₊ ⌊2 * Q⌋₊,
          (if (q₁ : ℤ) ≡ (r₁ : ℤ) [ZMOD ((d * d₁ : ℕ) : ℤ)] ∧
              Nat.Coprime q₁ (Nat.lcm pair.1.2.1 pair.2.2.1 * q₂) then
            tripleWeight a β d d₁ r₁ r₃ q₂ pair.1 *
            starRingEnd ℂ (tripleWeight a β d d₁ r₁ r₃ q₂ pair.2) *
            (BettinChandee.eC (((combAlpha a d d₁ q₂ pair.1 pair.2 *
              (BettinChandee.invVal q₁ (Nat.lcm pair.1.2.1 pair.2.2.1 * q₂) : ℤ) : ℤ) : ℝ) /
              ((Nat.lcm pair.1.2.1 pair.2.2.1 * q₂ : ℕ) : ℝ)) *
            BettinChandee.eC ((phaseSlope M a t d d₁ pair.1.2.1 * (pair.1.1 : ℝ) -
              phaseSlope M a t d d₁ pair.2.2.1 * (pair.2.1 : ℝ)) / ((q₁ : ℝ) * (q₂ : ℝ))))
          else 0) := by
      unfold q1Block
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun q₁ _ => ?_
      by_cases hA : (q₁ : ℤ) ≡ (r₁ : ℤ) [ZMOD ((d * d₁ : ℕ) : ℤ)] ∧ Nat.Coprime q₁ q₂
      · by_cases hB : Nat.Coprime q₁ pair.1.2.1 ∧ Nat.Coprime q₁ pair.2.2.1
        · have hR : (q₁ : ℤ) ≡ (r₁ : ℤ) [ZMOD ((d * d₁ : ℕ) : ℤ)] ∧
              Nat.Coprime q₁ (Nat.lcm pair.1.2.1 pair.2.2.1 * q₂) :=
            ⟨hA.1, (coprime_lcm_mul_iff q₁ pair.1.2.1 pair.2.2.1 q₂).mpr ⟨hA.2, hB.1, hB.2⟩⟩
          rw [ite_eq_left hA, ite_eq_left hB, ite_eq_left hR]
        · have hR : ¬ ((q₁ : ℤ) ≡ (r₁ : ℤ) [ZMOD ((d * d₁ : ℕ) : ℤ)] ∧
              Nat.Coprime q₁ (Nat.lcm pair.1.2.1 pair.2.2.1 * q₂)) := fun h => by
            have hc := (coprime_lcm_mul_iff q₁ pair.1.2.1 pair.2.2.1 q₂).mp h.2
            exact hB ⟨hc.2.1, hc.2.2⟩
          rw [ite_eq_left hA, ite_eq_right hB, ite_eq_right hR]
      · have hR : ¬ ((q₁ : ℤ) ≡ (r₁ : ℤ) [ZMOD ((d * d₁ : ℕ) : ℤ)] ∧
            Nat.Coprime q₁ (Nat.lcm pair.1.2.1 pair.2.2.1 * q₂)) := fun h => by
          have hc := (coprime_lcm_mul_iff q₁ pair.1.2.1 pair.2.2.1 q₂).mp h.2
          exact hA ⟨h.1, hc.1⟩
        rw [ite_eq_right hA, ite_eq_right hR]
    exact hfilt_eq
  have hnn : 0 ≤ ∑ q₁ ∈ q1Block Q d d₁ r₁ q₂, ‖innerSum M a t β N H d d₁ r₁ r₃ q₂ q₁‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  rw [← hreal_sum, Complex.norm_real, Real.norm_of_nonneg hnn]

private lemma card_Icc_Q_le {Q : ℝ} (hQ : 2 < Q) :
    ((Finset.Icc ⌊Q⌋₊ ⌊2 * Q⌋₊).card : ℝ) ≤ 2 * Q := by
  have hL : 1 ≤ ⌊Q⌋₊ := Nat.le_floor (by norm_cast; linarith only [hQ])
  have hcard : (Finset.Icc ⌊Q⌋₊ ⌊2 * Q⌋₊).card ≤ ⌊2 * Q⌋₊ := by
    rw [Nat.card_Icc]; omega
  calc
    ((Finset.Icc ⌊Q⌋₊ ⌊2 * Q⌋₊).card : ℝ) ≤ (⌊2 * Q⌋₊ : ℝ) := by exact_mod_cast hcard
    _ ≤ 2 * Q := Nat.floor_le (by linarith only [hQ])

private lemma kernelSum_trivial_bound {M Q : ℝ} (hQ : 2 < Q) (a : ℤ) (t : ℝ)
    (d d₁ r₁ q₂ : ℕ) (p₁ p₂ : ℤ × ℕ × ℕ) :
    ‖kernelSum M Q a t d d₁ r₁ q₂ p₁ p₂‖ ≤ 2 * Q := by
  unfold kernelSum
  calc
    ‖∑ q₁ ∈ (Finset.Icc ⌊Q⌋₊ ⌊2 * Q⌋₊).filter (fun q₁ : ℕ =>
        (q₁ : ℤ) ≡ (r₁ : ℤ) [ZMOD ((d * d₁ : ℕ) : ℤ)] ∧
        Nat.Coprime q₁ (Nat.lcm p₁.2.1 p₂.2.1 * q₂)),
      BettinChandee.eC (((combAlpha a d d₁ q₂ p₁ p₂ *
        (BettinChandee.invVal q₁ (Nat.lcm p₁.2.1 p₂.2.1 * q₂) : ℤ) : ℤ) : ℝ) /
        ((Nat.lcm p₁.2.1 p₂.2.1 * q₂ : ℕ) : ℝ)) *
      BettinChandee.eC ((phaseSlope M a t d d₁ p₁.2.1 * (p₁.1 : ℝ) -
        phaseSlope M a t d d₁ p₂.2.1 * (p₂.1 : ℝ)) / ((q₁ : ℝ) * (q₂ : ℝ)))‖
      ≤ ∑ _q₁ ∈ (Finset.Icc ⌊Q⌋₊ ⌊2 * Q⌋₊).filter (fun q₁ : ℕ =>
          (q₁ : ℤ) ≡ (r₁ : ℤ) [ZMOD ((d * d₁ : ℕ) : ℤ)] ∧
          Nat.Coprime q₁ (Nat.lcm p₁.2.1 p₂.2.1 * q₂)), (1 : ℝ) := by
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ => ?_)
          rw [norm_mul, BettinChandee.norm_eC, BettinChandee.norm_eC, mul_one]
    _ = (((Finset.Icc ⌊Q⌋₊ ⌊2 * Q⌋₊).filter (fun q₁ : ℕ =>
          (q₁ : ℤ) ≡ (r₁ : ℤ) [ZMOD ((d * d₁ : ℕ) : ℤ)] ∧
          Nat.Coprime q₁ (Nat.lcm p₁.2.1 p₂.2.1 * q₂))).card : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_one]
    _ ≤ ((Finset.Icc ⌊Q⌋₊ ⌊2 * Q⌋₊).card : ℝ) := by
          exact_mod_cast Finset.card_filter_le _ _
    _ ≤ 2 * Q := card_Icc_Q_le hQ

private lemma abs_phaseSlope_le {M N x : ℝ} {a : ℤ} {t : ℝ} {d d₁ ν₁' : ℕ}
    (hN : 2 ≤ N) (hM : 0 ≤ M) (hx_hi : x ≤ 4 * M * N)
    (ha_hi : (a.natAbs : ℝ) ≤ x / 12) (ht_lo : 1 / 2 ≤ t) (ht_hi : t ≤ 5 / 2)
    (hn1 : d * d₁ * ν₁' ∈ Finset.Ioc ⌊N⌋₊ ⌊2 * N⌋₊) :
    |phaseSlope M a t d d₁ ν₁'| ≤ 3 * M := by
  unfold phaseSlope
  have hn1_gt : N < ((d * d₁ * ν₁' : ℕ) : ℝ) := dyadic2_gt (by linarith only [hN]) hn1
  have hn1_pos : (0 : ℝ) < ((d * d₁ * ν₁' : ℕ) : ℝ) := by linarith only [hN, hn1_gt]
  have ha_abs : |(a : ℝ)| ≤ M * N / 3 := by
    have : |(a : ℝ)| = (a.natAbs : ℝ) := by
      rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
    rw [this]
    linarith only [hx_hi, ha_hi]
  have h1 : |(a : ℝ) / ((d * d₁ * ν₁' : ℕ) : ℝ)| ≤ M / 3 := by
    rw [abs_div, abs_of_pos hn1_pos, div_le_iff₀ hn1_pos]
    have : (M / 3) * N ≤ (M / 3) * ((d * d₁ * ν₁' : ℕ) : ℝ) :=
      mul_le_mul_of_nonneg_left hn1_gt.le (by linarith only [hM])
    linarith only [ha_abs, this]
  have h2 : |t * M| ≤ 5 / 2 * M := by
    rw [abs_of_nonneg (mul_nonneg (by linarith only [ht_lo]) hM)]
    nlinarith only [ht_hi, hM]
  have htri : |(a : ℝ) / ((d * d₁ * ν₁' : ℕ) : ℝ) - t * M| ≤
      |(a : ℝ) / ((d * d₁ * ν₁' : ℕ) : ℝ)| + |t * M| := abs_sub _ _
  linarith only [htri, h1, h2, hM]

private lemma kernelSum_offdiag_bound {M N x Q C_div ε : ℝ} {H d d₁ r₁ r₃ q₂ : ℕ}
    {a : ℤ} {t : ℝ} {p₁ p₂ : ℤ × ℕ × ℕ}
    (hN : 2 ≤ N) (hNM : N ≤ M) (hx_hi : x ≤ 4 * M * N)
    (hQx : Q ≤ x) (hH : 1 ≤ H) (hHQ : 16 * (H : ℝ) * (2 * N) ^ 3 < Q)
    (ha_hi : (a.natAbs : ℝ) ≤ x / 12) (ht_lo : 1 / 2 ≤ t) (ht_hi : t ≤ 5 / 2)
    (hd : 1 ≤ d) (hd₁ : 1 ≤ d₁)
    (hq₂ : q₂ ∈ primeSet Q a)
    (hp₁ : p₁ ∈ validTriples N H d d₁ r₃) (hp₂ : p₂ ∈ validTriples N H d d₁ r₃)
    (hndvd : ¬ (q₂ : ℤ) ∣ combAlpha a d d₁ q₂ p₁ p₂)
    (hC_div : 0 < C_div) (hε : 0 < ε)
    (hdiv : ∀ n : ℕ, 1 ≤ n → tau n ≤ C_div * (n : ℝ) ^ ε) :
    ‖kernelSum M Q a t d d₁ r₁ q₂ p₁ p₂‖ ≤
      11200 * C_div ^ 2 * (1 / ε + 1) * (1 + (H : ℝ) * M / Q ^ 2) *
        x ^ (5 * ε) * N * Real.sqrt Q := by
  obtain ⟨h1024, _, h16N2, _⟩ := regime_Q_bounds hN hH hHQ
  obtain ⟨hq2_lo, hq2_hi, hq2_p, _⟩ := primeSet_bounds (by linarith only [h1024]) hq₂
  obtain ⟨hh1, hnu1_lo, hnu1_hi, _, _, hn1, hn2, hcop1a, _, _⟩ := validTriples_mem_props hp₁
  obtain ⟨hh2, hnu1'_lo, hnu1'_hi, _, _, hn1', _, hcop2a, _, _⟩ := validTriples_mem_props hp₂
  have hN_nn : 0 ≤ N := by linarith only [hN]
  have hM_nn : 0 ≤ M := by linarith only [hN, hNM]
  have hQ_pos : 0 < Q := by linarith only [h1024]
  have hx_ge1 : 1 ≤ x := by linarith only [h1024, hQx]
  have hx_pos : 0 < x := by linarith only [hx_ge1]
  have hL_pos : 1 ≤ ⌊Q⌋₊ := Nat.le_floor (by norm_cast; linarith only [h1024])
  have hLR : ⌊Q⌋₊ ≤ ⌊2 * Q⌋₊ := Nat.floor_mono (by linarith only [hQ_pos])
  have hq2_pos : 1 ≤ q₂ := hq2_p.one_le
  set L_lcm : ℕ := Nat.lcm p₁.2.1 p₂.2.1
  set R_mod : ℕ := L_lcm * q₂
  have hL_lcm_pos : 1 ≤ L_lcm := Nat.pos_of_ne_zero (Nat.lcm_ne_zero (by omega) (by omega))
  have hR_pos : 1 ≤ R_mod := Nat.mul_pos hL_lcm_pos hq2_pos
  have hd_le : d ≤ ⌊2 * N⌋₊ := by
    have h1 := (Finset.mem_Ioc.mp hn2).2
    have h2 : d ≤ d * p₁.2.2 := Nat.le_mul_of_pos_right d (by omega)
    omega
  have hd1_le : d₁ ≤ ⌊2 * N⌋₊ := by
    have h1 := (Finset.mem_Ioc.mp hn1).2
    have h2 : d₁ ≤ d * d₁ * p₁.2.1 := by
      have ha : d₁ ≤ d * d₁ := Nat.le_mul_of_pos_left d₁ (by omega)
      have hb : d * d₁ ≤ d * d₁ * p₁.2.1 := Nat.le_mul_of_pos_right _ (by omega)
      omega
    omega
  have hcop_dd1_R : Nat.Coprime (d * d₁) R_mod := by
    have hc_lcm : Nat.Coprime (d * d₁) L_lcm :=
      (hcop1a.symm.mul_right hcop2a.symm).coprime_dvd_right
        (Nat.lcm_dvd (dvd_mul_right _ _) (dvd_mul_left _ _))
    have hc_q2 : Nat.Coprime (d * d₁) q₂ :=
      ((coprime_of_le_two_N_primeSet hN hH hHQ hq₂ hd hd_le).1).mul_left
        ((coprime_of_le_two_N_primeSet hN hH hHQ hq₂ hd₁ hd1_le).1)
    exact hc_lcm.mul_right hc_q2
  let C_num : ℝ := (phaseSlope M a t d d₁ p₁.2.1 * (p₁.1 : ℝ) -
    phaseSlope M a t d d₁ p₂.2.1 * (p₂.1 : ℝ)) / (q₂ : ℝ)
  let φ : ℕ → ℝ := fun q₁ => C_num / (q₁ : ℝ)
  have hφ_eq : ∀ q₁ : ℕ,
      (phaseSlope M a t d d₁ p₁.2.1 * (p₁.1 : ℝ) -
        phaseSlope M a t d d₁ p₂.2.1 * (p₂.1 : ℝ)) / ((q₁ : ℝ) * (q₂ : ℝ)) = φ q₁ := fun q₁ => by
    dsimp only [φ, C_num]; ring
  set V : ℝ := 24 * (H : ℝ) * M / Q ^ 2
  have hV_nn : 0 ≤ V := by positivity
  have hvar : ∑ q₁ ∈ Finset.Ico ⌊Q⌋₊ ⌊2 * Q⌋₊, |φ q₁ - φ (q₁ + 1)| ≤ V := by
    have h1 := total_variation_div_nat_le hL_pos hLR C_num
    have hnum_bd : |phaseSlope M a t d d₁ p₁.2.1 * (p₁.1 : ℝ) -
        phaseSlope M a t d d₁ p₂.2.1 * (p₂.1 : ℝ)| ≤ 6 * M * (H : ℝ) := by
      have hs1 := abs_phaseSlope_le hN hM_nn hx_hi ha_hi ht_lo ht_hi hn1
      have hs2 := abs_phaseSlope_le hN hM_nn hx_hi ha_hi ht_lo ht_hi hn1'
      have hh1_abs : |(p₁.1 : ℝ)| ≤ (H : ℝ) := by
        have := Finset.mem_Icc.mp (Finset.mem_filter.mp hh1).1
        rw [abs_le]; constructor <;> exact_mod_cast (by omega : _ ≤ _)
      have hh2_abs : |(p₂.1 : ℝ)| ≤ (H : ℝ) := by
        have := Finset.mem_Icc.mp (Finset.mem_filter.mp hh2).1
        rw [abs_le]; constructor <;> exact_mod_cast (by omega : _ ≤ _)
      have ht := abs_sub (phaseSlope M a t d d₁ p₁.2.1 * (p₁.1 : ℝ))
        (phaseSlope M a t d d₁ p₂.2.1 * (p₂.1 : ℝ))
      rw [abs_mul, abs_mul] at ht
      have hm1 := mul_le_mul hs1 hh1_abs (abs_nonneg _) (by linarith only [hM_nn])
      have hm2 := mul_le_mul hs2 hh2_abs (abs_nonneg _) (by linarith only [hM_nn])
      linarith only [ht, hm1, hm2]
    have hL_gt : Q / 2 < (⌊Q⌋₊ : ℝ) := by
      have := Nat.lt_floor_add_one Q
      linarith only [h1024, this]
    have hC_bd : |C_num| / (⌊Q⌋₊ : ℝ) ≤ V := by
      dsimp only [C_num, V]
      rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < (q₂ : ℝ)), div_div]
      have hden_ge : (Q / 2) * (Q / 2) ≤ (q₂ : ℝ) * (⌊Q⌋₊ : ℝ) :=
        mul_le_mul hq2_lo.le hL_gt.le (by positivity) (by positivity)
      calc
        |phaseSlope M a t d d₁ p₁.2.1 * (p₁.1 : ℝ) -
            phaseSlope M a t d d₁ p₂.2.1 * (p₂.1 : ℝ)| / ((q₂ : ℝ) * (⌊Q⌋₊ : ℝ))
          ≤ (6 * M * (H : ℝ)) / ((Q / 2) * (Q / 2)) :=
            div_le_div₀ (by positivity) hnum_bd (by positivity) hden_ge
        _ = 24 * (H : ℝ) * M / Q ^ 2 := by field_simp [hQ_pos.ne']; ring
    exact h1.trans hC_bd
  have hkl := BettinChandee.incomplete_kloosterman_ap_phase
    ⌊Q⌋₊ ⌊2 * Q⌋₊ (d * d₁) R_mod 1 (Nat.mul_pos hd hd₁) hR_pos le_rfl (r₁ : ℤ)
    (combAlpha a d d₁ q₂ p₁ p₂) φ V hV_nn hvar
  dsimp only at hkl
  have hgcd_one : Nat.gcd (d * d₁) R_mod = 1 := hcop_dd1_R.gcd_eq_one
  have hgi_one : BettinChandee.gcdInfty (d * d₁) R_mod = 1 :=
    BettinChandee.gcdInfty_eq_one_of_coprime hR_pos hcop_dd1_R
  rw [hgcd_one, hgi_one, Nat.div_one, mul_one] at hkl
  have hker_eq :
      kernelSum M Q a t d d₁ r₁ q₂ p₁ p₂ =
      ∑ x ∈ (Finset.Icc ⌊Q⌋₊ ⌊2 * Q⌋₊).filter (fun x : ℕ =>
          (x : ℤ) ≡ (r₁ : ℤ) [ZMOD ((d * d₁ : ℕ) : ℤ)] ∧ Nat.Coprime x R_mod),
        BettinChandee.eC (((combAlpha a d d₁ q₂ p₁ p₂ *
          (BettinChandee.invVal x R_mod : ℤ) : ℤ) : ℝ) / (R_mod : ℝ)) *
        BettinChandee.eC (φ x) := by
    unfold kernelSum
    refine Finset.sum_congr rfl fun q₁ _ => ?_
    rw [hφ_eq q₁]
  rw [hker_eq]
  have hcop_alpha_q2 : Nat.Coprime (combAlpha a d d₁ q₂ p₁ p₂).natAbs q₂ := by
    have hndvd_nat : ¬ q₂ ∣ (combAlpha a d d₁ q₂ p₁ p₂).natAbs :=
      fun h => hndvd (Int.natCast_dvd.mpr h)
    exact (hq2_p.coprime_iff_not_dvd.mpr hndvd_nat).symm
  have hgcd_alpha_le : Nat.gcd (combAlpha a d d₁ q₂ p₁ p₂).natAbs R_mod ≤ L_lcm := by
    dsimp only [R_mod]
    rw [Nat.gcd_comm, hcop_alpha_q2.symm.gcd_mul_right_cancel L_lcm, Nat.gcd_comm]
    exact Nat.le_of_dvd hL_lcm_pos (Nat.gcd_dvd_right _ _)
  have hlen_le : ((⌊2 * Q⌋₊ + 1 - ⌊Q⌋₊ : ℕ) : ℝ) ≤ 2 * Q := by
    have h1 : ⌊2 * Q⌋₊ + 1 - ⌊Q⌋₊ ≤ ⌊2 * Q⌋₊ := by omega
    calc
      ((⌊2 * Q⌋₊ + 1 - ⌊Q⌋₊ : ℕ) : ℝ) ≤ (⌊2 * Q⌋₊ : ℝ) := by exact_mod_cast h1
      _ ≤ 2 * Q := Nat.floor_le (by linarith only [hQ_pos])
  have hterm1 :
      (Nat.gcd (combAlpha a d d₁ q₂ p₁ p₂).natAbs R_mod : ℝ) *
        (((⌊2 * Q⌋₊ + 1 - ⌊Q⌋₊ : ℕ) : ℝ) / ((R_mod : ℝ) * ((d * d₁ : ℕ) : ℝ))) ≤ 4 := by
    have hdd1_ge1 : (1 : ℝ) ≤ ((d * d₁ : ℕ) : ℝ) := by
      exact_mod_cast Nat.mul_pos hd hd₁
    have hR_ge : (L_lcm : ℝ) * (Q / 2) ≤ (R_mod : ℝ) * ((d * d₁ : ℕ) : ℝ) := by
      have h1 : (L_lcm : ℝ) * (Q / 2) ≤ (L_lcm : ℝ) * (q₂ : ℝ) :=
        mul_le_mul_of_nonneg_left hq2_lo.le (Nat.cast_nonneg _)
      have h2 : (R_mod : ℝ) = (L_lcm : ℝ) * (q₂ : ℝ) := by dsimp [R_mod]; push_cast; ring
      have h3 : (R_mod : ℝ) * 1 ≤ (R_mod : ℝ) * ((d * d₁ : ℕ) : ℝ) :=
        mul_le_mul_of_nonneg_left hdd1_ge1 (Nat.cast_nonneg _)
      linarith only [h1, h2, h3]
    have hL_lcm_posR : (0 : ℝ) < (L_lcm : ℝ) := by exact_mod_cast hL_lcm_pos
    calc
      (Nat.gcd (combAlpha a d d₁ q₂ p₁ p₂).natAbs R_mod : ℝ) *
          (((⌊2 * Q⌋₊ + 1 - ⌊Q⌋₊ : ℕ) : ℝ) / ((R_mod : ℝ) * ((d * d₁ : ℕ) : ℝ)))
        ≤ (L_lcm : ℝ) * ((2 * Q) / ((L_lcm : ℝ) * (Q / 2))) :=
          mul_le_mul (by exact_mod_cast hgcd_alpha_le)
            (div_le_div₀ (by positivity) hlen_le (by positivity) hR_ge)
            (by positivity) (Nat.cast_nonneg _)
      _ = 4 := by field_simp [hL_lcm_posR.ne', hQ_pos.ne']; ring
  have htauR_ge1 : 1 ≤ tau R_mod := tau_pos hR_pos
  have hlogR_ge1 : 1 ≤ Real.log (R_mod : ℝ) + 1 := by
    have := Real.log_nonneg (by exact_mod_cast hR_pos : (1 : ℝ) ≤ (R_mod : ℝ))
    linarith only [this]
  have hsqrtR_ge1 : 1 ≤ Real.sqrt (R_mod : ℝ) := by
    rw [Real.le_sqrt (by norm_num) (Nat.cast_nonneg _)]
    norm_num
    exact_mod_cast hR_pos
  have hcomb_inner :
      ((Nat.divisors R_mod).card : ℝ) * (Nat.gcd (combAlpha a d d₁ q₂ p₁ p₂).natAbs R_mod : ℝ) *
        (((⌊2 * Q⌋₊ + 1 - ⌊Q⌋₊ : ℕ) : ℝ) / ((R_mod : ℝ) * ((d * d₁ : ℕ) : ℝ))) +
      3 * (((1 : ℕ) : ℝ) / ((1 : ℕ) : ℝ)) * ((Nat.divisors R_mod).card : ℝ) ^ 2 *
        (Real.log (R_mod : ℝ) + 1) * Real.sqrt (R_mod : ℝ) ≤
      7 * tau R_mod ^ 2 * (Real.log (R_mod : ℝ) + 1) * Real.sqrt (R_mod : ℝ) := by
    change tau R_mod * (Nat.gcd (combAlpha a d d₁ q₂ p₁ p₂).natAbs R_mod : ℝ) *
        (((⌊2 * Q⌋₊ + 1 - ⌊Q⌋₊ : ℕ) : ℝ) / ((R_mod : ℝ) * ((d * d₁ : ℕ) : ℝ))) +
      3 * (((1 : ℕ) : ℝ) / ((1 : ℕ) : ℝ)) * tau R_mod ^ 2 *
        (Real.log (R_mod : ℝ) + 1) * Real.sqrt (R_mod : ℝ) ≤ _
    have h1 : tau R_mod * ((Nat.gcd (combAlpha a d d₁ q₂ p₁ p₂).natAbs R_mod : ℝ) *
        (((⌊2 * Q⌋₊ + 1 - ⌊Q⌋₊ : ℕ) : ℝ) / ((R_mod : ℝ) * ((d * d₁ : ℕ) : ℝ)))) ≤
        4 * tau R_mod := by
      have := mul_le_mul_of_nonneg_left hterm1 (tau_nonneg R_mod)
      linarith only [this]
    have h2 : tau R_mod ≤ tau R_mod ^ 2 * (Real.log (R_mod : ℝ) + 1) * Real.sqrt (R_mod : ℝ) := by
      have hsq : tau R_mod ≤ tau R_mod ^ 2 := by nlinarith only [htauR_ge1]
      have hm1 : tau R_mod ^ 2 ≤ tau R_mod ^ 2 * (Real.log (R_mod : ℝ) + 1) :=
        le_mul_of_one_le_right (sq_nonneg _) hlogR_ge1
      have hm2 : tau R_mod ^ 2 * (Real.log (R_mod : ℝ) + 1) ≤
          tau R_mod ^ 2 * (Real.log (R_mod : ℝ) + 1) * Real.sqrt (R_mod : ℝ) :=
        le_mul_of_one_le_right (by positivity) hsqrtR_ge1
      linarith only [hsq, hm1, hm2]
    simp only [Nat.cast_one, mul_one, div_one]
    have hassoc : tau R_mod * (Nat.gcd (combAlpha a d d₁ q₂ p₁ p₂).natAbs R_mod : ℝ) *
        (((⌊2 * Q⌋₊ + 1 - ⌊Q⌋₊ : ℕ) : ℝ) / ((R_mod : ℝ) * ((d * d₁ : ℕ) : ℝ))) =
        tau R_mod * ((Nat.gcd (combAlpha a d d₁ q₂ p₁ p₂).natAbs R_mod : ℝ) *
        (((⌊2 * Q⌋₊ + 1 - ⌊Q⌋₊ : ℕ) : ℝ) / ((R_mod : ℝ) * ((d * d₁ : ℕ) : ℝ)))) := by ring
    linarith only [h1, h2, hassoc]
  have hL_lcm_le : (L_lcm : ℝ) ≤ 4 * N ^ 2 := by
    have h1 : L_lcm ≤ p₁.2.1 * p₂.2.1 :=
      Nat.le_of_dvd (Nat.mul_pos hnu1_lo hnu1'_lo)
        (Nat.lcm_dvd (dvd_mul_right _ _) (dvd_mul_left _ _))
    have h2 : L_lcm ≤ ⌊2 * N⌋₊ * ⌊2 * N⌋₊ := h1.trans (Nat.mul_le_mul hnu1_hi hnu1'_hi)
    have hfl : (⌊2 * N⌋₊ : ℝ) ≤ 2 * N := Nat.floor_le (by linarith only [hN_nn])
    have h3 : (L_lcm : ℝ) ≤ (⌊2 * N⌋₊ : ℝ) * (⌊2 * N⌋₊ : ℝ) := by exact_mod_cast h2
    calc
      (L_lcm : ℝ) ≤ (⌊2 * N⌋₊ : ℝ) * (⌊2 * N⌋₊ : ℝ) := h3
      _ ≤ (2 * N) * (2 * N) := mul_le_mul hfl hfl (Nat.cast_nonneg _) (by linarith only [hN_nn])
      _ = 4 * N ^ 2 := by ring
  have hR_le_8N2Q : (R_mod : ℝ) ≤ 8 * N ^ 2 * Q := by
    have h1 : (R_mod : ℝ) = (L_lcm : ℝ) * (q₂ : ℝ) := by dsimp [R_mod]; push_cast; ring
    rw [h1]
    calc
      (L_lcm : ℝ) * (q₂ : ℝ) ≤ (4 * N ^ 2) * (2 * Q) :=
        mul_le_mul hL_lcm_le hq2_hi (Nat.cast_nonneg _) (by positivity)
      _ = 8 * N ^ 2 * Q := by ring
  have hR_le_x2 : (R_mod : ℝ) ≤ x ^ 2 := by
    have h8N2 : 8 * N ^ 2 ≤ Q := by linarith only [h16N2, sq_nonneg N]
    calc
      (R_mod : ℝ) ≤ 8 * N ^ 2 * Q := hR_le_8N2Q
      _ ≤ Q * Q := mul_le_mul_of_nonneg_right h8N2 hQ_pos.le
      _ ≤ x * x := mul_le_mul hQx hQx hQ_pos.le hx_pos.le
      _ = x ^ 2 := by ring
  have hsqrtR_le : Real.sqrt (R_mod : ℝ) ≤ 4 * N * Real.sqrt Q := by
    have h1 : Real.sqrt (R_mod : ℝ) ≤ Real.sqrt (16 * N ^ 2 * Q) :=
      Real.sqrt_le_sqrt (by linarith only [hR_le_8N2Q, show 0 ≤ 8 * N ^ 2 * Q by positivity])
    have h2 : Real.sqrt (16 * N ^ 2 * Q) = 4 * N * Real.sqrt Q := by
      have heq : 16 * N ^ 2 * Q = (4 * N) ^ 2 * Q := by ring
      rw [heq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by linarith only [hN_nn])]
    linarith only [h1, h2]
  have htauR_sq : tau R_mod ^ 2 ≤ C_div ^ 2 * x ^ (4 * ε) := by
    have h1 : tau R_mod ≤ C_div * (x ^ 2) ^ ε :=
      (hdiv R_mod hR_pos).trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (Nat.cast_nonneg _) hR_le_x2 hε.le) hC_div.le)
    have h2 : (x ^ 2) ^ ε = x ^ (2 * ε) := by
      rw [← Real.rpow_natCast x 2, ← Real.rpow_mul hx_pos.le]; congr 1
    rw [h2] at h1
    have h3 : tau R_mod ^ 2 ≤ (C_div * x ^ (2 * ε)) ^ 2 :=
      pow_le_pow_left₀ (tau_nonneg R_mod) h1 2
    have h4 : (C_div * x ^ (2 * ε)) ^ 2 = C_div ^ 2 * x ^ (4 * ε) := by
      rw [mul_pow, ← Real.rpow_natCast (x ^ (2 * ε)) 2, ← Real.rpow_mul hx_pos.le]
      congr 2; push_cast; ring
    exact h3.trans (le_of_eq h4)
  have hlogR_le : Real.log (R_mod : ℝ) + 1 ≤ 2 * (1 / ε + 1) * x ^ ε := by
    have h1 : Real.log (R_mod : ℝ) ≤ Real.log (x ^ 2) :=
      Real.log_le_log (by exact_mod_cast hR_pos) hR_le_x2
    rw [Real.log_pow] at h1
    push_cast at h1
    have h2 := log_add_one_le_rpow hx_ge1 hε
    linarith only [h1, h2]
  have hpiV : 1 + 2 * Real.pi * V ≤ 200 * (1 + (H : ℝ) * M / Q ^ 2) := by
    have hpi : Real.pi < 4 := Real.pi_lt_four
    dsimp only [V]
    have hnn : 0 ≤ (H : ℝ) * M / Q ^ 2 := by positivity
    have heq : 2 * Real.pi * (24 * (H : ℝ) * M / Q ^ 2) =
        48 * Real.pi * ((H : ℝ) * M / Q ^ 2) := by ring
    nlinarith only [hpi, hnn, heq]
  have hd1_card : ((Nat.divisors 1).card : ℝ) = 1 := by simp
  rw [hd1_card, one_mul] at hkl
  have hkl2 :
      ‖∑ x ∈ (Finset.Icc ⌊Q⌋₊ ⌊2 * Q⌋₊).filter (fun x : ℕ =>
          (x : ℤ) ≡ (r₁ : ℤ) [ZMOD ((d * d₁ : ℕ) : ℤ)] ∧ Nat.Coprime x R_mod),
        BettinChandee.eC (((combAlpha a d d₁ q₂ p₁ p₂ *
          (BettinChandee.invVal x R_mod : ℤ) : ℤ) : ℝ) / (R_mod : ℝ)) *
        BettinChandee.eC (φ x)‖ ≤
      (200 * (1 + (H : ℝ) * M / Q ^ 2)) *
        (7 * tau R_mod ^ 2 * (Real.log (R_mod : ℝ) + 1) * Real.sqrt (R_mod : ℝ)) := by
    have h1 := hkl.trans (mul_le_mul_of_nonneg_left hcomb_inner (by positivity))
    exact h1.trans (mul_le_mul_of_nonneg_right hpiV (by positivity))
  have hinner_bd :
      7 * tau R_mod ^ 2 * (Real.log (R_mod : ℝ) + 1) * Real.sqrt (R_mod : ℝ) ≤
      56 * C_div ^ 2 * (1 / ε + 1) * x ^ (5 * ε) * N * Real.sqrt Q := by
    have h1 : tau R_mod ^ 2 * (Real.log (R_mod : ℝ) + 1) ≤
        (C_div ^ 2 * x ^ (4 * ε)) * (2 * (1 / ε + 1) * x ^ ε) :=
      mul_le_mul htauR_sq hlogR_le (by positivity) (by positivity)
    have h2 : (tau R_mod ^ 2 * (Real.log (R_mod : ℝ) + 1)) * Real.sqrt (R_mod : ℝ) ≤
        ((C_div ^ 2 * x ^ (4 * ε)) * (2 * (1 / ε + 1) * x ^ ε)) * (4 * N * Real.sqrt Q) :=
      mul_le_mul h1 hsqrtR_le (Real.sqrt_nonneg _) (by positivity)
    have hpow5 : x ^ (4 * ε) * x ^ ε = x ^ (5 * ε) := by
      rw [← Real.rpow_add hx_pos]; congr 1; ring
    calc
      7 * tau R_mod ^ 2 * (Real.log (R_mod : ℝ) + 1) * Real.sqrt (R_mod : ℝ)
        = 7 * ((tau R_mod ^ 2 * (Real.log (R_mod : ℝ) + 1)) * Real.sqrt (R_mod : ℝ)) := by ring
      _ ≤ 7 * (((C_div ^ 2 * x ^ (4 * ε)) * (2 * (1 / ε + 1) * x ^ ε)) * (4 * N * Real.sqrt Q)) :=
          mul_le_mul_of_nonneg_left h2 (by norm_num)
      _ = 56 * C_div ^ 2 * (1 / ε + 1) * (x ^ (4 * ε) * x ^ ε) * N * Real.sqrt Q := by ring
      _ = 56 * C_div ^ 2 * (1 / ε + 1) * x ^ (5 * ε) * N * Real.sqrt Q := by rw [hpow5]
  have hfin := hkl2.trans (mul_le_mul_of_nonneg_left hinner_bd (by positivity))
  exact hfin.trans (le_of_eq (by ring))

private lemma inner_q1_cauchy_schwarz_bound
    {k : ℕ} {M N x Q D C_div ε : ℝ} {H d d₁ r₁ r₃ q₂ : ℕ}
    {a : ℤ} {t : ℝ} {c β : ℕ → ℂ}
    (hN : 2 ≤ N) (hNM : N ≤ M) (hx_hi : x ≤ 4 * M * N)
    (hQx : Q ≤ x) (hDN : D < N)
    (hH : 1 ≤ H) (hHQ : 16 * (H : ℝ) * (2 * N) ^ 3 < Q)
    (ha_hi : (a.natAbs : ℝ) ≤ x / 12) (ht_lo : 1 / 2 ≤ t) (ht_hi : t ≤ 5 / 2)
    (hc : ∀ p : ℕ, ‖c p‖ ≤ 1)
    (hβ : ∀ n ∈ Finset.Ioc ⌊N⌋₊ ⌊2 * N⌋₊, ‖β n‖ ≤ ((n.divisors.card : ℝ) ^ k))
    (hd : 1 ≤ d) (hdD : d ≤ ⌊D⌋₊) (hd₁ : 1 ≤ d₁) (hsm : IsSmoothOver d d₁)
    (hq₂ : q₂ ∈ primeSet Q a)
    (hC_div : 0 < C_div) (hε : 0 < ε)
    (hdiv : ∀ n : ℕ, 1 ≤ n → tau n ≤ C_div * (n : ℝ) ^ ε) :
    ‖∑ q₁ ∈ (primeSet Q a).filter (fun q₁ => q₁ ≠ q₂ ∧ q₁ % (d * d₁) = r₁),
        (c q₁ / (q₁ : ℂ)) * innerSum M a t β N H d d₁ r₁ r₃ q₂ q₁‖ ≤
      2400 * C_div ^ (2 * k + 1) * Real.sqrt (1 / ε + 1) *
        x ^ (((4 * (k : ℝ) + 5) * ε) / 2) *
        (1 + (H : ℝ) * M / Q ^ 2) ^ ((1 : ℝ) / 2) *
        (N * Real.sqrt (H : ℝ) + (H : ℝ) * N ^ ((5 : ℝ) / 2) / Q ^ ((1 : ℝ) / 4)) := by
  obtain ⟨h1024, h2N2, h16N2, hHQ_lt⟩ := regime_Q_bounds hN hH hHQ
  have hN_nn : 0 ≤ N := by linarith only [hN]
  have hM_nn : 0 ≤ M := by linarith only [hN, hNM]
  have hQ_pos : 0 < Q := by linarith only [h1024]
  have hx_ge1 : 1 ≤ x := by linarith only [h1024, hQx]
  have hx_pos : 0 < x := by linarith only [hx_ge1]
  have hq2_p := (Finset.mem_filter.mp hq₂).2.1
  set P_q1 := (primeSet Q a).filter (fun q₁ => q₁ ≠ q₂ ∧ q₁ % (d * d₁) = r₁)
  have hP_sub : P_q1 ⊆ q1Block Q d d₁ r₁ q₂ := by
    intro q₁ hq₁
    obtain ⟨hq1_ps, hne, hmod⟩ := Finset.mem_filter.mp hq₁
    obtain ⟨hq1_I, hq1_p, _⟩ := Finset.mem_filter.mp hq1_ps
    have hmod_nat : q₁ ≡ r₁ [MOD d * d₁] := by
      rw [← hmod]; exact (Nat.mod_modEq q₁ (d * d₁)).symm
    exact Finset.mem_filter.mpr ⟨hq1_I, Int.natCast_modEq_iff.mpr hmod_nat,
      (Nat.coprime_primes hq1_p hq2_p).mpr hne⟩
  have hcs_main :
      ‖∑ q₁ ∈ P_q1, (c q₁ / (q₁ : ℂ)) * innerSum M a t β N H d d₁ r₁ r₃ q₂ q₁‖ ≤
      Real.sqrt (8 / Q) *
        Real.sqrt (∑ q₁ ∈ q1Block Q d d₁ r₁ q₂, ‖innerSum M a t β N H d d₁ r₁ r₃ q₂ q₁‖ ^ 2) := by
    have htri :
        ‖∑ q₁ ∈ P_q1, (c q₁ / (q₁ : ℂ)) * innerSum M a t β N H d d₁ r₁ r₃ q₂ q₁‖ ≤
        ∑ q₁ ∈ P_q1, ‖c q₁ / (q₁ : ℂ)‖ * ‖innerSum M a t β N H d d₁ r₁ r₃ q₂ q₁‖ :=
      (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ => le_of_eq (norm_mul _ _))
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq P_q1
      (fun q₁ => ‖c q₁ / (q₁ : ℂ)‖) (fun q₁ => ‖innerSum M a t β N H d d₁ r₁ r₃ q₂ q₁‖)
    have hwt_sum : ∑ q₁ ∈ P_q1, ‖c q₁ / (q₁ : ℂ)‖ ^ 2 ≤ 8 / Q := by
      have hterm : ∀ q₁ ∈ P_q1, ‖c q₁ / (q₁ : ℂ)‖ ^ 2 ≤ 4 / Q ^ 2 := by
        intro q₁ hq₁
        have hq1_lo := (primeSet_bounds (by linarith only [h1024]) (Finset.mem_filter.mp hq₁).1).1
        rw [norm_div, Complex.norm_natCast]
        have hdiv_le : ‖c q₁‖ / (q₁ : ℝ) ≤ 2 / Q := by
          calc
            ‖c q₁‖ / (q₁ : ℝ) ≤ 1 / (Q / 2) :=
              div_le_div₀ (by norm_num) (hc q₁) (by positivity) hq1_lo.le
            _ = 2 / Q := by field_simp [hQ_pos.ne']
        have hsq := pow_le_pow_left₀ (by positivity) hdiv_le 2
        linarith only [hsq, show (2 / Q) ^ 2 = 4 / Q ^ 2 by ring]
      have hcard_P : (P_q1.card : ℝ) ≤ 2 * Q := by
        have h1 : P_q1.card ≤ (Finset.Icc ⌊Q⌋₊ ⌊2 * Q⌋₊).card :=
          Finset.card_le_card (fun q₁ hq₁ => (Finset.mem_filter.mp (Finset.mem_filter.mp hq₁).1).1)
        exact (by exact_mod_cast h1 : (P_q1.card : ℝ) ≤ _).trans
          (card_Icc_Q_le (by linarith only [h1024]))
      calc
        ∑ q₁ ∈ P_q1, ‖c q₁ / (q₁ : ℂ)‖ ^ 2 ≤ ∑ _q₁ ∈ P_q1, (4 / Q ^ 2) :=
          Finset.sum_le_sum hterm
        _ = (P_q1.card : ℝ) * (4 / Q ^ 2) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (2 * Q) * (4 / Q ^ 2) := mul_le_mul_of_nonneg_right hcard_P (by positivity)
        _ = 8 / Q := by field_simp [hQ_pos.ne']; ring
    have hS_mono : ∑ q₁ ∈ P_q1, ‖innerSum M a t β N H d d₁ r₁ r₃ q₂ q₁‖ ^ 2 ≤
        ∑ q₁ ∈ q1Block Q d d₁ r₁ q₂, ‖innerSum M a t β N H d d₁ r₁ r₃ q₂ q₁‖ ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg hP_sub fun _ _ _ => sq_nonneg _
    have hprod_le :
        (∑ q₁ ∈ P_q1, ‖c q₁ / (q₁ : ℂ)‖ * ‖innerSum M a t β N H d d₁ r₁ r₃ q₂ q₁‖) ^ 2 ≤
        (8 / Q) * ∑ q₁ ∈ q1Block Q d d₁ r₁ q₂, ‖innerSum M a t β N H d d₁ r₁ r₃ q₂ q₁‖ ^ 2 :=
      hcs.trans (mul_le_mul hwt_sum hS_mono (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity))
    have hnn1 : 0 ≤ ∑ q₁ ∈ P_q1, ‖c q₁ / (q₁ : ℂ)‖ * ‖innerSum M a t β N H d d₁ r₁ r₃ q₂ q₁‖ :=
      Finset.sum_nonneg fun _ _ => by positivity
    have hnn2 : 0 ≤ Real.sqrt (8 / Q) *
        Real.sqrt (∑ q₁ ∈ q1Block Q d d₁ r₁ q₂, ‖innerSum M a t β N H d d₁ r₁ r₃ q₂ q₁‖ ^ 2) :=
      by positivity
    have hsq_rhs :
        (Real.sqrt (8 / Q) *
          Real.sqrt (∑ q₁ ∈ q1Block Q d d₁ r₁ q₂, ‖innerSum M a t β N H d d₁ r₁ r₃ q₂ q₁‖ ^ 2)) ^ 2 =
        (8 / Q) * ∑ q₁ ∈ q1Block Q d d₁ r₁ q₂, ‖innerSum M a t β N H d d₁ r₁ r₃ q₂ q₁‖ ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity),
        Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
    have hsq_step :
        ∑ q₁ ∈ P_q1, ‖c q₁ / (q₁ : ℂ)‖ * ‖innerSum M a t β N H d d₁ r₁ r₃ q₂ q₁‖ ≤
        Real.sqrt (8 / Q) *
          Real.sqrt (∑ q₁ ∈ q1Block Q d d₁ r₁ q₂, ‖innerSum M a t β N H d d₁ r₁ r₃ q₂ q₁‖ ^ 2) := by
      nlinarith only [hprod_le, hsq_rhs, hnn1, hnn2]
    exact htri.trans hsq_step
  have hwt_bd : ∀ p ∈ validTriples N H d d₁ r₃,
      ‖tripleWeight a β d d₁ r₁ r₃ q₂ p‖ ≤ C_div ^ (2 * k) * x ^ (2 * (k : ℝ) * ε) := by
    intro p hp
    obtain ⟨_, _, _, _, _, hn1, hn2, _, _, _⟩ := validTriples_mem_props hp
    have hn1_pos : 1 ≤ d * d₁ * p.2.1 := dyadic2_pos (by linarith only [hN]) hn1
    have hn2_pos : 1 ≤ d * p.2.2 := dyadic2_pos (by linarith only [hN]) hn2
    have h2N_le_x : 2 * N ≤ x := by linarith only [h2N2, hQx]
    have hn1_le : ((d * d₁ * p.2.1 : ℕ) : ℝ) ≤ x :=
      (dyadic2_le hN_nn hn1).trans h2N_le_x
    have hn2_le : ((d * p.2.2 : ℕ) : ℝ) ≤ x :=
      (dyadic2_le hN_nn hn2).trans h2N_le_x
    have htau1 : tau (d * d₁ * p.2.1) ≤ C_div * x ^ ε :=
      (hdiv _ hn1_pos).trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (Nat.cast_nonneg _) hn1_le hε.le) hC_div.le)
    have htau2 : tau (d * p.2.2) ≤ C_div * x ^ ε :=
      (hdiv _ hn2_pos).trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (Nat.cast_nonneg _) hn2_le hε.le) hC_div.le)
    have hb1 : ‖β (d * d₁ * p.2.1)‖ ≤ (C_div * x ^ ε) ^ k :=
      (hβ _ hn1).trans (pow_le_pow_left₀ (tau_nonneg _) htau1 k)
    have hb2 : ‖β (d * p.2.2)‖ ≤ (C_div * x ^ ε) ^ k :=
      (hβ _ hn2).trans (pow_le_pow_left₀ (tau_nonneg _) htau2 k)
    have hpow_eq : (C_div * x ^ ε) ^ k * (C_div * x ^ ε) ^ k =
        C_div ^ (2 * k) * x ^ (2 * (k : ℝ) * ε) := by
      rw [← pow_add, ← two_mul, mul_pow, ← Real.rpow_natCast (x ^ ε) (2 * k),
        ← Real.rpow_mul hx_pos.le]
      congr 2; push_cast; ring
    unfold tripleWeight
    rw [norm_mul, norm_mul, Complex.norm_conj, BettinChandee.norm_eC, mul_one]
    exact (mul_le_mul hb1 hb2 (norm_nonneg _) (by positivity)).trans (le_of_eq hpow_eq)
  have hwt_pair : ∀ pair ∈ validTriples N H d d₁ r₃ ×ˢ validTriples N H d d₁ r₃,
      ‖tripleWeight a β d d₁ r₁ r₃ q₂ pair.1 *
        starRingEnd ℂ (tripleWeight a β d d₁ r₁ r₃ q₂ pair.2)‖ ≤
      C_div ^ (4 * k) * x ^ (4 * (k : ℝ) * ε) := by
    intro pair hpair
    obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hpair
    rw [norm_mul, Complex.norm_conj]
    have h1 := mul_le_mul (hwt_bd pair.1 hp1) (hwt_bd pair.2 hp2) (norm_nonneg _) (by positivity)
    have h2 : (C_div ^ (2 * k) * x ^ (2 * (k : ℝ) * ε)) *
        (C_div ^ (2 * k) * x ^ (2 * (k : ℝ) * ε)) = C_div ^ (4 * k) * x ^ (4 * (k : ℝ) * ε) := by
      have hCeq : C_div ^ (2 * k) * C_div ^ (2 * k) = C_div ^ (4 * k) := by
        rw [← pow_add]; congr 1; omega
      have hxeq : x ^ (2 * (k : ℝ) * ε) * x ^ (2 * (k : ℝ) * ε) = x ^ (4 * (k : ℝ) * ε) := by
        rw [← Real.rpow_add hx_pos]; congr 1; ring
      calc
        _ = (C_div ^ (2 * k) * C_div ^ (2 * k)) *
              (x ^ (2 * (k : ℝ) * ε) * x ^ (2 * (k : ℝ) * ε)) := by ring
        _ = C_div ^ (4 * k) * x ^ (4 * (k : ℝ) * ε) := by rw [hCeq, hxeq]
    exact h1.trans (le_of_eq h2)
  set T2 := validTriples N H d d₁ r₃ ×ˢ validTriples N H d d₁ r₃
  set T2_diag := T2.filter (fun pair => (q₂ : ℤ) ∣ combAlpha a d d₁ q₂ pair.1 pair.2)
  set T2_off := T2.filter (fun pair => ¬ (q₂ : ℤ) ∣ combAlpha a d d₁ q₂ pair.1 pair.2)
  have hsplit :
      ∑ q₁ ∈ q1Block Q d d₁ r₁ q₂, ‖innerSum M a t β N H d d₁ r₁ r₃ q₂ q₁‖ ^ 2 ≤
      (∑ pair ∈ T2_diag, ‖tripleWeight a β d d₁ r₁ r₃ q₂ pair.1 *
        starRingEnd ℂ (tripleWeight a β d d₁ r₁ r₃ q₂ pair.2)‖ *
        ‖kernelSum M Q a t d d₁ r₁ q₂ pair.1 pair.2‖) +
      (∑ pair ∈ T2_off, ‖tripleWeight a β d d₁ r₁ r₃ q₂ pair.1 *
        starRingEnd ℂ (tripleWeight a β d d₁ r₁ r₃ q₂ pair.2)‖ *
        ‖kernelSum M Q a t d d₁ r₁ q₂ pair.1 pair.2‖) := by
    rw [sum_norm_sq_innerSum_eq M N Q a t β H d d₁ r₁ r₃ q₂ hq2_p.one_le]
    calc
      ‖∑ pair ∈ T2, tripleWeight a β d d₁ r₁ r₃ q₂ pair.1 *
          starRingEnd ℂ (tripleWeight a β d d₁ r₁ r₃ q₂ pair.2) *
          kernelSum M Q a t d d₁ r₁ q₂ pair.1 pair.2‖
        ≤ ∑ pair ∈ T2, ‖tripleWeight a β d d₁ r₁ r₃ q₂ pair.1 *
            starRingEnd ℂ (tripleWeight a β d d₁ r₁ r₃ q₂ pair.2)‖ *
            ‖kernelSum M Q a t d d₁ r₁ q₂ pair.1 pair.2‖ :=
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ => le_of_eq (norm_mul _ _))
      _ = _ := (Finset.sum_filter_add_sum_filter_not T2 _ _).symm
  have hdiag_bd :
      ∑ pair ∈ T2_diag, ‖tripleWeight a β d d₁ r₁ r₃ q₂ pair.1 *
        starRingEnd ℂ (tripleWeight a β d d₁ r₁ r₃ q₂ pair.2)‖ *
        ‖kernelSum M Q a t d d₁ r₁ q₂ pair.1 pair.2‖ ≤
      64 * C_div ^ (4 * k + 2) * (1 / ε + 1) * x ^ ((4 * (k : ℝ) + 5) * ε) *
        Q * (H : ℝ) * N ^ 2 := by
    have hsub_eq : T2_diag ⊆ T2.filter (fun pair =>
        pair.1.1 * (((d₁ * pair.1.2.1 : ℕ) : ℤ) - (pair.1.2.2 : ℤ)) *
          (pair.2.2.1 : ℤ) * (pair.2.2.2 : ℤ) =
        pair.2.1 * (((d₁ * pair.2.2.1 : ℕ) : ℤ) - (pair.2.2.2 : ℤ)) *
          (pair.1.2.1 : ℤ) * (pair.1.2.2 : ℤ)) := by
      intro pair hpair
      obtain ⟨hmem, hdvd⟩ := Finset.mem_filter.mp hpair
      obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hmem
      exact Finset.mem_filter.mpr ⟨hmem,
        diag_eq_of_dvd_combAlpha hN hH hHQ hd hd₁ hq₂ hp1 hp2 hdvd⟩
    have hcard_d : (T2_diag.card : ℝ) ≤
        32 * C_div ^ 2 * x ^ (2 * ε) * (H : ℝ) * N ^ 2 * (Real.log (H : ℝ) + 1) :=
      (by exact_mod_cast Finset.card_le_card hsub_eq : (T2_diag.card : ℝ) ≤ _).trans
        (diag_card_bound hN hDN hH (by linarith only [h16N2, hQx]) hd hdD hd₁ hsm hC_div hε hdiv)
    have hlogH : Real.log (H : ℝ) + 1 ≤ (1 / ε + 1) * x ^ ε := by
      have h1 : Real.log (H : ℝ) ≤ Real.log x :=
        Real.log_le_log (by exact_mod_cast (by omega : 0 < H)) (by linarith only [hHQ_lt, hQx])
      have h2 := log_add_one_le_rpow hx_ge1 hε
      linarith only [h1, h2]
    have hpow_le : x ^ (4 * (k : ℝ) * ε) * (x ^ (2 * ε) * x ^ ε) ≤ x ^ ((4 * (k : ℝ) + 5) * ε) := by
      rw [← Real.rpow_add hx_pos, ← Real.rpow_add hx_pos]
      exact Real.rpow_le_rpow_of_exponent_le hx_ge1 (by linarith only [hε])
    have hC_pow : C_div ^ (4 * k) * C_div ^ 2 = C_div ^ (4 * k + 2) := (pow_add _ _ _).symm
    calc
      ∑ pair ∈ T2_diag, ‖tripleWeight a β d d₁ r₁ r₃ q₂ pair.1 *
          starRingEnd ℂ (tripleWeight a β d d₁ r₁ r₃ q₂ pair.2)‖ *
          ‖kernelSum M Q a t d d₁ r₁ q₂ pair.1 pair.2‖
        ≤ ∑ _pair ∈ T2_diag, (C_div ^ (4 * k) * x ^ (4 * (k : ℝ) * ε)) * (2 * Q) := by
            refine Finset.sum_le_sum fun pair hpair => mul_le_mul
              (hwt_pair pair (Finset.mem_filter.mp hpair).1)
              (kernelSum_trivial_bound (by linarith only [h1024]) a t d d₁ r₁ q₂ pair.1 pair.2)
              (norm_nonneg _) (by positivity)
      _ = (T2_diag.card : ℝ) * ((C_div ^ (4 * k) * x ^ (4 * (k : ℝ) * ε)) * (2 * Q)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (32 * C_div ^ 2 * x ^ (2 * ε) * (H : ℝ) * N ^ 2 * ((1 / ε + 1) * x ^ ε)) *
            ((C_div ^ (4 * k) * x ^ (4 * (k : ℝ) * ε)) * (2 * Q)) := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            exact hcard_d.trans (mul_le_mul_of_nonneg_left hlogH (by positivity))
      _ = 64 * (C_div ^ (4 * k) * C_div ^ 2) * (1 / ε + 1) *
            (x ^ (4 * (k : ℝ) * ε) * (x ^ (2 * ε) * x ^ ε)) * Q * (H : ℝ) * N ^ 2 := by ring
      _ ≤ 64 * C_div ^ (4 * k + 2) * (1 / ε + 1) * x ^ ((4 * (k : ℝ) + 5) * ε) *
            Q * (H : ℝ) * N ^ 2 := by
            rw [hC_pow]
            gcongr
  have hoff_bd :
      ∑ pair ∈ T2_off, ‖tripleWeight a β d d₁ r₁ r₃ q₂ pair.1 *
        starRingEnd ℂ (tripleWeight a β d d₁ r₁ r₃ q₂ pair.2)‖ *
        ‖kernelSum M Q a t d d₁ r₁ q₂ pair.1 pair.2‖ ≤
      716800 * C_div ^ (4 * k + 2) * (1 / ε + 1) * (1 + (H : ℝ) * M / Q ^ 2) *
        x ^ ((4 * (k : ℝ) + 5) * ε) * (H : ℝ) ^ 2 * N ^ 5 * Real.sqrt Q := by
    have hcard_off : (T2_off.card : ℝ) ≤ 64 * (H : ℝ) ^ 2 * N ^ 4 := by
      have h1 : T2_off.card ≤ T2.card := Finset.card_filter_le _ _
      have h2 : (T2.card : ℝ) = ((validTriples N H d d₁ r₃).card : ℝ) ^ 2 := by
        dsimp only [T2]; rw [Finset.card_product, sq]; push_cast; ring
      have h3 := pow_le_pow_left₀ (Nat.cast_nonneg _) (validTriples_card_le hN_nn H d d₁ r₃) 2
      have h1R : (T2_off.card : ℝ) ≤ (T2.card : ℝ) := by exact_mod_cast h1
      linarith only [h1R, h2, h3, show (8 * (H : ℝ) * N ^ 2) ^ 2 = 64 * (H : ℝ) ^ 2 * N ^ 4 by ring]
    have hpow_eq : x ^ (4 * (k : ℝ) * ε) * x ^ (5 * ε) = x ^ ((4 * (k : ℝ) + 5) * ε) := by
      rw [← Real.rpow_add hx_pos]; congr 1; ring
    have hC_pow : C_div ^ (4 * k) * C_div ^ 2 = C_div ^ (4 * k + 2) := (pow_add _ _ _).symm
    calc
      ∑ pair ∈ T2_off, ‖tripleWeight a β d d₁ r₁ r₃ q₂ pair.1 *
          starRingEnd ℂ (tripleWeight a β d d₁ r₁ r₃ q₂ pair.2)‖ *
          ‖kernelSum M Q a t d d₁ r₁ q₂ pair.1 pair.2‖
        ≤ ∑ _pair ∈ T2_off, (C_div ^ (4 * k) * x ^ (4 * (k : ℝ) * ε)) *
            (11200 * C_div ^ 2 * (1 / ε + 1) * (1 + (H : ℝ) * M / Q ^ 2) *
              x ^ (5 * ε) * N * Real.sqrt Q) := by
            refine Finset.sum_le_sum fun pair hpair => ?_
            obtain ⟨hmem, hndvd⟩ := Finset.mem_filter.mp hpair
            obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hmem
            exact mul_le_mul (hwt_pair pair hmem)
              (kernelSum_offdiag_bound hN hNM hx_hi hQx hH hHQ ha_hi ht_lo ht_hi
                hd hd₁ hq₂ hp1 hp2 hndvd hC_div hε hdiv)
              (norm_nonneg _) (by positivity)
      _ = (T2_off.card : ℝ) * ((C_div ^ (4 * k) * x ^ (4 * (k : ℝ) * ε)) *
            (11200 * C_div ^ 2 * (1 / ε + 1) * (1 + (H : ℝ) * M / Q ^ 2) *
              x ^ (5 * ε) * N * Real.sqrt Q)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (64 * (H : ℝ) ^ 2 * N ^ 4) * ((C_div ^ (4 * k) * x ^ (4 * (k : ℝ) * ε)) *
            (11200 * C_div ^ 2 * (1 / ε + 1) * (1 + (H : ℝ) * M / Q ^ 2) *
              x ^ (5 * ε) * N * Real.sqrt Q)) :=
            mul_le_mul_of_nonneg_right hcard_off (by positivity)
      _ = 716800 * (C_div ^ (4 * k) * C_div ^ 2) * (1 / ε + 1) * (1 + (H : ℝ) * M / Q ^ 2) *
            (x ^ (4 * (k : ℝ) * ε) * x ^ (5 * ε)) * (H : ℝ) ^ 2 * N ^ 5 * Real.sqrt Q := by ring
      _ = 716800 * C_div ^ (4 * k + 2) * (1 / ε + 1) * (1 + (H : ℝ) * M / Q ^ 2) *
            x ^ ((4 * (k : ℝ) + 5) * ε) * (H : ℝ) ^ 2 * N ^ 5 * Real.sqrt Q := by
            rw [hC_pow, hpow_eq]
  have h1_le_fac : (1 : ℝ) ≤ 1 + (H : ℝ) * M / Q ^ 2 := by
    have : 0 ≤ (H : ℝ) * M / Q ^ 2 := by positivity
    linarith only [this]
  have hcomb :
      (8 / Q) * ∑ q₁ ∈ q1Block Q d d₁ r₁ q₂, ‖innerSum M a t β N H d d₁ r₁ r₃ q₂ q₁‖ ^ 2 ≤
      5760000 * C_div ^ (4 * k + 2) * (1 / ε + 1) * x ^ ((4 * (k : ℝ) + 5) * ε) *
        (1 + (H : ℝ) * M / Q ^ 2) *
        (N ^ 2 * (H : ℝ) + (H : ℝ) ^ 2 * N ^ 5 / Real.sqrt Q) := by
    have hdiag_8 :
        (8 / Q) * (64 * C_div ^ (4 * k + 2) * (1 / ε + 1) * x ^ ((4 * (k : ℝ) + 5) * ε) *
          Q * (H : ℝ) * N ^ 2) ≤
        5760000 * C_div ^ (4 * k + 2) * (1 / ε + 1) * x ^ ((4 * (k : ℝ) + 5) * ε) *
          (1 + (H : ℝ) * M / Q ^ 2) * (N ^ 2 * (H : ℝ)) := by
      have heq : (8 / Q) * (64 * C_div ^ (4 * k + 2) * (1 / ε + 1) * x ^ ((4 * (k : ℝ) + 5) * ε) *
          Q * (H : ℝ) * N ^ 2) =
          512 * (C_div ^ (4 * k + 2) * (1 / ε + 1) * x ^ ((4 * (k : ℝ) + 5) * ε) *
            (N ^ 2 * (H : ℝ))) := by field_simp [hQ_pos.ne']; ring
      rw [heq]
      have hbase_nn : 0 ≤ C_div ^ (4 * k + 2) * (1 / ε + 1) * x ^ ((4 * (k : ℝ) + 5) * ε) *
          (N ^ 2 * (H : ℝ)) := by positivity
      have h512 : 512 ≤ 5760000 * (1 + (H : ℝ) * M / Q ^ 2) := by linarith only [h1_le_fac]
      have hm := mul_le_mul_of_nonneg_right h512 hbase_nn
      exact hm.trans (le_of_eq (by ring))
    have hoff_8 :
        (8 / Q) * (716800 * C_div ^ (4 * k + 2) * (1 / ε + 1) * (1 + (H : ℝ) * M / Q ^ 2) *
          x ^ ((4 * (k : ℝ) + 5) * ε) * (H : ℝ) ^ 2 * N ^ 5 * Real.sqrt Q) ≤
        5760000 * C_div ^ (4 * k + 2) * (1 / ε + 1) * x ^ ((4 * (k : ℝ) + 5) * ε) *
          (1 + (H : ℝ) * M / Q ^ 2) * ((H : ℝ) ^ 2 * N ^ 5 / Real.sqrt Q) := by
      have hsqQ : Real.sqrt Q / Q = 1 / Real.sqrt Q := by
        have hsne : Real.sqrt Q ≠ 0 := (Real.sqrt_pos.mpr hQ_pos).ne'
        rw [div_eq_div_iff hQ_pos.ne' hsne, Real.mul_self_sqrt hQ_pos.le, one_mul]
      have heq :
          (8 / Q) * (716800 * C_div ^ (4 * k + 2) * (1 / ε + 1) * (1 + (H : ℝ) * M / Q ^ 2) *
            x ^ ((4 * (k : ℝ) + 5) * ε) * (H : ℝ) ^ 2 * N ^ 5 * Real.sqrt Q) =
          5734400 * (C_div ^ (4 * k + 2) * (1 / ε + 1) * x ^ ((4 * (k : ℝ) + 5) * ε) *
            (1 + (H : ℝ) * M / Q ^ 2) * ((H : ℝ) ^ 2 * N ^ 5 / Real.sqrt Q)) := by
        calc
          (8 / Q) * (716800 * C_div ^ (4 * k + 2) * (1 / ε + 1) * (1 + (H : ℝ) * M / Q ^ 2) *
              x ^ ((4 * (k : ℝ) + 5) * ε) * (H : ℝ) ^ 2 * N ^ 5 * Real.sqrt Q)
            = 5734400 * (C_div ^ (4 * k + 2) * (1 / ε + 1) * x ^ ((4 * (k : ℝ) + 5) * ε) *
                (1 + (H : ℝ) * M / Q ^ 2) * ((H : ℝ) ^ 2 * N ^ 5 * (Real.sqrt Q / Q))) := by ring
          _ = 5734400 * (C_div ^ (4 * k + 2) * (1 / ε + 1) * x ^ ((4 * (k : ℝ) + 5) * ε) *
                (1 + (H : ℝ) * M / Q ^ 2) * ((H : ℝ) ^ 2 * N ^ 5 / Real.sqrt Q)) := by
              rw [hsqQ]; ring
      rw [heq]
      have hbase_nn : 0 ≤ C_div ^ (4 * k + 2) * (1 / ε + 1) * x ^ ((4 * (k : ℝ) + 5) * ε) *
          (1 + (H : ℝ) * M / Q ^ 2) * ((H : ℝ) ^ 2 * N ^ 5 / Real.sqrt Q) := by positivity
      linarith only [hbase_nn]
    have hsum_le :
        (8 / Q) * ∑ q₁ ∈ q1Block Q d d₁ r₁ q₂, ‖innerSum M a t β N H d d₁ r₁ r₃ q₂ q₁‖ ^ 2 ≤
        (8 / Q) * (64 * C_div ^ (4 * k + 2) * (1 / ε + 1) * x ^ ((4 * (k : ℝ) + 5) * ε) *
          Q * (H : ℝ) * N ^ 2) +
        (8 / Q) * (716800 * C_div ^ (4 * k + 2) * (1 / ε + 1) * (1 + (H : ℝ) * M / Q ^ 2) *
          x ^ ((4 * (k : ℝ) + 5) * ε) * (H : ℝ) ^ 2 * N ^ 5 * Real.sqrt Q) := by
      have hmul := mul_le_mul_of_nonneg_left (a := 8 / Q)
        (hsplit.trans (add_le_add hdiag_bd hoff_bd)) (by positivity)
      exact hmul.trans (le_of_eq (mul_add (8 / Q) _ _))
    exact hsum_le.trans ((add_le_add hdiag_8 hoff_8).trans (le_of_eq (mul_add _ _ _).symm))
  have hsqrt_comb :
      Real.sqrt (8 / Q) *
        Real.sqrt (∑ q₁ ∈ q1Block Q d d₁ r₁ q₂, ‖innerSum M a t β N H d d₁ r₁ r₃ q₂ q₁‖ ^ 2) ≤
      2400 * C_div ^ (2 * k + 1) * Real.sqrt (1 / ε + 1) *
        x ^ (((4 * (k : ℝ) + 5) * ε) / 2) *
        (1 + (H : ℝ) * M / Q ^ 2) ^ ((1 : ℝ) / 2) *
        (N * Real.sqrt (H : ℝ) + (H : ℝ) * N ^ ((5 : ℝ) / 2) / Q ^ ((1 : ℝ) / 4)) := by
    rw [← Real.sqrt_mul (by positivity)]
    refine (Real.sqrt_le_sqrt hcomb).trans ?_
    rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
      Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
      Real.sqrt_mul (by positivity)]
    have h2400 : Real.sqrt 5760000 = 2400 := by
      rw [show (5760000 : ℝ) = 2400 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have hCsqrt : Real.sqrt (C_div ^ (4 * k + 2)) = C_div ^ (2 * k + 1) := by
      rw [show 4 * k + 2 = (2 * k + 1) * 2 by omega, pow_mul, Real.sqrt_sq (by positivity)]
    have hxsqrt : Real.sqrt (x ^ ((4 * (k : ℝ) + 5) * ε)) = x ^ (((4 * (k : ℝ) + 5) * ε) / 2) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hx_pos.le]; congr 1; ring
    have hfacsqrt : Real.sqrt (1 + (H : ℝ) * M / Q ^ 2) =
        (1 + (H : ℝ) * M / Q ^ 2) ^ ((1 : ℝ) / 2) := Real.sqrt_eq_rpow _
    have hsum_sqrt :
        Real.sqrt (N ^ 2 * (H : ℝ) + (H : ℝ) ^ 2 * N ^ 5 / Real.sqrt Q) ≤
        N * Real.sqrt (H : ℝ) + (H : ℝ) * N ^ ((5 : ℝ) / 2) / Q ^ ((1 : ℝ) / 4) := by
      refine (sqrt_add_le_sqrt_add_sqrt (by positivity) (by positivity)).trans (le_of_eq ?_)
      have h1 : Real.sqrt (N ^ 2 * (H : ℝ)) = N * Real.sqrt (H : ℝ) := by
        rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hN_nn]
      have h2 : Real.sqrt ((H : ℝ) ^ 2 * N ^ 5 / Real.sqrt Q) =
          (H : ℝ) * N ^ ((5 : ℝ) / 2) / Q ^ ((1 : ℝ) / 4) := by
        rw [Real.sqrt_div (by positivity), Real.sqrt_mul (sq_nonneg _),
          Real.sqrt_sq (Nat.cast_nonneg H)]
        have hN5 : Real.sqrt (N ^ 5) = N ^ ((5 : ℝ) / 2) := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast N 5, ← Real.rpow_mul hN_nn]
          congr 1; norm_num
        have hQ4 : Real.sqrt (Real.sqrt Q) = Q ^ ((1 : ℝ) / 4) := by
          rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hQ_pos.le]
          congr 1; norm_num
        rw [hN5, hQ4]
      rw [h1, h2]
    rw [h2400, hCsqrt, hxsqrt, hfacsqrt]
    exact mul_le_mul_of_nonneg_left hsum_sqrt (by positivity)
  exact hcs_main.trans hsqrt_comb

end InnerCauchySchwarzAndWeil

theorem wErr1Core_weil_bound (k : ℕ) (η : ℝ) (hk : 1 ≤ k) (hη : 0 < η) :
    ∃ (C : ℝ) (E_D : ℕ), 0 < C ∧
    ∀ (M N x Q D : ℝ) (H : ℕ) (a : ℤ) (t : ℝ) (c β : ℕ → ℂ),
      2 ≤ N → N ≤ M → M * N / 2 ≤ x → x ≤ 4 * M * N →
      2 * N < Q → Q ≤ x →
      1 ≤ D → D < N →
      1 ≤ H → 16 * (H : ℝ) * (2 * N) ^ 3 < Q →
      1 ≤ a.natAbs → (a.natAbs : ℝ) ≤ x / 12 →
      1 / 2 ≤ t → t ≤ 5 / 2 →
      (∀ p : ℕ, ‖c p‖ ≤ 1) →
      (∀ n ∈ Finset.Ioc ⌊N⌋₊ ⌊2 * N⌋₊, ‖β n‖ ≤ ((n.divisors.card : ℝ) ^ k)) →
      ‖wErr1Core M N Q D H a t c β‖ ≤
        C * (D ^ E_D) * (x ^ η) * (1 + (H : ℝ) * M / Q ^ 2) ^ ((1 : ℝ) / 2) *
        (N * Real.sqrt (H : ℝ) + (H : ℝ) * N ^ ((5 : ℝ) / 2) / Q ^ ((1 : ℝ) / 4)) := by
  have _ := hk
  set ε : ℝ := 2 * η / (4 * (k : ℝ) + 5)
  have hε : 0 < ε := by positivity
  obtain ⟨C_div, hC_div, hdiv⟩ := BettinChandee.divisor_bound ε hε
  refine ⟨9600 * C_div ^ (2 * k + 1) * Real.sqrt (1 / ε + 1), 6, by positivity, ?_⟩
  intro M N x Q D H a t c β hN hNM _hx_lo hx_hi _h2NQ hQx hD hDN hH hHQ
    _ha_lo ha_hi ht_lo ht_hi hc hβ
  obtain ⟨h1024, _, _, _⟩ := regime_Q_bounds hN hH hHQ
  have hN_nn : 0 ≤ N := by linarith only [hN]
  have hM_nn : 0 ≤ M := by linarith only [hN, hNM]
  have hQ_pos : 0 < Q := by linarith only [h1024]
  have hx_nn : 0 ≤ x := by linarith only [hQ_pos, hQx]
  have hexp_eq : ((4 * (k : ℝ) + 5) * ε) / 2 = η := by
    dsimp only [ε]
    have hne : (4 * (k : ℝ) + 5) ≠ 0 := by positivity
    field_simp [hne]
  set B_in : ℝ :=
    2400 * C_div ^ (2 * k + 1) * Real.sqrt (1 / ε + 1) *
      x ^ η * (1 + (H : ℝ) * M / Q ^ 2) ^ ((1 : ℝ) / 2) *
      (N * Real.sqrt (H : ℝ) + (H : ℝ) * N ^ ((5 : ℝ) / 2) / Q ^ ((1 : ℝ) / 4))
  have hB_nn : 0 ≤ B_in := by positivity
  rw [wErr1Core_eq_sum_innerSum hN hD hH hHQ]
  have hq2_term : ∀ q₂ ∈ primeSet Q a,
      ‖(starRingEnd ℂ (c q₂) / (q₂ : ℂ)) *
        ∑ d ∈ Finset.Icc 1 ⌊D⌋₊,
          ∑ d₁ ∈ (Finset.Icc 1 ⌊D⌋₊).filter (fun d₁ => IsSmoothOver d d₁),
            ∑ r₃ ∈ Finset.range (d * d₁),
              ∑ r₁ ∈ Finset.range (d * d₁),
                ∑ q₁ ∈ (primeSet Q a).filter (fun q₁ => q₁ ≠ q₂ ∧ q₁ % (d * d₁) = r₁),
                  (c q₁ / (q₁ : ℂ)) * innerSum M a t β N H d d₁ r₁ r₃ q₂ q₁‖ ≤
      (2 / Q) * (D ^ 6 * B_in) := by
    intro q₂ hq₂
    have hq2_lo := (primeSet_bounds (by linarith only [h1024]) hq₂).1
    have hcoeff : ‖starRingEnd ℂ (c q₂) / (q₂ : ℂ)‖ ≤ 2 / Q := by
      rw [norm_div, Complex.norm_conj, Complex.norm_natCast]
      calc
        ‖c q₂‖ / (q₂ : ℝ) ≤ 1 / (Q / 2) :=
          div_le_div₀ (by norm_num) (hc q₂) (by positivity) hq2_lo.le
        _ = 2 / Q := by field_simp [hQ_pos.ne']
    have hsum_d :
        ‖∑ d ∈ Finset.Icc 1 ⌊D⌋₊,
          ∑ d₁ ∈ (Finset.Icc 1 ⌊D⌋₊).filter (fun d₁ => IsSmoothOver d d₁),
            ∑ r₃ ∈ Finset.range (d * d₁),
              ∑ r₁ ∈ Finset.range (d * d₁),
                ∑ q₁ ∈ (primeSet Q a).filter (fun q₁ => q₁ ≠ q₂ ∧ q₁ % (d * d₁) = r₁),
                  (c q₁ / (q₁ : ℂ)) * innerSum M a t β N H d d₁ r₁ r₃ q₂ q₁‖ ≤
        D ^ 6 * B_in := by
      have hD_fl : (⌊D⌋₊ : ℝ) ≤ D := Nat.floor_le (by linarith only [hD])
      have hcard_IccD : ((Finset.Icc 1 ⌊D⌋₊).card : ℝ) ≤ D := by
        simp only [Nat.card_Icc, Nat.add_sub_cancel]; exact hD_fl
      have hinner_d : ∀ d ∈ Finset.Icc 1 ⌊D⌋₊,
          ‖∑ d₁ ∈ (Finset.Icc 1 ⌊D⌋₊).filter (fun d₁ => IsSmoothOver d d₁),
            ∑ r₃ ∈ Finset.range (d * d₁),
              ∑ r₁ ∈ Finset.range (d * d₁),
                ∑ q₁ ∈ (primeSet Q a).filter (fun q₁ => q₁ ≠ q₂ ∧ q₁ % (d * d₁) = r₁),
                  (c q₁ / (q₁ : ℂ)) * innerSum M a t β N H d d₁ r₁ r₃ q₂ q₁‖ ≤
          D ^ 5 * B_in := by
        intro d hd
        obtain ⟨hd1, hdD⟩ := Finset.mem_Icc.mp hd
        have hd_leD : (d : ℝ) ≤ D := (Nat.le_floor_iff (by linarith only [hD])).mp hdD
        have hinner_d1 : ∀ d₁ ∈ (Finset.Icc 1 ⌊D⌋₊).filter (fun d₁ => IsSmoothOver d d₁),
            ‖∑ r₃ ∈ Finset.range (d * d₁),
              ∑ r₁ ∈ Finset.range (d * d₁),
                ∑ q₁ ∈ (primeSet Q a).filter (fun q₁ => q₁ ≠ q₂ ∧ q₁ % (d * d₁) = r₁),
                  (c q₁ / (q₁ : ℂ)) * innerSum M a t β N H d d₁ r₁ r₃ q₂ q₁‖ ≤
            D ^ 4 * B_in := by
          intro d₁ hd₁
          obtain ⟨hd1I, hsm⟩ := Finset.mem_filter.mp hd₁
          obtain ⟨hd1_lo, hd1_hi⟩ := Finset.mem_Icc.mp hd1I
          have hd1_leD : (d₁ : ℝ) ≤ D := (Nat.le_floor_iff (by linarith only [hD])).mp hd1_hi
          have hdd1_le : ((d * d₁ : ℕ) : ℝ) ≤ D ^ 2 := by
            push_cast
            calc
              (d : ℝ) * (d₁ : ℝ) ≤ D * D :=
                mul_le_mul hd_leD hd1_leD (Nat.cast_nonneg _) (by linarith only [hD])
              _ = D ^ 2 := by ring
          calc
            _ ≤ ∑ r₃ ∈ Finset.range (d * d₁),
                  ∑ r₁ ∈ Finset.range (d * d₁),
                    ‖∑ q₁ ∈ (primeSet Q a).filter (fun q₁ => q₁ ≠ q₂ ∧ q₁ % (d * d₁) = r₁),
                      (c q₁ / (q₁ : ℂ)) * innerSum M a t β N H d d₁ r₁ r₃ q₂ q₁‖ :=
                (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ => norm_sum_le _ _)
            _ ≤ ∑ _r₃ ∈ Finset.range (d * d₁), ∑ _r₁ ∈ Finset.range (d * d₁), B_in := by
                refine Finset.sum_le_sum fun r₃ _ => Finset.sum_le_sum fun r₁ _ => ?_
                have hbd := inner_q1_cauchy_schwarz_bound hN hNM hx_hi hQx hDN hH hHQ
                  ha_hi ht_lo ht_hi hc hβ hd1 hdD hd1_lo hsm hq₂ hC_div hε hdiv (r₁ := r₁) (r₃ := r₃)
                rwa [hexp_eq] at hbd
            _ = (((d * d₁ : ℕ) : ℝ) ^ 2) * B_in := by
                simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
            _ ≤ (D ^ 2) ^ 2 * B_in :=
                mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hdd1_le 2) hB_nn
            _ = D ^ 4 * B_in := by ring
        have hcard_sm : (((Finset.Icc 1 ⌊D⌋₊).filter (fun d₁ => IsSmoothOver d d₁)).card : ℝ) ≤ D :=
          (by exact_mod_cast Finset.card_filter_le _ _ : _ ≤ ((Finset.Icc 1 ⌊D⌋₊).card : ℝ)).trans
            hcard_IccD
        calc
          _ ≤ ∑ _d₁ ∈ (Finset.Icc 1 ⌊D⌋₊).filter (fun d₁ => IsSmoothOver d d₁), D ^ 4 * B_in :=
              (norm_sum_le _ _).trans (Finset.sum_le_sum hinner_d1)
          _ = (((Finset.Icc 1 ⌊D⌋₊).filter (fun d₁ => IsSmoothOver d d₁)).card : ℝ) *
                (D ^ 4 * B_in) := by rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ D * (D ^ 4 * B_in) := mul_le_mul_of_nonneg_right hcard_sm (by positivity)
          _ = D ^ 5 * B_in := by ring
      calc
        _ ≤ ∑ _d ∈ Finset.Icc 1 ⌊D⌋₊, D ^ 5 * B_in :=
            (norm_sum_le _ _).trans (Finset.sum_le_sum hinner_d)
        _ = ((Finset.Icc 1 ⌊D⌋₊).card : ℝ) * (D ^ 5 * B_in) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ D * (D ^ 5 * B_in) := mul_le_mul_of_nonneg_right hcard_IccD (by positivity)
        _ = D ^ 6 * B_in := by ring
    rw [norm_mul]
    exact mul_le_mul hcoeff hsum_d (norm_nonneg _) (by positivity)
  have hcard_ps : ((primeSet Q a).card : ℝ) ≤ 2 * Q :=
    (by exact_mod_cast Finset.card_filter_le _ _ :
      ((primeSet Q a).card : ℝ) ≤ ((Finset.Icc ⌊Q⌋₊ ⌊2 * Q⌋₊).card : ℝ)).trans
      (card_Icc_Q_le (by linarith only [h1024]))
  calc
    ‖∑ q₂ ∈ primeSet Q a, (starRingEnd ℂ (c q₂) / (q₂ : ℂ)) *
        ∑ d ∈ Finset.Icc 1 ⌊D⌋₊,
          ∑ d₁ ∈ (Finset.Icc 1 ⌊D⌋₊).filter (fun d₁ => IsSmoothOver d d₁),
            ∑ r₃ ∈ Finset.range (d * d₁),
              ∑ r₁ ∈ Finset.range (d * d₁),
                ∑ q₁ ∈ (primeSet Q a).filter (fun q₁ => q₁ ≠ q₂ ∧ q₁ % (d * d₁) = r₁),
                  (c q₁ / (q₁ : ℂ)) * innerSum M a t β N H d d₁ r₁ r₃ q₂ q₁‖
      ≤ ∑ _q₂ ∈ primeSet Q a, (2 / Q) * (D ^ 6 * B_in) :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum hq2_term)
    _ = ((primeSet Q a).card : ℝ) * ((2 / Q) * (D ^ 6 * B_in)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (2 * Q) * ((2 / Q) * (D ^ 6 * B_in)) :=
        mul_le_mul_of_nonneg_right hcard_ps (by positivity)
    _ = 4 * D ^ 6 * B_in := by field_simp [hQ_pos.ne']; ring
    _ = (9600 * C_div ^ (2 * k + 1) * Real.sqrt (1 / ε + 1)) * (D ^ 6) * (x ^ η) *
          (1 + (H : ℝ) * M / Q ^ 2) ^ ((1 : ℝ) / 2) *
          (N * Real.sqrt (H : ℝ) + (H : ℝ) * N ^ ((5 : ℝ) / 2) / Q ^ ((1 : ℝ) / 4)) := by
        dsimp only [B_in]; ring

end FouvryRadziwill
