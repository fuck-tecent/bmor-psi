import Mathlib
import Conjectures.Goldbach.BettinChandee2018TrilinearKloostermanFractions.Common
import Conjectures.Goldbach.BettinChandee2018TrilinearKloostermanFractions.IncompleteKloosterman
import Conjectures.Goldbach.FouvryRadziwill2022PrimeModuliUnbalancedConvolutions.DivisorMoments
import Conjectures.Goldbach.FouvryRadziwill2022PrimeModuliUnbalancedConvolutions.PhaseTransform
import Conjectures.Goldbach.FouvryRadziwill2022PrimeModuliUnbalancedConvolutions.Branch2WeilHelpers
import Conjectures.Goldbach.FouvryRadziwill2022CompositeModuliUnbalancedConvolutions.Defs
import Conjectures.Goldbach.FouvryRadziwill2022CompositeModuliUnbalancedConvolutions.CompPhaseTransform
import Conjectures.Goldbach.FouvryRadziwill2022CompositeModuliUnbalancedConvolutions.CompBranch2WeilHelpers

open Finset BigOperators

namespace FouvryRadziwillComp

section InnerCauchySchwarzAndWeil

private noncomputable def compK1Block (Q : ℝ) (δ δ₁ δ₂ d d₁ r₁ k'₂ : ℕ) : Finset ℕ :=
  (Finset.Icc (⌊Q⌋₊ / (δ * δ₁)) (⌊2 * Q⌋₊ / (δ * δ₁))).filter (fun k'₁ : ℕ =>
    (k'₁ : ℤ) ≡ (r₁ : ℤ) [ZMOD ((δ * δ₁ * δ₂ * d * d₁ : ℕ) : ℤ)] ∧
    Nat.Coprime k'₁ k'₂)

private noncomputable def compKernelSum (M Q : ℝ) (a : ℤ) (t : ℝ)
    (δ δ₁ δ₂ d d₁ r₁ k'₂ : ℕ) (p₁ p₂ : ℤ × ℕ × ℕ) : ℂ :=
  ∑ k'₁ ∈ (Finset.Icc (⌊Q⌋₊ / (δ * δ₁)) (⌊2 * Q⌋₊ / (δ * δ₁))).filter (fun k'₁ : ℕ =>
      (k'₁ : ℤ) ≡ (r₁ : ℤ) [ZMOD ((δ * δ₁ * δ₂ * d * d₁ : ℕ) : ℤ)] ∧
      Nat.Coprime k'₁ (Nat.lcm p₁.2.1 p₂.2.1 * k'₂)),
    BettinChandee.eC (((compCombAlpha a (δ * δ₁ * δ₂) d d₁ k'₂ p₁ p₂ *
      (BettinChandee.invVal k'₁ (Nat.lcm p₁.2.1 p₂.2.1 * k'₂) : ℤ) : ℤ) : ℝ) /
      ((Nat.lcm p₁.2.1 p₂.2.1 * k'₂ : ℕ) : ℝ)) *
    BettinChandee.eC ((FouvryRadziwill.phaseSlope M a t d d₁ p₁.2.1 * (p₁.1 : ℝ) -
      FouvryRadziwill.phaseSlope M a t d d₁ p₂.2.1 * (p₂.1 : ℝ)) /
      (((δ * δ₁ * δ₂ : ℕ) : ℝ) * (k'₁ : ℝ) * (k'₂ : ℝ)))

private lemma sum_norm_sq_compInnerSum_eq (M N Q : ℝ) (a : ℤ) (t : ℝ) (β : ℕ → ℂ)
    (H δ δ₁ δ₂ d d₁ r₁ r₃ k'₂ : ℕ) (hk₂ : 1 ≤ k'₂) :
    ∑ k'₁ ∈ compK1Block Q δ δ₁ δ₂ d d₁ r₁ k'₂,
        ‖compInnerSum M a t β N H δ δ₁ δ₂ d d₁ r₁ r₃ k'₂ k'₁‖ ^ 2 =
      ‖∑ pair ∈ compValidTriples N H δ δ₁ δ₂ d d₁ r₃ k'₂ ×ˢ
            compValidTriples N H δ δ₁ δ₂ d d₁ r₃ k'₂,
        compTripleWeight a β δ δ₁ δ₂ d d₁ r₁ k'₂ pair.1 *
        starRingEnd ℂ (compTripleWeight a β δ δ₁ δ₂ d d₁ r₁ k'₂ pair.2) *
        compKernelSum M Q a t δ δ₁ δ₂ d d₁ r₁ k'₂ pair.1 pair.2‖ := by
  have hreal_sum :
      (((∑ k'₁ ∈ compK1Block Q δ δ₁ δ₂ d d₁ r₁ k'₂,
        ‖compInnerSum M a t β N H δ δ₁ δ₂ d d₁ r₁ r₃ k'₂ k'₁‖ ^ 2 : ℝ) : ℂ)) =
      ∑ pair ∈ compValidTriples N H δ δ₁ δ₂ d d₁ r₃ k'₂ ×ˢ
            compValidTriples N H δ δ₁ δ₂ d d₁ r₃ k'₂,
        compTripleWeight a β δ δ₁ δ₂ d d₁ r₁ k'₂ pair.1 *
        starRingEnd ℂ (compTripleWeight a β δ δ₁ δ₂ d d₁ r₁ k'₂ pair.2) *
        compKernelSum M Q a t δ δ₁ δ₂ d d₁ r₁ k'₂ pair.1 pair.2 := by
    have h1 :
        (((∑ k'₁ ∈ compK1Block Q δ δ₁ δ₂ d d₁ r₁ k'₂,
          ‖compInnerSum M a t β N H δ δ₁ δ₂ d d₁ r₁ r₃ k'₂ k'₁‖ ^ 2 : ℝ) : ℂ)) =
        ∑ k'₁ ∈ compK1Block Q δ δ₁ δ₂ d d₁ r₁ k'₂,
          compInnerSum M a t β N H δ δ₁ δ₂ d d₁ r₁ r₃ k'₂ k'₁ *
            starRingEnd ℂ (compInnerSum M a t β N H δ δ₁ δ₂ d d₁ r₁ r₃ k'₂ k'₁) := by
      rw [Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun k'₁ _ => ?_
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [h1]
    have h2 : ∀ k'₁ ∈ compK1Block Q δ δ₁ δ₂ d d₁ r₁ k'₂,
        compInnerSum M a t β N H δ δ₁ δ₂ d d₁ r₁ r₃ k'₂ k'₁ *
          starRingEnd ℂ (compInnerSum M a t β N H δ δ₁ δ₂ d d₁ r₁ r₃ k'₂ k'₁) =
        ∑ pair ∈ compValidTriples N H δ δ₁ δ₂ d d₁ r₃ k'₂ ×ˢ
              compValidTriples N H δ δ₁ δ₂ d d₁ r₃ k'₂,
          if Nat.Coprime k'₁ pair.1.2.1 ∧ Nat.Coprime k'₁ pair.2.2.1 then
            compTripleWeight a β δ δ₁ δ₂ d d₁ r₁ k'₂ pair.1 *
            starRingEnd ℂ (compTripleWeight a β δ δ₁ δ₂ d d₁ r₁ k'₂ pair.2) *
            (BettinChandee.eC (((compCombAlpha a (δ * δ₁ * δ₂) d d₁ k'₂ pair.1 pair.2 *
              (BettinChandee.invVal k'₁ (Nat.lcm pair.1.2.1 pair.2.2.1 * k'₂) : ℤ) : ℤ) : ℝ) /
              ((Nat.lcm pair.1.2.1 pair.2.2.1 * k'₂ : ℕ) : ℝ)) *
            BettinChandee.eC ((FouvryRadziwill.phaseSlope M a t d d₁ pair.1.2.1 * (pair.1.1 : ℝ) -
              FouvryRadziwill.phaseSlope M a t d d₁ pair.2.2.1 * (pair.2.1 : ℝ)) /
              (((δ * δ₁ * δ₂ : ℕ) : ℝ) * (k'₁ : ℝ) * (k'₂ : ℝ))))
          else 0 := by
      intro k'₁ hk'₁
      have hcop_k2 : Nat.Coprime k'₁ k'₂ := (Finset.mem_filter.mp hk'₁).2.2
      unfold compInnerSum
      rw [map_sum, Finset.sum_mul_sum, ← Finset.sum_product']
      refine Finset.sum_congr rfl fun pair hpair => ?_
      obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hpair
      have hnu1_pos : 1 ≤ pair.1.2.1 :=
        (FouvryRadziwill.validTriples_mem_props (Finset.mem_filter.mp hp1).1).2.1
      have hnu2_pos : 1 ≤ pair.2.2.1 :=
        (FouvryRadziwill.validTriples_mem_props (Finset.mem_filter.mp hp2).1).2.1
      by_cases hc1 : Nat.Coprime k'₁ pair.1.2.1
      · by_cases hc2 : Nat.Coprime k'₁ pair.2.2.1
        · rw [ite_eq_left hc1, ite_eq_left hc2, ite_eq_left ⟨hc1, hc2⟩]
          simp only [map_mul]
          have hcop_R : Nat.Coprime k'₁ (Nat.lcm pair.1.2.1 pair.2.2.1 * k'₂) :=
            (FouvryRadziwill.coprime_lcm_mul_iff k'₁ pair.1.2.1 pair.2.2.1 k'₂).mpr
              ⟨hcop_k2, hc1, hc2⟩
          have hcomb := FouvryRadziwill.eC_invVal_comb
            (A₁ := compTripleCoeff a (δ * δ₁ * δ₂) d d₁ k'₂ pair.1)
            (A₂ := compTripleCoeff a (δ * δ₁ * δ₂) d d₁ k'₂ pair.2)
            hnu1_pos hnu2_pos hk₂ hcop_R
          have hph :
              BettinChandee.eC
                (FouvryRadziwill.phaseSlope M a t d d₁ pair.1.2.1 * (pair.1.1 : ℝ) /
                  (((δ * δ₁ * δ₂ : ℕ) : ℝ) * (k'₁ : ℝ) * (k'₂ : ℝ))) *
                starRingEnd ℂ (BettinChandee.eC
                  (FouvryRadziwill.phaseSlope M a t d d₁ pair.2.2.1 * (pair.2.1 : ℝ) /
                    (((δ * δ₁ * δ₂ : ℕ) : ℝ) * (k'₁ : ℝ) * (k'₂ : ℝ)))) =
              BettinChandee.eC
                ((FouvryRadziwill.phaseSlope M a t d d₁ pair.1.2.1 * (pair.1.1 : ℝ) -
                  FouvryRadziwill.phaseSlope M a t d d₁ pair.2.2.1 * (pair.2.1 : ℝ)) /
                  (((δ * δ₁ * δ₂ : ℕ) : ℝ) * (k'₁ : ℝ) * (k'₂ : ℝ))) := by
            rw [BettinChandee.star_eC, ← BettinChandee.eC_add]
            congr 1; ring
          unfold compCombAlpha
          rw [← hcomb, ← hph]
          ring
        · rw [ite_eq_left hc1, ite_eq_right hc2, map_zero, mul_zero,
            ite_eq_right (fun h => hc2 h.2)]
      · rw [ite_eq_right hc1, zero_mul, ite_eq_right (fun h => hc1 h.1)]
    rw [Finset.sum_congr rfl h2, Finset.sum_comm]
    refine Finset.sum_congr rfl fun pair _ => ?_
    unfold compKernelSum
    rw [Finset.mul_sum, Finset.sum_filter]
    unfold compK1Block
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun k'₁ _ => ?_
    by_cases hA : (k'₁ : ℤ) ≡ (r₁ : ℤ) [ZMOD ((δ * δ₁ * δ₂ * d * d₁ : ℕ) : ℤ)] ∧
        Nat.Coprime k'₁ k'₂
    · by_cases hB : Nat.Coprime k'₁ pair.1.2.1 ∧ Nat.Coprime k'₁ pair.2.2.1
      · have hR : (k'₁ : ℤ) ≡ (r₁ : ℤ) [ZMOD ((δ * δ₁ * δ₂ * d * d₁ : ℕ) : ℤ)] ∧
            Nat.Coprime k'₁ (Nat.lcm pair.1.2.1 pair.2.2.1 * k'₂) :=
          ⟨hA.1, (FouvryRadziwill.coprime_lcm_mul_iff k'₁ pair.1.2.1 pair.2.2.1 k'₂).mpr
            ⟨hA.2, hB.1, hB.2⟩⟩
        rw [ite_eq_left hA, ite_eq_left hB, ite_eq_left hR]
      · have hR : ¬ ((k'₁ : ℤ) ≡ (r₁ : ℤ) [ZMOD ((δ * δ₁ * δ₂ * d * d₁ : ℕ) : ℤ)] ∧
            Nat.Coprime k'₁ (Nat.lcm pair.1.2.1 pair.2.2.1 * k'₂)) := fun h => by
          have hc := (FouvryRadziwill.coprime_lcm_mul_iff k'₁ pair.1.2.1 pair.2.2.1 k'₂).mp h.2
          exact hB ⟨hc.2.1, hc.2.2⟩
        rw [ite_eq_left hA, ite_eq_right hB, ite_eq_right hR]
    · have hR : ¬ ((k'₁ : ℤ) ≡ (r₁ : ℤ) [ZMOD ((δ * δ₁ * δ₂ * d * d₁ : ℕ) : ℤ)] ∧
          Nat.Coprime k'₁ (Nat.lcm pair.1.2.1 pair.2.2.1 * k'₂)) := fun h => by
        have hc := (FouvryRadziwill.coprime_lcm_mul_iff k'₁ pair.1.2.1 pair.2.2.1 k'₂).mp h.2
        exact hA ⟨h.1, hc.1⟩
      rw [ite_eq_right hA, ite_eq_right hR]
  have hnn : 0 ≤ ∑ k'₁ ∈ compK1Block Q δ δ₁ δ₂ d d₁ r₁ k'₂,
      ‖compInnerSum M a t β N H δ δ₁ δ₂ d d₁ r₁ r₃ k'₂ k'₁‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  rw [← hreal_sum, Complex.norm_real, Real.norm_of_nonneg hnn]

private lemma compKernelSum_trivial_bound {M Q D : ℝ}
    (hD : 1 ≤ D) (hQ : 4096 * D ^ (3 : ℕ) < Q) (a : ℤ) (t : ℝ)
    {δ δ₁ δ₂ d d₁ r₁ k'₂ : ℕ}
    (hδ : 1 ≤ δ) (hδD : δ ≤ ⌊D⌋₊) (hδ₁ : 1 ≤ δ₁) (hδ₁D : δ₁ ≤ ⌊D⌋₊)
    (p₁ p₂ : ℤ × ℕ × ℕ) :
    ‖compKernelSum M Q a t δ δ₁ δ₂ d d₁ r₁ k'₂ p₁ p₂‖ ≤
      2 * Q / ((δ * δ₁ : ℕ) : ℝ) := by
  have hδ_le : (δ : ℝ) ≤ D := (Nat.le_floor_iff (by linarith only [hD])).mp hδD
  have hδ1_le : (δ₁ : ℝ) ≤ D := (Nat.le_floor_iff (by linarith only [hD])).mp hδ₁D
  have hsD : ((δ * δ₁ : ℕ) : ℝ) ≤ D ^ 2 := by
    push_cast
    calc
      (δ : ℝ) * (δ₁ : ℝ) ≤ D * D :=
        mul_le_mul hδ_le hδ1_le (Nat.cast_nonneg _) (by linarith only [hD])
      _ = D ^ 2 := by ring
  have hcard_I := (div_range_bounds hD hQ (Nat.mul_pos hδ hδ₁) hsD).2.2.2.2.2
  unfold compKernelSum
  calc
    ‖∑ k'₁ ∈ (Finset.Icc (⌊Q⌋₊ / (δ * δ₁)) (⌊2 * Q⌋₊ / (δ * δ₁))).filter (fun k'₁ : ℕ =>
        (k'₁ : ℤ) ≡ (r₁ : ℤ) [ZMOD ((δ * δ₁ * δ₂ * d * d₁ : ℕ) : ℤ)] ∧
        Nat.Coprime k'₁ (Nat.lcm p₁.2.1 p₂.2.1 * k'₂)),
      BettinChandee.eC (((compCombAlpha a (δ * δ₁ * δ₂) d d₁ k'₂ p₁ p₂ *
        (BettinChandee.invVal k'₁ (Nat.lcm p₁.2.1 p₂.2.1 * k'₂) : ℤ) : ℤ) : ℝ) /
        ((Nat.lcm p₁.2.1 p₂.2.1 * k'₂ : ℕ) : ℝ)) *
      BettinChandee.eC ((FouvryRadziwill.phaseSlope M a t d d₁ p₁.2.1 * (p₁.1 : ℝ) -
        FouvryRadziwill.phaseSlope M a t d d₁ p₂.2.1 * (p₂.1 : ℝ)) /
        (((δ * δ₁ * δ₂ : ℕ) : ℝ) * (k'₁ : ℝ) * (k'₂ : ℝ)))‖
      ≤ ∑ _k'₁ ∈ (Finset.Icc (⌊Q⌋₊ / (δ * δ₁)) (⌊2 * Q⌋₊ / (δ * δ₁))).filter (fun k'₁ : ℕ =>
          (k'₁ : ℤ) ≡ (r₁ : ℤ) [ZMOD ((δ * δ₁ * δ₂ * d * d₁ : ℕ) : ℤ)] ∧
          Nat.Coprime k'₁ (Nat.lcm p₁.2.1 p₂.2.1 * k'₂)), (1 : ℝ) := by
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ => ?_)
          rw [norm_mul, BettinChandee.norm_eC, BettinChandee.norm_eC, mul_one]
    _ = (((Finset.Icc (⌊Q⌋₊ / (δ * δ₁)) (⌊2 * Q⌋₊ / (δ * δ₁))).filter (fun k'₁ : ℕ =>
          (k'₁ : ℤ) ≡ (r₁ : ℤ) [ZMOD ((δ * δ₁ * δ₂ * d * d₁ : ℕ) : ℤ)] ∧
          Nat.Coprime k'₁ (Nat.lcm p₁.2.1 p₂.2.1 * k'₂))).card : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_one]
    _ ≤ ((Finset.Icc (⌊Q⌋₊ / (δ * δ₁)) (⌊2 * Q⌋₊ / (δ * δ₁))).card : ℝ) := by
          exact_mod_cast Finset.card_filter_le _ _
    _ ≤ 2 * Q / ((δ * δ₁ : ℕ) : ℝ) := hcard_I

private lemma abs_comp_phaseSlope_le {M N x : ℝ} {a : ℤ} {t : ℝ} {d d₁ ν₁' : ℕ}
    (hN : 2 ≤ N) (hM : 0 ≤ M) (hx_hi : x ≤ 4 * M * N)
    (ha_hi : (a.natAbs : ℝ) ≤ x / 12) (ht_lo : 1 / 2 ≤ t) (ht_hi : t ≤ 5 / 2)
    (hn1 : d * d₁ * ν₁' ∈ Finset.Ioc ⌊N⌋₊ ⌊2 * N⌋₊) :
    |FouvryRadziwill.phaseSlope M a t d d₁ ν₁'| ≤ 3 * M := by
  unfold FouvryRadziwill.phaseSlope
  have hn1_gt : N < ((d * d₁ * ν₁' : ℕ) : ℝ) :=
    FouvryRadziwill.dyadic2_gt (by linarith only [hN]) hn1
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

private lemma compKernelSum_offdiag_bound {M N x Q D C_div ε : ℝ}
    {H δ δ₁ δ₂ d d₁ r₁ r₃ k'₂ : ℕ} {a : ℤ} {t : ℝ} {p₁ p₂ : ℤ × ℕ × ℕ}
    (hN : 2 ≤ N) (hNM : N ≤ M) (hx_hi : x ≤ 4 * M * N)
    (hQx : Q ≤ x) (hD : 1 ≤ D)
    (hH : 1 ≤ H) (hHQ : 64 * D ^ (3 : ℕ) * (H : ℝ) * (2 * N) ^ 3 < Q)
    (ha_hi : (a.natAbs : ℝ) ≤ x / 12) (ht_lo : 1 / 2 ≤ t) (ht_hi : t ≤ 5 / 2)
    (hδ : 1 ≤ δ) (hδD : δ ≤ ⌊D⌋₊) (hδ₁ : 1 ≤ δ₁) (hδ₁D : δ₁ ≤ ⌊D⌋₊)
    (hδ₂ : 1 ≤ δ₂) (hs2 : FouvryRadziwill.IsSmoothOver δ δ₂)
    (hd : 1 ≤ d) (hd₁ : 1 ≤ d₁) (hsm_d : FouvryRadziwill.IsSmoothOver d d₁)
    (hk₂ : k'₂ ∈ compK2Set Q a δ δ₁ δ₂ d)
    (hp₁ : p₁ ∈ compValidTriples N H δ δ₁ δ₂ d d₁ r₃ k'₂)
    (hp₂ : p₂ ∈ compValidTriples N H δ δ₁ δ₂ d d₁ r₃ k'₂)
    (hC_div : 0 < C_div) (hε : 0 < ε)
    (hdiv : ∀ n : ℕ, 1 ≤ n → FouvryRadziwill.tau n ≤ C_div * (n : ℝ) ^ ε) :
    ‖compKernelSum M Q a t δ δ₁ δ₂ d d₁ r₁ k'₂ p₁ p₂‖ ≤
      200 * D * (1 + (H : ℝ) * M / Q ^ 2) *
        (4 * C_div * x ^ (2 * ε) *
            (Nat.gcd (Nat.lcm p₁.2.1 p₂.2.1 * (diagDiff d₁ p₁ p₂).natAbs) k'₂ : ℝ) +
         24 * C_div ^ 2 * (1 / ε + 1) * x ^ (5 * ε) * N * Real.sqrt Q) := by
  obtain ⟨h4096D3, h4096, _, _, h16N2, _⟩ := comp_regime_Q_bounds hN hD hH hHQ
  obtain ⟨_, hq2_cs, hcop_k2g, hcop_k2d⟩ := Finset.mem_filter.mp hk₂
  obtain ⟨hq2_lo, hq2_hi, hq2_pos, _⟩ := compSet_bounds (by linarith only [h4096]) hq2_cs
  have hk2_pos : 1 ≤ k'₂ := by
    by_contra h0; push Not at h0; interval_cases k'₂; simp at hq2_pos
  have hk2_le_2Q : (k'₂ : ℝ) ≤ 2 * Q := by
    have h1 : (k'₂ : ℝ) ≤ ((δ * δ₂ * k'₂ : ℕ) : ℝ) := by
      exact_mod_cast Nat.le_mul_of_pos_left k'₂ (Nat.mul_pos hδ hδ₂)
    exact h1.trans hq2_hi
  obtain ⟨hh1, hnu1_lo, hnu1_hi, _, _, hn1, _, _, _, _⟩ :=
    FouvryRadziwill.validTriples_mem_props (Finset.mem_filter.mp hp₁).1
  obtain ⟨hh2, hnu1'_lo, hnu1'_hi, _, _, hn1', _, _, _, _⟩ :=
    FouvryRadziwill.validTriples_mem_props (Finset.mem_filter.mp hp₂).1
  have hN_nn : 0 ≤ N := by linarith only [hN]
  have hM_nn : 0 ≤ M := by linarith only [hN, hNM]
  have hQ_pos : 0 < Q := by linarith only [h4096]
  have hx_ge1 : 1 ≤ x := by linarith only [h4096, hQx]
  have hx_pos : 0 < x := by linarith only [hx_ge1]
  have hδ_le : (δ : ℝ) ≤ D := (Nat.le_floor_iff (by linarith only [hD])).mp hδD
  have hδ1_le : (δ₁ : ℝ) ≤ D := (Nat.le_floor_iff (by linarith only [hD])).mp hδ₁D
  have hdd1_leD2 : ((δ * δ₁ : ℕ) : ℝ) ≤ D ^ 2 := by
    push_cast
    calc
      (δ : ℝ) * (δ₁ : ℝ) ≤ D * D :=
        mul_le_mul hδ_le hδ1_le (Nat.cast_nonneg _) (by linarith only [hD])
      _ = D ^ 2 := by ring
  obtain ⟨hL1_pos, hL1R1, hL1_gt, _, hlen_le, _⟩ :=
    div_range_bounds hD h4096D3 (Nat.mul_pos hδ hδ₁) hdd1_leD2
  set γ : ℕ := δ * δ₁ * δ₂
  set L_lcm : ℕ := Nat.lcm p₁.2.1 p₂.2.1
  set R_mod : ℕ := L_lcm * k'₂
  have hγ_pos : 1 ≤ γ := Nat.mul_pos (Nat.mul_pos hδ hδ₁) hδ₂
  have hL_lcm_pos : 1 ≤ L_lcm := Nat.pos_of_ne_zero (Nat.lcm_ne_zero (by omega) (by omega))
  have hR_pos : 1 ≤ R_mod := Nat.mul_pos hL_lcm_pos hk2_pos
  have hcop_ap_R : Nat.Coprime (γ * d * d₁) R_mod := by
    have hc1 := (compValidTriples_coprime_aux hs2 hsm_d hcop_k2g hcop_k2d hp₁).2.1
    have hc2 := (compValidTriples_coprime_aux hs2 hsm_d hcop_k2g hcop_k2d hp₂).2.1
    have hc_lcm : Nat.Coprime (γ * d * d₁) L_lcm :=
      (hc1.mul_right hc2).coprime_dvd_right (Nat.lcm_dvd (dvd_mul_right _ _) (dvd_mul_left _ _))
    have hd1_k2 : Nat.Coprime d₁ k'₂ := (comp_coprime_of_isSmoothOver hsm_d hcop_k2d).symm
    have hc_k2 : Nat.Coprime (γ * d * d₁) k'₂ :=
      (hcop_k2g.symm.mul_left hcop_k2d.symm).mul_left hd1_k2
    exact hc_lcm.mul_right hc_k2
  let C_num : ℝ := (FouvryRadziwill.phaseSlope M a t d d₁ p₁.2.1 * (p₁.1 : ℝ) -
    FouvryRadziwill.phaseSlope M a t d d₁ p₂.2.1 * (p₂.1 : ℝ)) / ((γ : ℝ) * (k'₂ : ℝ))
  let φ : ℕ → ℝ := fun k'₁ => C_num / (k'₁ : ℝ)
  have hφ_eq : ∀ k'₁ : ℕ,
      (FouvryRadziwill.phaseSlope M a t d d₁ p₁.2.1 * (p₁.1 : ℝ) -
        FouvryRadziwill.phaseSlope M a t d d₁ p₂.2.1 * (p₂.1 : ℝ)) /
        (((δ * δ₁ * δ₂ : ℕ) : ℝ) * (k'₁ : ℝ) * (k'₂ : ℝ)) = φ k'₁ := fun k'₁ => by
    dsimp only [φ, C_num, γ]; ring
  set V : ℝ := 24 * D * (H : ℝ) * M / Q ^ 2
  have hV_nn : 0 ≤ V := by positivity
  have hvar : ∑ k'₁ ∈ Finset.Ico (⌊Q⌋₊ / (δ * δ₁)) (⌊2 * Q⌋₊ / (δ * δ₁)),
      |φ k'₁ - φ (k'₁ + 1)| ≤ V := by
    have h1 := FouvryRadziwill.total_variation_div_nat_le hL1_pos hL1R1 C_num
    have hnum_bd : |FouvryRadziwill.phaseSlope M a t d d₁ p₁.2.1 * (p₁.1 : ℝ) -
        FouvryRadziwill.phaseSlope M a t d d₁ p₂.2.1 * (p₂.1 : ℝ)| ≤ 6 * M * (H : ℝ) := by
      have hs1 := abs_comp_phaseSlope_le hN hM_nn hx_hi ha_hi ht_lo ht_hi hn1
      have hs2' := abs_comp_phaseSlope_le hN hM_nn hx_hi ha_hi ht_lo ht_hi hn1'
      have hh1_abs : |(p₁.1 : ℝ)| ≤ (H : ℝ) := by
        have := Finset.mem_Icc.mp (Finset.mem_filter.mp hh1).1
        rw [abs_le]; constructor <;> exact_mod_cast (by omega : _ ≤ _)
      have hh2_abs : |(p₂.1 : ℝ)| ≤ (H : ℝ) := by
        have := Finset.mem_Icc.mp (Finset.mem_filter.mp hh2).1
        rw [abs_le]; constructor <;> exact_mod_cast (by omega : _ ≤ _)
      have ht := abs_sub (FouvryRadziwill.phaseSlope M a t d d₁ p₁.2.1 * (p₁.1 : ℝ))
        (FouvryRadziwill.phaseSlope M a t d d₁ p₂.2.1 * (p₂.1 : ℝ))
      rw [abs_mul, abs_mul] at ht
      have hm1 := mul_le_mul hs1 hh1_abs (abs_nonneg _) (by linarith only [hM_nn])
      have hm2 := mul_le_mul hs2' hh2_abs (abs_nonneg _) (by linarith only [hM_nn])
      linarith only [ht, hm1, hm2]
    have hden_ge : Q ^ 2 / (4 * D) ≤ ((γ : ℝ) * (k'₂ : ℝ)) * ((⌊Q⌋₊ / (δ * δ₁) : ℕ) : ℝ) := by
      have hL1_mul : Q / 2 ≤ ((δ * δ₁ : ℕ) : ℝ) * ((⌊Q⌋₊ / (δ * δ₁) : ℕ) : ℝ) := by
        have hpos : (0 : ℝ) < 2 * ((δ * δ₁ : ℕ) : ℝ) := by
          have : 0 < δ * δ₁ := Nat.mul_pos hδ hδ₁; positivity
        have hlt := (div_lt_iff₀ hpos).mp hL1_gt
        linarith only [hlt]
      have hprod : (Q / 2) * (Q / 2) ≤
          ((δ * δ₂ * k'₂ : ℕ) : ℝ) * (((δ * δ₁ : ℕ) : ℝ) * ((⌊Q⌋₊ / (δ * δ₁) : ℕ) : ℝ)) :=
        mul_le_mul hq2_lo.le hL1_mul (by positivity) (by positivity)
      have hid : ((δ * δ₂ * k'₂ : ℕ) : ℝ) * (((δ * δ₁ : ℕ) : ℝ) * ((⌊Q⌋₊ / (δ * δ₁) : ℕ) : ℝ)) =
          (δ : ℝ) * (((γ : ℝ) * (k'₂ : ℝ)) * ((⌊Q⌋₊ / (δ * δ₁) : ℕ) : ℝ)) := by
        dsimp only [γ]; push_cast; ring
      have hδ_mul : (δ : ℝ) * (((γ : ℝ) * (k'₂ : ℝ)) * ((⌊Q⌋₊ / (δ * δ₁) : ℕ) : ℝ)) ≤
          D * (((γ : ℝ) * (k'₂ : ℝ)) * ((⌊Q⌋₊ / (δ * δ₁) : ℕ) : ℝ)) :=
        mul_le_mul_of_nonneg_right hδ_le (by positivity)
      rw [div_le_iff₀ (by positivity : (0 : ℝ) < 4 * D)]
      nlinarith only [hprod, hid, hδ_mul]
    have hC_bd : |C_num| / ((⌊Q⌋₊ / (δ * δ₁) : ℕ) : ℝ) ≤ V := by
      dsimp only [C_num, V]
      rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < (γ : ℝ) * (k'₂ : ℝ)), div_div]
      calc
        |FouvryRadziwill.phaseSlope M a t d d₁ p₁.2.1 * (p₁.1 : ℝ) -
            FouvryRadziwill.phaseSlope M a t d d₁ p₂.2.1 * (p₂.1 : ℝ)| /
            ((γ : ℝ) * (k'₂ : ℝ) * ((⌊Q⌋₊ / (δ * δ₁) : ℕ) : ℝ))
          ≤ (6 * M * (H : ℝ)) / (Q ^ 2 / (4 * D)) :=
            div_le_div₀ (by positivity) hnum_bd (by positivity) hden_ge
        _ = 24 * D * (H : ℝ) * M / Q ^ 2 := by
            have hD0 : D ≠ 0 := by linarith only [hD]
            field_simp [hQ_pos.ne', hD0]; ring
    exact h1.trans hC_bd
  have hkl := BettinChandee.incomplete_kloosterman_ap_phase
    (⌊Q⌋₊ / (δ * δ₁)) (⌊2 * Q⌋₊ / (δ * δ₁)) (γ * d * d₁) R_mod 1
    (Nat.mul_pos (Nat.mul_pos hγ_pos hd) hd₁) hR_pos le_rfl (r₁ : ℤ)
    (compCombAlpha a γ d d₁ k'₂ p₁ p₂) φ V hV_nn hvar
  dsimp only at hkl
  have hgcd_one : Nat.gcd (γ * d * d₁) R_mod = 1 := hcop_ap_R.gcd_eq_one
  have hgi_one : BettinChandee.gcdInfty (γ * d * d₁) R_mod = 1 :=
    BettinChandee.gcdInfty_eq_one_of_coprime hR_pos hcop_ap_R
  rw [hgcd_one, hgi_one, Nat.div_one, mul_one] at hkl
  have hd1_card : ((Nat.divisors 1).card : ℝ) = 1 := by simp
  rw [hd1_card, one_mul] at hkl
  have hker_eq :
      compKernelSum M Q a t δ δ₁ δ₂ d d₁ r₁ k'₂ p₁ p₂ =
      ∑ x ∈ (Finset.Icc (⌊Q⌋₊ / (δ * δ₁)) (⌊2 * Q⌋₊ / (δ * δ₁))).filter (fun x : ℕ =>
          (x : ℤ) ≡ (r₁ : ℤ) [ZMOD ((γ * d * d₁ : ℕ) : ℤ)] ∧ Nat.Coprime x R_mod),
        BettinChandee.eC (((compCombAlpha a γ d d₁ k'₂ p₁ p₂ *
          (BettinChandee.invVal x R_mod : ℤ) : ℤ) : ℝ) / (R_mod : ℝ)) *
        BettinChandee.eC (φ x) := by
    unfold compKernelSum
    refine Finset.sum_congr rfl fun k'₁ _ => ?_
    rw [hφ_eq k'₁]
  rw [hker_eq]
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
    have h1 : (R_mod : ℝ) = (L_lcm : ℝ) * (k'₂ : ℝ) := by dsimp [R_mod]; push_cast; ring
    rw [h1]
    calc
      (L_lcm : ℝ) * (k'₂ : ℝ) ≤ (4 * N ^ 2) * (2 * Q) :=
        mul_le_mul hL_lcm_le hk2_le_2Q (Nat.cast_nonneg _) (by positivity)
      _ = 8 * N ^ 2 * Q := by ring
  have hR_le_x2 : (R_mod : ℝ) ≤ x ^ 2 := by
    have h8N2 : 8 * N ^ 2 ≤ Q := by linarith only [h16N2, sq_nonneg N]
    calc
      (R_mod : ℝ) ≤ 8 * N ^ 2 * Q := hR_le_8N2Q
      _ ≤ Q * Q := mul_le_mul_of_nonneg_right h8N2 hQ_pos.le
      _ ≤ x * x := mul_le_mul hQx hQx hQ_pos.le hx_pos.le
      _ = x ^ 2 := by ring
  have htauR_le : FouvryRadziwill.tau R_mod ≤ C_div * x ^ (2 * ε) := by
    have h1 : FouvryRadziwill.tau R_mod ≤ C_div * (x ^ 2) ^ ε :=
      (hdiv R_mod hR_pos).trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (Nat.cast_nonneg _) hR_le_x2 hε.le) hC_div.le)
    have h2 : (x ^ 2) ^ ε = x ^ (2 * ε) := by
      rw [← Real.rpow_natCast x 2, ← Real.rpow_mul hx_pos.le]; congr 1
    rwa [h2] at h1
  have htauR_sq : FouvryRadziwill.tau R_mod ^ 2 ≤ C_div ^ 2 * x ^ (4 * ε) := by
    have h3 : FouvryRadziwill.tau R_mod ^ 2 ≤ (C_div * x ^ (2 * ε)) ^ 2 :=
      pow_le_pow_left₀ (FouvryRadziwill.tau_nonneg R_mod) htauR_le 2
    have h4 : (C_div * x ^ (2 * ε)) ^ 2 = C_div ^ 2 * x ^ (4 * ε) := by
      rw [mul_pow, ← Real.rpow_natCast (x ^ (2 * ε)) 2, ← Real.rpow_mul hx_pos.le]
      congr 2; push_cast; ring
    exact h3.trans (le_of_eq h4)
  have hlogR_le : Real.log (R_mod : ℝ) + 1 ≤ 2 * (1 / ε + 1) * x ^ ε := by
    have h1 : Real.log (R_mod : ℝ) ≤ Real.log (x ^ 2) :=
      Real.log_le_log (by exact_mod_cast hR_pos) hR_le_x2
    rw [Real.log_pow] at h1
    push_cast at h1
    have h2 := FouvryRadziwill.log_add_one_le_rpow hx_ge1 hε
    linarith only [h1, h2]
  have hsqrtR_le : Real.sqrt (R_mod : ℝ) ≤ 4 * N * Real.sqrt Q := by
    have h1 : Real.sqrt (R_mod : ℝ) ≤ Real.sqrt (16 * N ^ 2 * Q) :=
      Real.sqrt_le_sqrt (by linarith only [hR_le_8N2Q, show 0 ≤ 8 * N ^ 2 * Q by positivity])
    have h2 : Real.sqrt (16 * N ^ 2 * Q) = 4 * N * Real.sqrt Q := by
      have heq : 16 * N ^ 2 * Q = (4 * N) ^ 2 * Q := by ring
      rw [heq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by linarith only [hN_nn])]
    linarith only [h1, h2]
  have hterm1 :
      ((Nat.divisors R_mod).card : ℝ) * (Nat.gcd (compCombAlpha a γ d d₁ k'₂ p₁ p₂).natAbs R_mod : ℝ) *
        (((⌊2 * Q⌋₊ / (δ * δ₁) + 1 - ⌊Q⌋₊ / (δ * δ₁) : ℕ) : ℝ) /
          ((R_mod : ℝ) * ((γ * d * d₁ : ℕ) : ℝ))) ≤
      4 * C_div * x ^ (2 * ε) *
        (Nat.gcd (L_lcm * (diagDiff d₁ p₁ p₂).natAbs) k'₂ : ℝ) := by
    have hgcd_le : Nat.gcd (compCombAlpha a γ d d₁ k'₂ p₁ p₂).natAbs R_mod ≤
        L_lcm * Nat.gcd (L_lcm * (diagDiff d₁ p₁ p₂).natAbs) k'₂ :=
      (gcd_mul_right_le hL_lcm_pos hk2_pos).trans
        (Nat.mul_le_mul_left L_lcm (comp_gcd_combAlpha_le hs2 hsm_d hk₂ hp₁ hp₂))
    have hlen_2Q : (((⌊2 * Q⌋₊ / (δ * δ₁) + 1 - ⌊Q⌋₊ / (δ * δ₁) : ℕ) : ℝ)) ≤ 2 * Q := by
      have hs1 : (1 : ℝ) ≤ ((δ * δ₁ : ℕ) : ℝ) := by exact_mod_cast Nat.mul_pos hδ hδ₁
      exact hlen_le.trans (div_le_self (by positivity) hs1)
    have hRden_ge : (L_lcm : ℝ) * (Q / 2) ≤ (R_mod : ℝ) * ((γ * d * d₁ : ℕ) : ℝ) := by
      have hfac1 : (1 : ℝ) ≤ ((δ₁ * d * d₁ : ℕ) : ℝ) := by
        exact_mod_cast Nat.mul_pos (Nat.mul_pos hδ₁ hd) hd₁
      have heq : (R_mod : ℝ) * ((γ * d * d₁ : ℕ) : ℝ) =
          (L_lcm : ℝ) * ((δ * δ₂ * k'₂ : ℕ) : ℝ) * ((δ₁ * d * d₁ : ℕ) : ℝ) := by
        dsimp only [R_mod, γ]; push_cast; ring
      rw [heq]
      have h1 : (L_lcm : ℝ) * (Q / 2) ≤ (L_lcm : ℝ) * ((δ * δ₂ * k'₂ : ℕ) : ℝ) :=
        mul_le_mul_of_nonneg_left hq2_lo.le (Nat.cast_nonneg _)
      have h2 : (L_lcm : ℝ) * ((δ * δ₂ * k'₂ : ℕ) : ℝ) * 1 ≤
          (L_lcm : ℝ) * ((δ * δ₂ * k'₂ : ℕ) : ℝ) * ((δ₁ * d * d₁ : ℕ) : ℝ) :=
        mul_le_mul_of_nonneg_left hfac1 (by positivity)
      linarith only [h1, h2]
    have hL_lcm_posR : (0 : ℝ) < (L_lcm : ℝ) := by exact_mod_cast hL_lcm_pos
    have hratio :
        (Nat.gcd (compCombAlpha a γ d d₁ k'₂ p₁ p₂).natAbs R_mod : ℝ) *
          (((⌊2 * Q⌋₊ / (δ * δ₁) + 1 - ⌊Q⌋₊ / (δ * δ₁) : ℕ) : ℝ) /
            ((R_mod : ℝ) * ((γ * d * d₁ : ℕ) : ℝ))) ≤
        4 * (Nat.gcd (L_lcm * (diagDiff d₁ p₁ p₂).natAbs) k'₂ : ℝ) := by
      calc
        (Nat.gcd (compCombAlpha a γ d d₁ k'₂ p₁ p₂).natAbs R_mod : ℝ) *
            (((⌊2 * Q⌋₊ / (δ * δ₁) + 1 - ⌊Q⌋₊ / (δ * δ₁) : ℕ) : ℝ) /
              ((R_mod : ℝ) * ((γ * d * d₁ : ℕ) : ℝ)))
          ≤ ((L_lcm : ℝ) * (Nat.gcd (L_lcm * (diagDiff d₁ p₁ p₂).natAbs) k'₂ : ℝ)) *
              ((2 * Q) / ((L_lcm : ℝ) * (Q / 2))) :=
            mul_le_mul (by exact_mod_cast hgcd_le)
              (div_le_div₀ (by positivity) hlen_2Q (by positivity) hRden_ge)
              (by positivity) (by positivity)
        _ = 4 * (Nat.gcd (L_lcm * (diagDiff d₁ p₁ p₂).natAbs) k'₂ : ℝ) := by
            field_simp [hL_lcm_posR.ne', hQ_pos.ne']; ring
    change FouvryRadziwill.tau R_mod * _ * _ ≤ _
    rw [mul_assoc]
    calc
      FouvryRadziwill.tau R_mod *
          ((Nat.gcd (compCombAlpha a γ d d₁ k'₂ p₁ p₂).natAbs R_mod : ℝ) *
            (((⌊2 * Q⌋₊ / (δ * δ₁) + 1 - ⌊Q⌋₊ / (δ * δ₁) : ℕ) : ℝ) /
              ((R_mod : ℝ) * ((γ * d * d₁ : ℕ) : ℝ))))
        ≤ (C_div * x ^ (2 * ε)) *
            (4 * (Nat.gcd (L_lcm * (diagDiff d₁ p₁ p₂).natAbs) k'₂ : ℝ)) :=
          mul_le_mul htauR_le hratio (by positivity) (by positivity)
      _ = 4 * C_div * x ^ (2 * ε) *
            (Nat.gcd (L_lcm * (diagDiff d₁ p₁ p₂).natAbs) k'₂ : ℝ) := by ring
  have hterm2 :
      3 * (((1 : ℕ) : ℝ) / ((1 : ℕ) : ℝ)) * ((Nat.divisors R_mod).card : ℝ) ^ 2 *
        (Real.log (R_mod : ℝ) + 1) * Real.sqrt (R_mod : ℝ) ≤
      24 * C_div ^ 2 * (1 / ε + 1) * x ^ (5 * ε) * N * Real.sqrt Q := by
    change 3 * (((1 : ℕ) : ℝ) / ((1 : ℕ) : ℝ)) * FouvryRadziwill.tau R_mod ^ 2 *
      (Real.log (R_mod : ℝ) + 1) * Real.sqrt (R_mod : ℝ) ≤ _
    simp only [Nat.cast_one, div_one, mul_one]
    have h1 : FouvryRadziwill.tau R_mod ^ 2 * (Real.log (R_mod : ℝ) + 1) ≤
        (C_div ^ 2 * x ^ (4 * ε)) * (2 * (1 / ε + 1) * x ^ ε) :=
      mul_le_mul htauR_sq hlogR_le (by positivity) (by positivity)
    have h2 : (FouvryRadziwill.tau R_mod ^ 2 * (Real.log (R_mod : ℝ) + 1)) * Real.sqrt (R_mod : ℝ) ≤
        ((C_div ^ 2 * x ^ (4 * ε)) * (2 * (1 / ε + 1) * x ^ ε)) * (4 * N * Real.sqrt Q) :=
      mul_le_mul h1 hsqrtR_le (Real.sqrt_nonneg _) (by positivity)
    have hpow5 : x ^ (4 * ε) * x ^ ε = x ^ (5 * ε) := by
      rw [← Real.rpow_add hx_pos]; congr 1; ring
    calc
      3 * FouvryRadziwill.tau R_mod ^ 2 * (Real.log (R_mod : ℝ) + 1) * Real.sqrt (R_mod : ℝ)
        = 3 * ((FouvryRadziwill.tau R_mod ^ 2 * (Real.log (R_mod : ℝ) + 1)) *
            Real.sqrt (R_mod : ℝ)) := by ring
      _ ≤ 3 * (((C_div ^ 2 * x ^ (4 * ε)) * (2 * (1 / ε + 1) * x ^ ε)) * (4 * N * Real.sqrt Q)) :=
          mul_le_mul_of_nonneg_left h2 (by norm_num)
      _ = 24 * C_div ^ 2 * (1 / ε + 1) * (x ^ (4 * ε) * x ^ ε) * N * Real.sqrt Q := by ring
      _ = 24 * C_div ^ 2 * (1 / ε + 1) * x ^ (5 * ε) * N * Real.sqrt Q := by rw [hpow5]
  have hpiV : 1 + 2 * Real.pi * V ≤ 200 * D * (1 + (H : ℝ) * M / Q ^ 2) := by
    have hpi : Real.pi < 4 := Real.pi_lt_four
    dsimp only [V]
    have hnn : 0 ≤ D * ((H : ℝ) * M / Q ^ 2) := by positivity
    have heq : 2 * Real.pi * (24 * D * (H : ℝ) * M / Q ^ 2) =
        48 * Real.pi * (D * ((H : ℝ) * M / Q ^ 2)) := by ring
    have heq2 : 200 * D * (1 + (H : ℝ) * M / Q ^ 2) =
        200 * D + 200 * (D * ((H : ℝ) * M / Q ^ 2)) := by ring
    nlinarith only [hpi, hD, hnn, heq, heq2]
  have hsum_terms := add_le_add hterm1 hterm2
  exact hkl.trans (mul_le_mul hpiV hsum_terms (by positivity) (by positivity))

private lemma inner_k1_sq_energy_bound
    {k : ℕ} {M N x Q D C_div ε : ℝ} {H δ δ₁ δ₂ d d₁ r₁ r₃ k'₂ : ℕ}
    {a : ℤ} {t : ℝ} {β : ℕ → ℂ}
    (hN : 2 ≤ N) (hNM : N ≤ M) (hx_hi : x ≤ 4 * M * N)
    (hQx : Q ≤ x) (hD : 1 ≤ D) (hDN : D < N)
    (hH : 1 ≤ H) (hHQ : 64 * D ^ (3 : ℕ) * (H : ℝ) * (2 * N) ^ 3 < Q)
    (ha_hi : (a.natAbs : ℝ) ≤ x / 12) (ht_lo : 1 / 2 ≤ t) (ht_hi : t ≤ 5 / 2)
    (hβ : ∀ n ∈ Finset.Ioc ⌊N⌋₊ ⌊2 * N⌋₊, ‖β n‖ ≤ ((n.divisors.card : ℝ) ^ k))
    (hδ : 1 ≤ δ) (hδD : δ ≤ ⌊D⌋₊) (hδ₁ : 1 ≤ δ₁) (hδ₁D : δ₁ ≤ ⌊D⌋₊)
    (hδ₂ : 1 ≤ δ₂) (hs2 : FouvryRadziwill.IsSmoothOver δ δ₂)
    (hd : 1 ≤ d) (hdD : d ≤ ⌊D⌋₊) (hd₁ : 1 ≤ d₁) (hsm_d : FouvryRadziwill.IsSmoothOver d d₁)
    (hk₂ : k'₂ ∈ compK2Set Q a δ δ₁ δ₂ d)
    (hC_div : 0 < C_div) (hε : 0 < ε)
    (hdiv : ∀ n : ℕ, 1 ≤ n → FouvryRadziwill.tau n ≤ C_div * (n : ℝ) ^ ε) :
    ∑ k'₁ ∈ compK1Block Q δ δ₁ δ₂ d d₁ r₁ k'₂,
        ‖compInnerSum M a t β N H δ δ₁ δ₂ d d₁ r₁ r₃ k'₂ k'₁‖ ^ 2 ≤
      64 * C_div ^ (4 * k + 2) * (1 / ε + 1) * x ^ ((4 * (k : ℝ) + 5) * ε) *
        (Q / ((δ * δ₁ : ℕ) : ℝ)) * (H : ℝ) * N ^ 2 +
      800 * D * C_div ^ (4 * k + 1) * (1 + (H : ℝ) * M / Q ^ 2) *
        x ^ ((4 * (k : ℝ) + 2) * ε) *
        (∑ pair ∈ (FouvryRadziwill.validTriples N H d d₁ r₃ ×ˢ
            FouvryRadziwill.validTriples N H d d₁ r₃).filter (fun pair =>
              diagDiff d₁ pair.1 pair.2 ≠ 0),
          (Nat.gcd (Nat.lcm pair.1.2.1 pair.2.2.1 * (diagDiff d₁ pair.1 pair.2).natAbs) k'₂ : ℝ)) +
      307200 * D * C_div ^ (4 * k + 2) * (1 / ε + 1) * (1 + (H : ℝ) * M / Q ^ 2) *
        x ^ ((4 * (k : ℝ) + 5) * ε) * (H : ℝ) ^ 2 * N ^ 5 * Real.sqrt Q := by
  obtain ⟨h4096D3, h4096, _, h2N2, h16N2, hHQ_lt⟩ := comp_regime_Q_bounds hN hD hH hHQ
  have hN_nn : 0 ≤ N := by linarith only [hN]
  have hM_nn : 0 ≤ M := by linarith only [hN, hNM]
  have hQ_pos : 0 < Q := by linarith only [h4096]
  have hx_ge1 : 1 ≤ x := by linarith only [h4096, hQx]
  have hx_pos : 0 < x := by linarith only [hx_ge1]
  have hk2_pos : 1 ≤ k'₂ := by
    have hq2_pos : 1 ≤ δ * δ₂ * k'₂ := (Finset.mem_filter.mp (Finset.mem_filter.mp hk₂).2.1).2.1
    by_contra h0; push Not at h0; interval_cases k'₂; simp at hq2_pos
  have hwt_bd : ∀ p ∈ compValidTriples N H δ δ₁ δ₂ d d₁ r₃ k'₂,
      ‖compTripleWeight a β δ δ₁ δ₂ d d₁ r₁ k'₂ p‖ ≤ C_div ^ (2 * k) * x ^ (2 * (k : ℝ) * ε) := by
    intro p hp
    obtain ⟨_, _, _, _, _, hn1, hn2, _, _, _⟩ :=
      FouvryRadziwill.validTriples_mem_props (Finset.mem_filter.mp hp).1
    have hn1_pos : 1 ≤ d * d₁ * p.2.1 := FouvryRadziwill.dyadic2_pos (by linarith only [hN]) hn1
    have hn2_pos : 1 ≤ d * p.2.2 := FouvryRadziwill.dyadic2_pos (by linarith only [hN]) hn2
    have h2N_le_x : 2 * N ≤ x := by linarith only [h2N2, hQx]
    have hn1_le : ((d * d₁ * p.2.1 : ℕ) : ℝ) ≤ x :=
      (FouvryRadziwill.dyadic2_le hN_nn hn1).trans h2N_le_x
    have hn2_le : ((d * p.2.2 : ℕ) : ℝ) ≤ x :=
      (FouvryRadziwill.dyadic2_le hN_nn hn2).trans h2N_le_x
    have htau1 : FouvryRadziwill.tau (d * d₁ * p.2.1) ≤ C_div * x ^ ε :=
      (hdiv _ hn1_pos).trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (Nat.cast_nonneg _) hn1_le hε.le) hC_div.le)
    have htau2 : FouvryRadziwill.tau (d * p.2.2) ≤ C_div * x ^ ε :=
      (hdiv _ hn2_pos).trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (Nat.cast_nonneg _) hn2_le hε.le) hC_div.le)
    have hb1 : ‖β (d * d₁ * p.2.1)‖ ≤ (C_div * x ^ ε) ^ k :=
      (hβ _ hn1).trans (pow_le_pow_left₀ (FouvryRadziwill.tau_nonneg _) htau1 k)
    have hb2 : ‖β (d * p.2.2)‖ ≤ (C_div * x ^ ε) ^ k :=
      (hβ _ hn2).trans (pow_le_pow_left₀ (FouvryRadziwill.tau_nonneg _) htau2 k)
    have hpow_eq : (C_div * x ^ ε) ^ k * (C_div * x ^ ε) ^ k =
        C_div ^ (2 * k) * x ^ (2 * (k : ℝ) * ε) := by
      rw [← pow_add, ← two_mul, mul_pow, ← Real.rpow_natCast (x ^ ε) (2 * k),
        ← Real.rpow_mul hx_pos.le]
      congr 2; push_cast; ring
    unfold compTripleWeight
    dsimp only
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_conj, BettinChandee.norm_eC,
      BettinChandee.norm_eC, mul_one, mul_one]
    exact (mul_le_mul hb1 hb2 (norm_nonneg _) (by positivity)).trans (le_of_eq hpow_eq)
  have hwt_pair : ∀ pair ∈ compValidTriples N H δ δ₁ δ₂ d d₁ r₃ k'₂ ×ˢ
        compValidTriples N H δ δ₁ δ₂ d d₁ r₃ k'₂,
      ‖compTripleWeight a β δ δ₁ δ₂ d d₁ r₁ k'₂ pair.1 *
        starRingEnd ℂ (compTripleWeight a β δ δ₁ δ₂ d d₁ r₁ k'₂ pair.2)‖ ≤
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
  set T2 := compValidTriples N H δ δ₁ δ₂ d d₁ r₃ k'₂ ×ˢ compValidTriples N H δ δ₁ δ₂ d d₁ r₃ k'₂
  set T2_diag := T2.filter (fun pair => diagDiff d₁ pair.1 pair.2 = 0)
  set T2_off := T2.filter (fun pair => diagDiff d₁ pair.1 pair.2 ≠ 0)
  have hsplit :
      ∑ k'₁ ∈ compK1Block Q δ δ₁ δ₂ d d₁ r₁ k'₂,
        ‖compInnerSum M a t β N H δ δ₁ δ₂ d d₁ r₁ r₃ k'₂ k'₁‖ ^ 2 ≤
      (∑ pair ∈ T2_diag, ‖compTripleWeight a β δ δ₁ δ₂ d d₁ r₁ k'₂ pair.1 *
        starRingEnd ℂ (compTripleWeight a β δ δ₁ δ₂ d d₁ r₁ k'₂ pair.2)‖ *
        ‖compKernelSum M Q a t δ δ₁ δ₂ d d₁ r₁ k'₂ pair.1 pair.2‖) +
      (∑ pair ∈ T2_off, ‖compTripleWeight a β δ δ₁ δ₂ d d₁ r₁ k'₂ pair.1 *
        starRingEnd ℂ (compTripleWeight a β δ δ₁ δ₂ d d₁ r₁ k'₂ pair.2)‖ *
        ‖compKernelSum M Q a t δ δ₁ δ₂ d d₁ r₁ k'₂ pair.1 pair.2‖) := by
    rw [sum_norm_sq_compInnerSum_eq M N Q a t β H δ δ₁ δ₂ d d₁ r₁ r₃ k'₂ hk2_pos]
    calc
      ‖∑ pair ∈ T2, compTripleWeight a β δ δ₁ δ₂ d d₁ r₁ k'₂ pair.1 *
          starRingEnd ℂ (compTripleWeight a β δ δ₁ δ₂ d d₁ r₁ k'₂ pair.2) *
          compKernelSum M Q a t δ δ₁ δ₂ d d₁ r₁ k'₂ pair.1 pair.2‖
        ≤ ∑ pair ∈ T2, ‖compTripleWeight a β δ δ₁ δ₂ d d₁ r₁ k'₂ pair.1 *
            starRingEnd ℂ (compTripleWeight a β δ δ₁ δ₂ d d₁ r₁ k'₂ pair.2)‖ *
            ‖compKernelSum M Q a t δ δ₁ δ₂ d d₁ r₁ k'₂ pair.1 pair.2‖ :=
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ => le_of_eq (norm_mul _ _))
      _ = _ := (Finset.sum_filter_add_sum_filter_not T2 (fun pair => diagDiff d₁ pair.1 pair.2 = 0) _).symm
  have hdiag_bd :
      ∑ pair ∈ T2_diag, ‖compTripleWeight a β δ δ₁ δ₂ d d₁ r₁ k'₂ pair.1 *
        starRingEnd ℂ (compTripleWeight a β δ δ₁ δ₂ d d₁ r₁ k'₂ pair.2)‖ *
        ‖compKernelSum M Q a t δ δ₁ δ₂ d d₁ r₁ k'₂ pair.1 pair.2‖ ≤
      64 * C_div ^ (4 * k + 2) * (1 / ε + 1) * x ^ ((4 * (k : ℝ) + 5) * ε) *
        (Q / ((δ * δ₁ : ℕ) : ℝ)) * (H : ℝ) * N ^ 2 := by
    have hsub_eq : T2_diag ⊆
        (FouvryRadziwill.validTriples N H d d₁ r₃ ×ˢ
          FouvryRadziwill.validTriples N H d d₁ r₃).filter (fun pair =>
            pair.1.1 * (((d₁ * pair.1.2.1 : ℕ) : ℤ) - (pair.1.2.2 : ℤ)) *
              (pair.2.2.1 : ℤ) * (pair.2.2.2 : ℤ) =
            pair.2.1 * (((d₁ * pair.2.2.1 : ℕ) : ℤ) - (pair.2.2.2 : ℤ)) *
              (pair.1.2.1 : ℤ) * (pair.1.2.2 : ℤ)) := by
      intro pair hpair
      obtain ⟨hmem, hzero⟩ := Finset.mem_filter.mp hpair
      obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hmem
      refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
        ⟨compValidTriples_subset_validTriples N H δ δ₁ δ₂ d d₁ r₃ k'₂ hp1,
         compValidTriples_subset_validTriples N H δ δ₁ δ₂ d d₁ r₃ k'₂ hp2⟩, ?_⟩
      unfold diagDiff at hzero
      exact sub_eq_zero.mp hzero
    have hcard_d : (T2_diag.card : ℝ) ≤
        32 * C_div ^ 2 * x ^ (2 * ε) * (H : ℝ) * N ^ 2 * (Real.log (H : ℝ) + 1) :=
      (by exact_mod_cast Finset.card_le_card hsub_eq : (T2_diag.card : ℝ) ≤ _).trans
        (FouvryRadziwill.diag_card_bound hN hDN hH (by linarith only [h16N2, hQx])
          hd hdD hd₁ hsm_d hC_div hε hdiv)
    have hlogH : Real.log (H : ℝ) + 1 ≤ (1 / ε + 1) * x ^ ε := by
      have h1 : Real.log (H : ℝ) ≤ Real.log x :=
        Real.log_le_log (by exact_mod_cast (by omega : 0 < H)) (by linarith only [hHQ_lt, hQx])
      have h2 := FouvryRadziwill.log_add_one_le_rpow hx_ge1 hε
      linarith only [h1, h2]
    have hpow_le : x ^ (4 * (k : ℝ) * ε) * (x ^ (2 * ε) * x ^ ε) ≤ x ^ ((4 * (k : ℝ) + 5) * ε) := by
      rw [← Real.rpow_add hx_pos, ← Real.rpow_add hx_pos]
      exact Real.rpow_le_rpow_of_exponent_le hx_ge1 (by linarith only [hε])
    have hC_pow : C_div ^ (4 * k) * C_div ^ 2 = C_div ^ (4 * k + 2) := (pow_add _ _ _).symm
    calc
      ∑ pair ∈ T2_diag, ‖compTripleWeight a β δ δ₁ δ₂ d d₁ r₁ k'₂ pair.1 *
          starRingEnd ℂ (compTripleWeight a β δ δ₁ δ₂ d d₁ r₁ k'₂ pair.2)‖ *
          ‖compKernelSum M Q a t δ δ₁ δ₂ d d₁ r₁ k'₂ pair.1 pair.2‖
        ≤ ∑ _pair ∈ T2_diag, (C_div ^ (4 * k) * x ^ (4 * (k : ℝ) * ε)) *
            (2 * Q / ((δ * δ₁ : ℕ) : ℝ)) := by
            refine Finset.sum_le_sum fun pair hpair => mul_le_mul
              (hwt_pair pair (Finset.mem_filter.mp hpair).1)
              (compKernelSum_trivial_bound hD h4096D3 a t hδ hδD hδ₁ hδ₁D pair.1 pair.2)
              (norm_nonneg _) (by positivity)
      _ = (T2_diag.card : ℝ) * ((C_div ^ (4 * k) * x ^ (4 * (k : ℝ) * ε)) *
            (2 * Q / ((δ * δ₁ : ℕ) : ℝ))) := by
            rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (32 * C_div ^ 2 * x ^ (2 * ε) * (H : ℝ) * N ^ 2 * ((1 / ε + 1) * x ^ ε)) *
            ((C_div ^ (4 * k) * x ^ (4 * (k : ℝ) * ε)) * (2 * Q / ((δ * δ₁ : ℕ) : ℝ))) := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            exact hcard_d.trans (mul_le_mul_of_nonneg_left hlogH (by positivity))
      _ = 64 * (C_div ^ (4 * k) * C_div ^ 2) * (1 / ε + 1) *
            (x ^ (4 * (k : ℝ) * ε) * (x ^ (2 * ε) * x ^ ε)) *
            (Q / ((δ * δ₁ : ℕ) : ℝ)) * (H : ℝ) * N ^ 2 := by ring
      _ ≤ 64 * C_div ^ (4 * k + 2) * (1 / ε + 1) * x ^ ((4 * (k : ℝ) + 5) * ε) *
            (Q / ((δ * δ₁ : ℕ) : ℝ)) * (H : ℝ) * N ^ 2 := by
            rw [hC_pow]
            gcongr
  set T_off_base := (FouvryRadziwill.validTriples N H d d₁ r₃ ×ˢ
      FouvryRadziwill.validTriples N H d d₁ r₃).filter (fun pair => diagDiff d₁ pair.1 pair.2 ≠ 0)
  have hT2off_sub : T2_off ⊆ T_off_base := by
    intro pair hpair
    obtain ⟨hmem, hne⟩ := Finset.mem_filter.mp hpair
    obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hmem
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
      ⟨compValidTriples_subset_validTriples N H δ δ₁ δ₂ d d₁ r₃ k'₂ hp1,
       compValidTriples_subset_validTriples N H δ δ₁ δ₂ d d₁ r₃ k'₂ hp2⟩, hne⟩
  have hcard_off : (T2_off.card : ℝ) ≤ 64 * (H : ℝ) ^ 2 * N ^ 4 := by
    have h1 : T2_off.card ≤
        (FouvryRadziwill.validTriples N H d d₁ r₃ ×ˢ
          FouvryRadziwill.validTriples N H d d₁ r₃).card :=
      (Finset.card_le_card hT2off_sub).trans (Finset.card_filter_le _ _)
    have h2 : ((FouvryRadziwill.validTriples N H d d₁ r₃ ×ˢ
        FouvryRadziwill.validTriples N H d d₁ r₃).card : ℝ) =
        ((FouvryRadziwill.validTriples N H d d₁ r₃).card : ℝ) ^ 2 := by
      rw [Finset.card_product, sq]; push_cast; ring
    have h3 := pow_le_pow_left₀ (Nat.cast_nonneg _)
      (FouvryRadziwill.validTriples_card_le hN_nn H d d₁ r₃) 2
    have h1R : (T2_off.card : ℝ) ≤
        ((FouvryRadziwill.validTriples N H d d₁ r₃ ×ˢ
          FouvryRadziwill.validTriples N H d d₁ r₃).card : ℝ) := by exact_mod_cast h1
    linarith only [h1R, h2, h3, show (8 * (H : ℝ) * N ^ 2) ^ 2 = 64 * (H : ℝ) ^ 2 * N ^ 4 by ring]
  have hoff_bd :
      ∑ pair ∈ T2_off, ‖compTripleWeight a β δ δ₁ δ₂ d d₁ r₁ k'₂ pair.1 *
        starRingEnd ℂ (compTripleWeight a β δ δ₁ δ₂ d d₁ r₁ k'₂ pair.2)‖ *
        ‖compKernelSum M Q a t δ δ₁ δ₂ d d₁ r₁ k'₂ pair.1 pair.2‖ ≤
      800 * D * C_div ^ (4 * k + 1) * (1 + (H : ℝ) * M / Q ^ 2) *
        x ^ ((4 * (k : ℝ) + 2) * ε) *
        (∑ pair ∈ T_off_base,
          (Nat.gcd (Nat.lcm pair.1.2.1 pair.2.2.1 * (diagDiff d₁ pair.1 pair.2).natAbs) k'₂ : ℝ)) +
      307200 * D * C_div ^ (4 * k + 2) * (1 / ε + 1) * (1 + (H : ℝ) * M / Q ^ 2) *
        x ^ ((4 * (k : ℝ) + 5) * ε) * (H : ℝ) ^ 2 * N ^ 5 * Real.sqrt Q := by
    have hstep1 :
        ∑ pair ∈ T2_off, ‖compTripleWeight a β δ δ₁ δ₂ d d₁ r₁ k'₂ pair.1 *
          starRingEnd ℂ (compTripleWeight a β δ δ₁ δ₂ d d₁ r₁ k'₂ pair.2)‖ *
          ‖compKernelSum M Q a t δ δ₁ δ₂ d d₁ r₁ k'₂ pair.1 pair.2‖ ≤
        ∑ pair ∈ T2_off,
          ((800 * D * C_div ^ (4 * k + 1) * (1 + (H : ℝ) * M / Q ^ 2) *
              x ^ ((4 * (k : ℝ) + 2) * ε)) *
            (Nat.gcd (Nat.lcm pair.1.2.1 pair.2.2.1 * (diagDiff d₁ pair.1 pair.2).natAbs) k'₂ : ℝ) +
          4800 * D * C_div ^ (4 * k + 2) * (1 / ε + 1) * (1 + (H : ℝ) * M / Q ^ 2) *
            x ^ ((4 * (k : ℝ) + 5) * ε) * N * Real.sqrt Q) := by
      have hC1 : C_div ^ (4 * k) * C_div = C_div ^ (4 * k + 1) := (pow_succ _ _).symm
      have hC2 : C_div ^ (4 * k) * C_div ^ 2 = C_div ^ (4 * k + 2) := (pow_add _ _ _).symm
      have hx2 : x ^ (4 * (k : ℝ) * ε) * x ^ (2 * ε) = x ^ ((4 * (k : ℝ) + 2) * ε) := by
        rw [← Real.rpow_add hx_pos]; congr 1; ring
      have hx5 : x ^ (4 * (k : ℝ) * ε) * x ^ (5 * ε) = x ^ ((4 * (k : ℝ) + 5) * ε) := by
        rw [← Real.rpow_add hx_pos]; congr 1; ring
      refine Finset.sum_le_sum fun pair hpair => ?_
      obtain ⟨hmem, _⟩ := Finset.mem_filter.mp hpair
      obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hmem
      have hm := mul_le_mul (hwt_pair pair hmem)
        (compKernelSum_offdiag_bound hN hNM hx_hi hQx hD hH hHQ ha_hi ht_lo ht_hi
          hδ hδD hδ₁ hδ₁D hδ₂ hs2 hd hd₁ hsm_d hk₂ hp1 hp2 hC_div hε hdiv (r₁ := r₁))
        (norm_nonneg _) (by positivity)
      refine hm.trans (le_of_eq ?_)
      calc
        C_div ^ (4 * k) * x ^ (4 * (k : ℝ) * ε) *
          (200 * D * (1 + (H : ℝ) * M / Q ^ 2) *
            (4 * C_div * x ^ (2 * ε) *
              (Nat.gcd (Nat.lcm pair.1.2.1 pair.2.2.1 * (diagDiff d₁ pair.1 pair.2).natAbs) k'₂ : ℝ) +
             24 * C_div ^ 2 * (1 / ε + 1) * x ^ (5 * ε) * N * Real.sqrt Q))
          = 800 * D * (C_div ^ (4 * k) * C_div) * (1 + (H : ℝ) * M / Q ^ 2) *
              (x ^ (4 * (k : ℝ) * ε) * x ^ (2 * ε)) *
              (Nat.gcd (Nat.lcm pair.1.2.1 pair.2.2.1 * (diagDiff d₁ pair.1 pair.2).natAbs) k'₂ : ℝ) +
            4800 * D * (C_div ^ (4 * k) * C_div ^ 2) * (1 / ε + 1) * (1 + (H : ℝ) * M / Q ^ 2) *
              (x ^ (4 * (k : ℝ) * ε) * x ^ (5 * ε)) * N * Real.sqrt Q := by ring
        _ = _ := by rw [hC1, hC2, hx2, hx5]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul] at hstep1
    have hsub_sum :
        ∑ pair ∈ T2_off,
          (Nat.gcd (Nat.lcm pair.1.2.1 pair.2.2.1 * (diagDiff d₁ pair.1 pair.2).natAbs) k'₂ : ℝ) ≤
        ∑ pair ∈ T_off_base,
          (Nat.gcd (Nat.lcm pair.1.2.1 pair.2.2.1 * (diagDiff d₁ pair.1 pair.2).natAbs) k'₂ : ℝ) :=
      Finset.sum_le_sum_of_subset_of_nonneg hT2off_sub fun _ _ _ => Nat.cast_nonneg _
    have hpart1 := mul_le_mul_of_nonneg_left hsub_sum
      (show 0 ≤ 800 * D * C_div ^ (4 * k + 1) * (1 + (H : ℝ) * M / Q ^ 2) *
        x ^ ((4 * (k : ℝ) + 2) * ε) by positivity)
    have hpart2 :
        (T2_off.card : ℝ) *
          (4800 * D * C_div ^ (4 * k + 2) * (1 / ε + 1) * (1 + (H : ℝ) * M / Q ^ 2) *
            x ^ ((4 * (k : ℝ) + 5) * ε) * N * Real.sqrt Q) ≤
        307200 * D * C_div ^ (4 * k + 2) * (1 / ε + 1) * (1 + (H : ℝ) * M / Q ^ 2) *
          x ^ ((4 * (k : ℝ) + 5) * ε) * (H : ℝ) ^ 2 * N ^ 5 * Real.sqrt Q := by
      have hm := mul_le_mul_of_nonneg_right hcard_off
        (show 0 ≤ 4800 * D * C_div ^ (4 * k + 2) * (1 / ε + 1) * (1 + (H : ℝ) * M / Q ^ 2) *
          x ^ ((4 * (k : ℝ) + 5) * ε) * N * Real.sqrt Q by positivity)
      exact hm.trans (le_of_eq (by ring))
    exact hstep1.trans (add_le_add hpart1 hpart2)
  have htot := hsplit.trans (add_le_add hdiag_bd hoff_bd)
  linarith only [htot]

private lemma outer_k2_cauchy_schwarz_bound
    {k : ℕ} {M N x Q D C_div ε : ℝ} {H δ δ₁ δ₂ d d₁ r₁ r₃ : ℕ}
    {a : ℤ} {t : ℝ} {c β : ℕ → ℂ}
    (hN : 2 ≤ N) (hNM : N ≤ M) (hx_hi : x ≤ 4 * M * N)
    (hQx : Q ≤ x) (hD : 1 ≤ D) (hDN : D < N)
    (hH : 1 ≤ H) (hHQ : 64 * D ^ (3 : ℕ) * (H : ℝ) * (2 * N) ^ 3 < Q)
    (ha_hi : (a.natAbs : ℝ) ≤ x / 12) (ht_lo : 1 / 2 ≤ t) (ht_hi : t ≤ 5 / 2)
    (hc : ∀ q : ℕ, ‖c q‖ ≤ 1)
    (hβ : ∀ n ∈ Finset.Ioc ⌊N⌋₊ ⌊2 * N⌋₊, ‖β n‖ ≤ ((n.divisors.card : ℝ) ^ k))
    (hδ : 1 ≤ δ) (hδD : δ ≤ ⌊D⌋₊) (hδ₁ : 1 ≤ δ₁) (hδ₁D : δ₁ ≤ ⌊D⌋₊)
    (hδ₂ : 1 ≤ δ₂) (hδ₂D : δ₂ ≤ ⌊D⌋₊) (hs2 : FouvryRadziwill.IsSmoothOver δ δ₂)
    (hd : 1 ≤ d) (hdD : d ≤ ⌊D⌋₊) (hd₁ : 1 ≤ d₁) (hsm_d : FouvryRadziwill.IsSmoothOver d d₁)
    (hC_div : 0 < C_div) (hε : 0 < ε)
    (hdiv : ∀ n : ℕ, 1 ≤ n → FouvryRadziwill.tau n ≤ C_div * (n : ℝ) ^ ε) :
    ‖∑ k'₂ ∈ compK2Set Q a δ δ₁ δ₂ d,
        (starRingEnd ℂ (c (δ * δ₂ * k'₂)) / (k'₂ : ℂ)) *
        ∑ k'₁ ∈ compK1Set Q a δ δ₁ δ₂ d d₁ r₁ k'₂,
          (c (δ * δ₁ * k'₁) / (k'₁ : ℂ)) *
          compInnerSum M a t β N H δ δ₁ δ₂ d d₁ r₁ r₃ k'₂ k'₁‖ ≤
      8000 * D ^ 2 * C_div ^ (2 * k + 1) * Real.sqrt (1 / ε + 1) *
        x ^ (((4 * (k : ℝ) + 5) * ε) / 2) *
        (1 + (H : ℝ) * M / Q ^ 2) ^ ((1 : ℝ) / 2) *
        (N * Real.sqrt (H : ℝ) + (H : ℝ) * N ^ ((5 : ℝ) / 2) / Q ^ ((1 : ℝ) / 4)) := by
  obtain ⟨h4096D3, h4096, h16HQ, _, h16N2, _⟩ := comp_regime_Q_bounds hN hD hH hHQ
  have hN_nn : 0 ≤ N := by linarith only [hN]
  have hM_nn : 0 ≤ M := by linarith only [hN, hNM]
  have hQ_pos : 0 < Q := by linarith only [h4096]
  have hx_ge1 : 1 ≤ x := by linarith only [h4096, hQx]
  have hx_pos : 0 < x := by linarith only [hx_ge1]
  have hδ_le : (δ : ℝ) ≤ D := (Nat.le_floor_iff (by linarith only [hD])).mp hδD
  have hδ1_le : (δ₁ : ℝ) ≤ D := (Nat.le_floor_iff (by linarith only [hD])).mp hδ₁D
  have hδ2_le : (δ₂ : ℝ) ≤ D := (Nat.le_floor_iff (by linarith only [hD])).mp hδ₂D
  have hs1D2 : ((δ * δ₁ : ℕ) : ℝ) ≤ D ^ 2 := by
    push_cast
    calc
      (δ : ℝ) * (δ₁ : ℝ) ≤ D * D :=
        mul_le_mul hδ_le hδ1_le (Nat.cast_nonneg _) (by linarith only [hD])
      _ = D ^ 2 := by ring
  have hs2D2 : ((δ * δ₂ : ℕ) : ℝ) ≤ D ^ 2 := by
    push_cast
    calc
      (δ : ℝ) * (δ₂ : ℝ) ≤ D * D :=
        mul_le_mul hδ_le hδ2_le (Nat.cast_nonneg _) (by linarith only [hD])
      _ = D ^ 2 := by ring
  obtain ⟨_, _, _, _, _, hcard_I1⟩ := div_range_bounds hD h4096D3 (Nat.mul_pos hδ hδ₁) hs1D2
  obtain ⟨hL2_pos, hL2R2, _, hR2_le, _, hcard_I2⟩ :=
    div_range_bounds hD h4096D3 (Nat.mul_pos hδ hδ₂) hs2D2
  set K2 := compK2Set Q a δ δ₁ δ₂ d
  let E : ℕ → ℝ := fun k'₂ =>
    ∑ k'₁ ∈ compK1Block Q δ δ₁ δ₂ d d₁ r₁ k'₂,
      ‖compInnerSum M a t β N H δ δ₁ δ₂ d d₁ r₁ r₃ k'₂ k'₁‖ ^ 2
  have hE_nn : ∀ k'₂, 0 ≤ E k'₂ := fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hk1_cs : ∀ k'₂ ∈ K2,
      ‖∑ k'₁ ∈ compK1Set Q a δ δ₁ δ₂ d d₁ r₁ k'₂,
          (c (δ * δ₁ * k'₁) / (k'₁ : ℂ)) *
          compInnerSum M a t β N H δ δ₁ δ₂ d d₁ r₁ r₃ k'₂ k'₁‖ ≤
        Real.sqrt (8 * ((δ * δ₁ : ℕ) : ℝ) / Q) * Real.sqrt (E k'₂) := by
    intro k'₂ _
    set P_k1 := compK1Set Q a δ δ₁ δ₂ d d₁ r₁ k'₂
    have hP_sub : P_k1 ⊆ compK1Block Q δ δ₁ δ₂ d d₁ r₁ k'₂ := by
      intro k'₁ hk'₁
      obtain ⟨hkI, _, _, _, hck12, hmod⟩ := Finset.mem_filter.mp hk'₁
      have hmod_nat : k'₁ ≡ r₁ [MOD δ * δ₁ * δ₂ * d * d₁] := by
        rw [← hmod]; exact (Nat.mod_modEq k'₁ (δ * δ₁ * δ₂ * d * d₁)).symm
      exact Finset.mem_filter.mpr ⟨hkI, Int.natCast_modEq_iff.mpr hmod_nat, hck12⟩
    have htri :
        ‖∑ k'₁ ∈ P_k1, (c (δ * δ₁ * k'₁) / (k'₁ : ℂ)) *
            compInnerSum M a t β N H δ δ₁ δ₂ d d₁ r₁ r₃ k'₂ k'₁‖ ≤
        ∑ k'₁ ∈ P_k1, ‖c (δ * δ₁ * k'₁) / (k'₁ : ℂ)‖ *
            ‖compInnerSum M a t β N H δ δ₁ δ₂ d d₁ r₁ r₃ k'₂ k'₁‖ :=
      (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ => le_of_eq (norm_mul _ _))
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq P_k1
      (fun k'₁ => ‖c (δ * δ₁ * k'₁) / (k'₁ : ℂ)‖)
      (fun k'₁ => ‖compInnerSum M a t β N H δ δ₁ δ₂ d d₁ r₁ r₃ k'₂ k'₁‖)
    have hwt_sum : ∑ k'₁ ∈ P_k1, ‖c (δ * δ₁ * k'₁) / (k'₁ : ℂ)‖ ^ 2 ≤
        8 * ((δ * δ₁ : ℕ) : ℝ) / Q := by
      have hs1_posR : (0 : ℝ) < ((δ * δ₁ : ℕ) : ℝ) := by
        exact_mod_cast Nat.mul_pos hδ hδ₁
      have hterm : ∀ k'₁ ∈ P_k1,
          ‖c (δ * δ₁ * k'₁) / (k'₁ : ℂ)‖ ^ 2 ≤ 4 * ((δ * δ₁ : ℕ) : ℝ) ^ 2 / Q ^ 2 := by
        intro k'₁ hk'₁
        have hq1_lo := (compSet_bounds (by linarith only [h4096]) (Finset.mem_filter.mp hk'₁).2.1).1
        have hk1_lo : Q / (2 * ((δ * δ₁ : ℕ) : ℝ)) < (k'₁ : ℝ) := by
          rw [div_lt_iff₀ (by positivity)]
          have hcast : ((δ * δ₁ * k'₁ : ℕ) : ℝ) = ((δ * δ₁ : ℕ) : ℝ) * (k'₁ : ℝ) := by
            push_cast; ring
          linarith only [hq1_lo, hcast]
        rw [norm_div, Complex.norm_natCast]
        have hdiv_le : ‖c (δ * δ₁ * k'₁)‖ / (k'₁ : ℝ) ≤ 2 * ((δ * δ₁ : ℕ) : ℝ) / Q := by
          calc
            ‖c (δ * δ₁ * k'₁)‖ / (k'₁ : ℝ) ≤ 1 / (Q / (2 * ((δ * δ₁ : ℕ) : ℝ))) :=
              div_le_div₀ (by norm_num) (hc _) (by positivity) hk1_lo.le
            _ = 2 * ((δ * δ₁ : ℕ) : ℝ) / Q := by field_simp [hQ_pos.ne', hs1_posR.ne']
        have hsq := pow_le_pow_left₀ (by positivity) hdiv_le 2
        linarith only [hsq,
          show (2 * ((δ * δ₁ : ℕ) : ℝ) / Q) ^ 2 = 4 * ((δ * δ₁ : ℕ) : ℝ) ^ 2 / Q ^ 2 by ring]
      have hcard_P : (P_k1.card : ℝ) ≤ 2 * Q / ((δ * δ₁ : ℕ) : ℝ) :=
        (by exact_mod_cast Finset.card_filter_le _ _ :
          (P_k1.card : ℝ) ≤ ((Finset.Icc (⌊Q⌋₊ / (δ * δ₁)) (⌊2 * Q⌋₊ / (δ * δ₁))).card : ℝ)).trans
          hcard_I1
      calc
        ∑ k'₁ ∈ P_k1, ‖c (δ * δ₁ * k'₁) / (k'₁ : ℂ)‖ ^ 2
          ≤ ∑ _k'₁ ∈ P_k1, (4 * ((δ * δ₁ : ℕ) : ℝ) ^ 2 / Q ^ 2) := Finset.sum_le_sum hterm
        _ = (P_k1.card : ℝ) * (4 * ((δ * δ₁ : ℕ) : ℝ) ^ 2 / Q ^ 2) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (2 * Q / ((δ * δ₁ : ℕ) : ℝ)) * (4 * ((δ * δ₁ : ℕ) : ℝ) ^ 2 / Q ^ 2) :=
            mul_le_mul_of_nonneg_right hcard_P (by positivity)
        _ = 8 * ((δ * δ₁ : ℕ) : ℝ) / Q := by field_simp [hQ_pos.ne', hs1_posR.ne']; ring
    have hS_mono :
        ∑ k'₁ ∈ P_k1, ‖compInnerSum M a t β N H δ δ₁ δ₂ d d₁ r₁ r₃ k'₂ k'₁‖ ^ 2 ≤ E k'₂ :=
      Finset.sum_le_sum_of_subset_of_nonneg hP_sub fun _ _ _ => sq_nonneg _
    have hprod_le :
        (∑ k'₁ ∈ P_k1, ‖c (δ * δ₁ * k'₁) / (k'₁ : ℂ)‖ *
          ‖compInnerSum M a t β N H δ δ₁ δ₂ d d₁ r₁ r₃ k'₂ k'₁‖) ^ 2 ≤
        (8 * ((δ * δ₁ : ℕ) : ℝ) / Q) * E k'₂ :=
      hcs.trans (mul_le_mul hwt_sum hS_mono (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity))
    have hnn1 : 0 ≤ ∑ k'₁ ∈ P_k1, ‖c (δ * δ₁ * k'₁) / (k'₁ : ℂ)‖ *
        ‖compInnerSum M a t β N H δ δ₁ δ₂ d d₁ r₁ r₃ k'₂ k'₁‖ :=
      Finset.sum_nonneg fun _ _ => by positivity
    have hnn2 : 0 ≤ Real.sqrt (8 * ((δ * δ₁ : ℕ) : ℝ) / Q) * Real.sqrt (E k'₂) := by positivity
    have hsq_rhs : (Real.sqrt (8 * ((δ * δ₁ : ℕ) : ℝ) / Q) * Real.sqrt (E k'₂)) ^ 2 =
        (8 * ((δ * δ₁ : ℕ) : ℝ) / Q) * E k'₂ := by
      rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (hE_nn k'₂)]
    exact htri.trans (by nlinarith only [hprod_le, hsq_rhs, hnn1, hnn2])
  have hsum_inv_k2 : ∑ k'₂ ∈ K2, (1 / (k'₂ : ℝ)) ≤ 4 := by
    have hs2_posR : (0 : ℝ) < ((δ * δ₂ : ℕ) : ℝ) := by
      exact_mod_cast Nat.mul_pos hδ hδ₂
    have hterm : ∀ k'₂ ∈ K2, 1 / (k'₂ : ℝ) ≤ 2 * ((δ * δ₂ : ℕ) : ℝ) / Q := by
      intro k'₂ hk'₂
      have hq2_lo := (compSet_bounds (by linarith only [h4096]) (Finset.mem_filter.mp hk'₂).2.1).1
      have hk2_lo : Q / (2 * ((δ * δ₂ : ℕ) : ℝ)) < (k'₂ : ℝ) := by
        rw [div_lt_iff₀ (by positivity)]
        have hcast : ((δ * δ₂ * k'₂ : ℕ) : ℝ) = ((δ * δ₂ : ℕ) : ℝ) * (k'₂ : ℝ) := by
          push_cast; ring
        linarith only [hq2_lo, hcast]
      calc
        1 / (k'₂ : ℝ) ≤ 1 / (Q / (2 * ((δ * δ₂ : ℕ) : ℝ))) :=
          div_le_div_of_nonneg_left (by norm_num) (by positivity) hk2_lo.le
        _ = 2 * ((δ * δ₂ : ℕ) : ℝ) / Q := by field_simp [hQ_pos.ne', hs2_posR.ne']
    have hcard_K2 : (K2.card : ℝ) ≤ 2 * Q / ((δ * δ₂ : ℕ) : ℝ) :=
      (by exact_mod_cast Finset.card_filter_le _ _ :
        (K2.card : ℝ) ≤ ((Finset.Icc (⌊Q⌋₊ / (δ * δ₂)) (⌊2 * Q⌋₊ / (δ * δ₂))).card : ℝ)).trans
        hcard_I2
    calc
      ∑ k'₂ ∈ K2, (1 / (k'₂ : ℝ)) ≤ ∑ _k'₂ ∈ K2, (2 * ((δ * δ₂ : ℕ) : ℝ) / Q) :=
        Finset.sum_le_sum hterm
      _ = (K2.card : ℝ) * (2 * ((δ * δ₂ : ℕ) : ℝ) / Q) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (2 * Q / ((δ * δ₂ : ℕ) : ℝ)) * (2 * ((δ * δ₂ : ℕ) : ℝ) / Q) :=
          mul_le_mul_of_nonneg_right hcard_K2 (by positivity)
      _ = 4 := by field_simp [hQ_pos.ne', hs2_posR.ne']; ring
  have hk2_cs_step :
      ‖∑ k'₂ ∈ K2, (starRingEnd ℂ (c (δ * δ₂ * k'₂)) / (k'₂ : ℂ)) *
          ∑ k'₁ ∈ compK1Set Q a δ δ₁ δ₂ d d₁ r₁ k'₂,
            (c (δ * δ₁ * k'₁) / (k'₁ : ℂ)) *
            compInnerSum M a t β N H δ δ₁ δ₂ d d₁ r₁ r₃ k'₂ k'₁‖ ≤
      2 * Real.sqrt ((8 * ((δ * δ₁ : ℕ) : ℝ) / Q) * ∑ k'₂ ∈ K2, E k'₂ / (k'₂ : ℝ)) := by
    have htri :
        ‖∑ k'₂ ∈ K2, (starRingEnd ℂ (c (δ * δ₂ * k'₂)) / (k'₂ : ℂ)) *
            ∑ k'₁ ∈ compK1Set Q a δ δ₁ δ₂ d d₁ r₁ k'₂,
              (c (δ * δ₁ * k'₁) / (k'₁ : ℂ)) *
              compInnerSum M a t β N H δ δ₁ δ₂ d d₁ r₁ r₃ k'₂ k'₁‖ ≤
        Real.sqrt (8 * ((δ * δ₁ : ℕ) : ℝ) / Q) *
          ∑ k'₂ ∈ K2, (1 / Real.sqrt (k'₂ : ℝ)) * Real.sqrt (E k'₂ / (k'₂ : ℝ)) := by
      have h1 :
          ‖∑ k'₂ ∈ K2, (starRingEnd ℂ (c (δ * δ₂ * k'₂)) / (k'₂ : ℂ)) *
              ∑ k'₁ ∈ compK1Set Q a δ δ₁ δ₂ d d₁ r₁ k'₂,
                (c (δ * δ₁ * k'₁) / (k'₁ : ℂ)) *
                compInnerSum M a t β N H δ δ₁ δ₂ d d₁ r₁ r₃ k'₂ k'₁‖ ≤
          ∑ k'₂ ∈ K2, (1 / (k'₂ : ℝ)) *
              (Real.sqrt (8 * ((δ * δ₁ : ℕ) : ℝ) / Q) * Real.sqrt (E k'₂)) := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k'₂ hk'₂ => ?_)
        rw [norm_mul, norm_div, Complex.norm_conj, Complex.norm_natCast]
        have hwt : ‖c (δ * δ₂ * k'₂)‖ / (k'₂ : ℝ) ≤ 1 / (k'₂ : ℝ) :=
          div_le_div_of_nonneg_right (hc _) (Nat.cast_nonneg _)
        exact mul_le_mul hwt (hk1_cs k'₂ hk'₂) (norm_nonneg _) (by positivity)
      refine h1.trans (le_of_eq ?_)
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k'₂ hk'₂ => ?_
      have hk2_pos : (0 : ℝ) < (k'₂ : ℝ) := by
        have hq2_pos : 1 ≤ δ * δ₂ * k'₂ := (Finset.mem_filter.mp (Finset.mem_filter.mp hk'₂).2.1).2.1
        have : 1 ≤ k'₂ := by by_contra h0; push Not at h0; interval_cases k'₂; simp at hq2_pos
        positivity
      rw [Real.sqrt_div (hE_nn k'₂)]
      have hsne : Real.sqrt (k'₂ : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hk2_pos).ne'
      field_simp [hk2_pos.ne', hsne]
      rw [Real.sq_sqrt hk2_pos.le]
      ring
    have hcs2 := Finset.sum_mul_sq_le_sq_mul_sq K2
      (fun k'₂ => 1 / Real.sqrt (k'₂ : ℝ)) (fun k'₂ => Real.sqrt (E k'₂ / (k'₂ : ℝ)))
    have hf_sq : ∑ k'₂ ∈ K2, (1 / Real.sqrt (k'₂ : ℝ)) ^ 2 ≤ 4 := by
      have heq : ∑ k'₂ ∈ K2, (1 / Real.sqrt (k'₂ : ℝ)) ^ 2 = ∑ k'₂ ∈ K2, (1 / (k'₂ : ℝ)) := by
        refine Finset.sum_congr rfl fun k'₂ _ => ?_
        rw [div_pow, one_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
      rw [heq]; exact hsum_inv_k2
    have hg_sq : ∑ k'₂ ∈ K2, (Real.sqrt (E k'₂ / (k'₂ : ℝ))) ^ 2 =
        ∑ k'₂ ∈ K2, E k'₂ / (k'₂ : ℝ) := by
      refine Finset.sum_congr rfl fun k'₂ _ => Real.sq_sqrt (by positivity)
    rw [hg_sq] at hcs2
    have hprod2 :
        (∑ k'₂ ∈ K2, (1 / Real.sqrt (k'₂ : ℝ)) * Real.sqrt (E k'₂ / (k'₂ : ℝ))) ^ 2 ≤
        4 * ∑ k'₂ ∈ K2, E k'₂ / (k'₂ : ℝ) :=
      hcs2.trans (mul_le_mul_of_nonneg_right hf_sq (Finset.sum_nonneg fun _ _ => by positivity))
    have hnnA : 0 ≤ ∑ k'₂ ∈ K2, (1 / Real.sqrt (k'₂ : ℝ)) * Real.sqrt (E k'₂ / (k'₂ : ℝ)) :=
      Finset.sum_nonneg fun _ _ => by positivity
    have hnnB : 0 ≤ 2 * Real.sqrt (∑ k'₂ ∈ K2, E k'₂ / (k'₂ : ℝ)) := by positivity
    have hsqB : (2 * Real.sqrt (∑ k'₂ ∈ K2, E k'₂ / (k'₂ : ℝ))) ^ 2 =
        4 * ∑ k'₂ ∈ K2, E k'₂ / (k'₂ : ℝ) := by
      rw [mul_pow, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => by positivity)]; ring
    have hle2 :
        ∑ k'₂ ∈ K2, (1 / Real.sqrt (k'₂ : ℝ)) * Real.sqrt (E k'₂ / (k'₂ : ℝ)) ≤
        2 * Real.sqrt (∑ k'₂ ∈ K2, E k'₂ / (k'₂ : ℝ)) := by
      nlinarith only [hprod2, hsqB, hnnA, hnnB]
    calc
      ‖∑ k'₂ ∈ K2, (starRingEnd ℂ (c (δ * δ₂ * k'₂)) / (k'₂ : ℂ)) *
          ∑ k'₁ ∈ compK1Set Q a δ δ₁ δ₂ d d₁ r₁ k'₂,
            (c (δ * δ₁ * k'₁) / (k'₁ : ℂ)) *
            compInnerSum M a t β N H δ δ₁ δ₂ d d₁ r₁ r₃ k'₂ k'₁‖
        ≤ Real.sqrt (8 * ((δ * δ₁ : ℕ) : ℝ) / Q) *
            (2 * Real.sqrt (∑ k'₂ ∈ K2, E k'₂ / (k'₂ : ℝ))) :=
          htri.trans (mul_le_mul_of_nonneg_left hle2 (Real.sqrt_nonneg _))
      _ = 2 * (Real.sqrt (8 * ((δ * δ₁ : ℕ) : ℝ) / Q) *
            Real.sqrt (∑ k'₂ ∈ K2, E k'₂ / (k'₂ : ℝ))) := by ring
      _ = 2 * Real.sqrt ((8 * ((δ * δ₁ : ℕ) : ℝ) / Q) * ∑ k'₂ ∈ K2, E k'₂ / (k'₂ : ℝ)) := by
          rw [← Real.sqrt_mul (by positivity)]
  set T_off_base := (FouvryRadziwill.validTriples N H d d₁ r₃ ×ˢ
      FouvryRadziwill.validTriples N H d d₁ r₃).filter (fun pair => diagDiff d₁ pair.1 pair.2 ≠ 0)
  have hgcd_avg :
      ∑ pair ∈ T_off_base, ∑ k'₂ ∈ K2,
        (Nat.gcd (Nat.lcm pair.1.2.1 pair.2.2.1 * (diagDiff d₁ pair.1 pair.2).natAbs) k'₂ : ℝ) /
          (k'₂ : ℝ) ≤
      128 * C_div * (1 / ε + 1) * x ^ (3 * ε) * (H : ℝ) ^ 2 * N ^ 4 := by
    have hK2_sub : K2 ⊆ Finset.Icc 1 (⌊2 * Q⌋₊ / (δ * δ₂)) := by
      intro k'₂ hk'₂
      have hI := Finset.mem_Icc.mp (Finset.mem_filter.mp hk'₂).1
      exact Finset.mem_Icc.mpr ⟨hL2_pos.trans hI.1, hI.2⟩
    have hR2_pos : 1 ≤ ⌊2 * Q⌋₊ / (δ * δ₂) := hL2_pos.trans hL2R2
    have hlogR2 : Real.log ((⌊2 * Q⌋₊ / (δ * δ₂) : ℕ) : ℝ) + 1 ≤ 2 * (1 / ε + 1) * x ^ ε := by
      have hR2_x2 : ((⌊2 * Q⌋₊ / (δ * δ₂) : ℕ) : ℝ) ≤ x ^ 2 := by
        have hs2_ge1 : (1 : ℝ) ≤ ((δ * δ₂ : ℕ) : ℝ) := by exact_mod_cast Nat.mul_pos hδ hδ₂
        have h1 : ((⌊2 * Q⌋₊ / (δ * δ₂) : ℕ) : ℝ) ≤ 2 * Q :=
          hR2_le.trans (div_le_self (by positivity) hs2_ge1)
        have h2 : 2 * x ≤ x ^ 2 := by nlinarith only [h4096, hQx]
        linarith only [h1, hQx, h2]
      have h1 : Real.log ((⌊2 * Q⌋₊ / (δ * δ₂) : ℕ) : ℝ) ≤ Real.log (x ^ 2) :=
        Real.log_le_log (by exact_mod_cast hR2_pos) hR2_x2
      rw [Real.log_pow] at h1
      push_cast at h1
      have h2 := FouvryRadziwill.log_add_one_le_rpow hx_ge1 hε
      linarith only [h1, h2]
    have hpair_bd : ∀ pair ∈ T_off_base,
        ∑ k'₂ ∈ K2,
          (Nat.gcd (Nat.lcm pair.1.2.1 pair.2.2.1 * (diagDiff d₁ pair.1 pair.2).natAbs) k'₂ : ℝ) /
            (k'₂ : ℝ) ≤
        2 * C_div * (1 / ε + 1) * x ^ (3 * ε) := by
      intro pair hpair
      obtain ⟨hprod, hne⟩ := Finset.mem_filter.mp hpair
      obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hprod
      obtain ⟨_, hnu1_lo, hnu1_hi, _, _, _, _, _, _, _⟩ := FouvryRadziwill.validTriples_mem_props hp1
      obtain ⟨_, hnu1'_lo, hnu1'_hi, _, _, _, _, _, _, _⟩ := FouvryRadziwill.validTriples_mem_props hp2
      set M_p : ℕ := Nat.lcm pair.1.2.1 pair.2.2.1 * (diagDiff d₁ pair.1 pair.2).natAbs
      have hL_pos : 1 ≤ Nat.lcm pair.1.2.1 pair.2.2.1 :=
        Nat.pos_of_ne_zero (Nat.lcm_ne_zero (by omega) (by omega))
      have hM_pos : 1 ≤ M_p := Nat.mul_pos hL_pos (Int.natAbs_pos.mpr hne)
      have hL_le : (Nat.lcm pair.1.2.1 pair.2.2.1 : ℝ) ≤ 4 * N ^ 2 := by
        have h1 : Nat.lcm pair.1.2.1 pair.2.2.1 ≤ pair.1.2.1 * pair.2.2.1 :=
          Nat.le_of_dvd (Nat.mul_pos hnu1_lo hnu1'_lo)
            (Nat.lcm_dvd (dvd_mul_right _ _) (dvd_mul_left _ _))
        have h2 : Nat.lcm pair.1.2.1 pair.2.2.1 ≤ ⌊2 * N⌋₊ * ⌊2 * N⌋₊ :=
          h1.trans (Nat.mul_le_mul hnu1_hi hnu1'_hi)
        have hfl : (⌊2 * N⌋₊ : ℝ) ≤ 2 * N := Nat.floor_le (by linarith only [hN_nn])
        have h3 : (Nat.lcm pair.1.2.1 pair.2.2.1 : ℝ) ≤ (⌊2 * N⌋₊ : ℝ) * (⌊2 * N⌋₊ : ℝ) := by
          exact_mod_cast h2
        calc
          (Nat.lcm pair.1.2.1 pair.2.2.1 : ℝ) ≤ (⌊2 * N⌋₊ : ℝ) * (⌊2 * N⌋₊ : ℝ) := h3
          _ ≤ (2 * N) * (2 * N) := mul_le_mul hfl hfl (Nat.cast_nonneg _) (by linarith only [hN_nn])
          _ = 4 * N ^ 2 := by ring
      have hM_le_x2 : (M_p : ℝ) ≤ x ^ 2 := by
        have hdiff := diagDiff_natAbs_le hN hd hp1 hp2
        have h1 : (M_p : ℝ) = (Nat.lcm pair.1.2.1 pair.2.2.1 : ℝ) *
            ((diagDiff d₁ pair.1 pair.2).natAbs : ℝ) := by dsimp [M_p]; push_cast; ring
        rw [h1]
        have hmul := mul_le_mul hL_le hdiff (Nat.cast_nonneg _) (by positivity)
        have h4N2 : 4 * N ^ 2 ≤ Q := by linarith only [h16N2, sq_nonneg N]
        have h2H : 2 * (H : ℝ) * (2 * N) ^ 3 ≤ Q := by
          have : 0 ≤ (H : ℝ) * (2 * N) ^ 3 := by positivity
          linarith only [h16HQ, this]
        calc
          (Nat.lcm pair.1.2.1 pair.2.2.1 : ℝ) * ((diagDiff d₁ pair.1 pair.2).natAbs : ℝ)
            ≤ (4 * N ^ 2) * (2 * (H : ℝ) * (2 * N) ^ 3) := hmul
          _ ≤ Q * Q := mul_le_mul h4N2 h2H (by positivity) hQ_pos.le
          _ ≤ x * x := mul_le_mul hQx hQx hQ_pos.le hx_pos.le
          _ = x ^ 2 := by ring
      have htauM : FouvryRadziwill.tau M_p ≤ C_div * x ^ (2 * ε) := by
        have h1 : FouvryRadziwill.tau M_p ≤ C_div * (x ^ 2) ^ ε :=
          (hdiv M_p hM_pos).trans (mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow (Nat.cast_nonneg _) hM_le_x2 hε.le) hC_div.le)
        have h2 : (x ^ 2) ^ ε = x ^ (2 * ε) := by
          rw [← Real.rpow_natCast x 2, ← Real.rpow_mul hx_pos.le]; congr 1
        rwa [h2] at h1
      have hmono :
          ∑ k'₂ ∈ K2, (Nat.gcd M_p k'₂ : ℝ) / (k'₂ : ℝ) ≤
          ∑ n ∈ Finset.Icc 1 (⌊2 * Q⌋₊ / (δ * δ₂)), (Nat.gcd M_p n : ℝ) / (n : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg hK2_sub fun _ _ _ => by positivity
      have hpow3 : x ^ (2 * ε) * x ^ ε = x ^ (3 * ε) := by
        rw [← Real.rpow_add hx_pos]; congr 1; ring
      calc
        ∑ k'₂ ∈ K2, (Nat.gcd M_p k'₂ : ℝ) / (k'₂ : ℝ)
          ≤ FouvryRadziwill.tau M_p * (Real.log ((⌊2 * Q⌋₊ / (δ * δ₂) : ℕ) : ℝ) + 1) :=
            hmono.trans (sum_gcd_div_le hM_pos hR2_pos)
        _ ≤ (C_div * x ^ (2 * ε)) * (2 * (1 / ε + 1) * x ^ ε) :=
            mul_le_mul htauM hlogR2 (by positivity) (by positivity)
        _ = 2 * C_div * (1 / ε + 1) * (x ^ (2 * ε) * x ^ ε) := by ring
        _ = 2 * C_div * (1 / ε + 1) * x ^ (3 * ε) := by rw [hpow3]
    have hcard_base : (T_off_base.card : ℝ) ≤ 64 * (H : ℝ) ^ 2 * N ^ 4 := by
      have h1 : T_off_base.card ≤
          (FouvryRadziwill.validTriples N H d d₁ r₃ ×ˢ
            FouvryRadziwill.validTriples N H d d₁ r₃).card := Finset.card_filter_le _ _
      have h2 : ((FouvryRadziwill.validTriples N H d d₁ r₃ ×ˢ
          FouvryRadziwill.validTriples N H d d₁ r₃).card : ℝ) =
          ((FouvryRadziwill.validTriples N H d d₁ r₃).card : ℝ) ^ 2 := by
        rw [Finset.card_product, sq]; push_cast; ring
      have h3 := pow_le_pow_left₀ (Nat.cast_nonneg _)
        (FouvryRadziwill.validTriples_card_le hN_nn H d d₁ r₃) 2
      have h1R : (T_off_base.card : ℝ) ≤
          ((FouvryRadziwill.validTriples N H d d₁ r₃ ×ˢ
            FouvryRadziwill.validTriples N H d d₁ r₃).card : ℝ) := by exact_mod_cast h1
      linarith only [h1R, h2, h3, show (8 * (H : ℝ) * N ^ 2) ^ 2 = 64 * (H : ℝ) ^ 2 * N ^ 4 by ring]
    calc
      ∑ pair ∈ T_off_base, ∑ k'₂ ∈ K2,
          (Nat.gcd (Nat.lcm pair.1.2.1 pair.2.2.1 * (diagDiff d₁ pair.1 pair.2).natAbs) k'₂ : ℝ) /
            (k'₂ : ℝ)
        ≤ ∑ _pair ∈ T_off_base, (2 * C_div * (1 / ε + 1) * x ^ (3 * ε)) :=
          Finset.sum_le_sum hpair_bd
      _ = (T_off_base.card : ℝ) * (2 * C_div * (1 / ε + 1) * x ^ (3 * ε)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (64 * (H : ℝ) ^ 2 * N ^ 4) * (2 * C_div * (1 / ε + 1) * x ^ (3 * ε)) :=
          mul_le_mul_of_nonneg_right hcard_base (by positivity)
      _ = 128 * C_div * (1 / ε + 1) * x ^ (3 * ε) * (H : ℝ) ^ 2 * N ^ 4 := by ring
  have hE_sum_bd :
      ∑ k'₂ ∈ K2, E k'₂ / (k'₂ : ℝ) ≤
      256 * C_div ^ (4 * k + 2) * (1 / ε + 1) * x ^ ((4 * (k : ℝ) + 5) * ε) *
        (Q / ((δ * δ₁ : ℕ) : ℝ)) * (H : ℝ) * N ^ 2 +
      1331200 * D * C_div ^ (4 * k + 2) * (1 / ε + 1) * (1 + (H : ℝ) * M / Q ^ 2) *
        x ^ ((4 * (k : ℝ) + 5) * ε) * (H : ℝ) ^ 2 * N ^ 5 * Real.sqrt Q := by
    set A_diag : ℝ := 64 * C_div ^ (4 * k + 2) * (1 / ε + 1) * x ^ ((4 * (k : ℝ) + 5) * ε) *
      (Q / ((δ * δ₁ : ℕ) : ℝ)) * (H : ℝ) * N ^ 2
    set B_off1 : ℝ := 800 * D * C_div ^ (4 * k + 1) * (1 + (H : ℝ) * M / Q ^ 2) *
      x ^ ((4 * (k : ℝ) + 2) * ε)
    set C_off2 : ℝ := 307200 * D * C_div ^ (4 * k + 2) * (1 / ε + 1) * (1 + (H : ℝ) * M / Q ^ 2) *
      x ^ ((4 * (k : ℝ) + 5) * ε) * (H : ℝ) ^ 2 * N ^ 5 * Real.sqrt Q
    have hterm_div : ∀ k'₂ ∈ K2,
        E k'₂ / (k'₂ : ℝ) ≤
        A_diag * (1 / (k'₂ : ℝ)) +
        B_off1 * (∑ pair ∈ T_off_base,
          (Nat.gcd (Nat.lcm pair.1.2.1 pair.2.2.1 * (diagDiff d₁ pair.1 pair.2).natAbs) k'₂ : ℝ) /
            (k'₂ : ℝ)) +
        C_off2 * (1 / (k'₂ : ℝ)) := by
      intro k'₂ hk'₂
      have hE := inner_k1_sq_energy_bound hN hNM hx_hi hQx hD hDN hH hHQ ha_hi ht_lo ht_hi hβ
        hδ hδD hδ₁ hδ₁D hδ₂ hs2 hd hdD hd₁ hsm_d hk'₂ hC_div hε hdiv (r₁ := r₁) (r₃ := r₃)
      have hdiv_le := div_le_div_of_nonneg_right hE (Nat.cast_nonneg k'₂)
      refine hdiv_le.trans (le_of_eq ?_)
      rw [add_div, add_div, ← Finset.sum_div]
      dsimp only [A_diag, B_off1, C_off2, T_off_base]
      ring
    have hsum_step :
        ∑ k'₂ ∈ K2, E k'₂ / (k'₂ : ℝ) ≤
        A_diag * (∑ k'₂ ∈ K2, (1 / (k'₂ : ℝ))) +
        B_off1 * (∑ pair ∈ T_off_base, ∑ k'₂ ∈ K2,
          (Nat.gcd (Nat.lcm pair.1.2.1 pair.2.2.1 * (diagDiff d₁ pair.1 pair.2).natAbs) k'₂ : ℝ) /
            (k'₂ : ℝ)) +
        C_off2 * (∑ k'₂ ∈ K2, (1 / (k'₂ : ℝ))) := by
      refine (Finset.sum_le_sum hterm_div).trans (le_of_eq ?_)
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
        ← Finset.mul_sum, Finset.sum_comm]
    have hA_le : A_diag * (∑ k'₂ ∈ K2, (1 / (k'₂ : ℝ))) ≤ 4 * A_diag := by
      have hm := mul_le_mul_of_nonneg_left hsum_inv_k2 (show 0 ≤ A_diag by positivity)
      linarith only [hm]
    have hC_le : C_off2 * (∑ k'₂ ∈ K2, (1 / (k'₂ : ℝ))) ≤ 4 * C_off2 := by
      have hm := mul_le_mul_of_nonneg_left hsum_inv_k2 (show 0 ≤ C_off2 by positivity)
      linarith only [hm]
    have hB_le :
        B_off1 * (∑ pair ∈ T_off_base, ∑ k'₂ ∈ K2,
          (Nat.gcd (Nat.lcm pair.1.2.1 pair.2.2.1 * (diagDiff d₁ pair.1 pair.2).natAbs) k'₂ : ℝ) /
            (k'₂ : ℝ)) ≤
        102400 * D * C_div ^ (4 * k + 2) * (1 / ε + 1) * (1 + (H : ℝ) * M / Q ^ 2) *
          x ^ ((4 * (k : ℝ) + 5) * ε) * (H : ℝ) ^ 2 * N ^ 5 * Real.sqrt Q := by
      have hm := mul_le_mul_of_nonneg_left hgcd_avg (show 0 ≤ B_off1 by positivity)
      have hCeq : C_div ^ (4 * k + 1) * C_div = C_div ^ (4 * k + 2) := (pow_succ _ _).symm
      have hxeq : x ^ ((4 * (k : ℝ) + 2) * ε) * x ^ (3 * ε) = x ^ ((4 * (k : ℝ) + 5) * ε) := by
        rw [← Real.rpow_add hx_pos]; congr 1; ring
      have hN4_le : N ^ 4 ≤ N ^ 5 * Real.sqrt Q := by
        have hsqrtQ : 1 ≤ Real.sqrt Q := by
          rw [Real.le_sqrt (by norm_num) hQ_pos.le]; norm_num; linarith only [h4096]
        have h1 : N ^ 4 ≤ N ^ 5 := by
          have : N ^ 5 = N ^ 4 * N := by ring
          nlinarith only [this, hN, pow_nonneg hN_nn 4]
        exact h1.trans (le_mul_of_one_le_right (pow_nonneg hN_nn 5) hsqrtQ)
      calc
        B_off1 * _ ≤ B_off1 * (128 * C_div * (1 / ε + 1) * x ^ (3 * ε) * (H : ℝ) ^ 2 * N ^ 4) := hm
        _ = 102400 * D * (C_div ^ (4 * k + 1) * C_div) * (1 / ε + 1) *
              (1 + (H : ℝ) * M / Q ^ 2) *
              (x ^ ((4 * (k : ℝ) + 2) * ε) * x ^ (3 * ε)) * (H : ℝ) ^ 2 * N ^ 4 := by
            dsimp only [B_off1]; ring
        _ = 102400 * D * C_div ^ (4 * k + 2) * (1 / ε + 1) * (1 + (H : ℝ) * M / Q ^ 2) *
              x ^ ((4 * (k : ℝ) + 5) * ε) * (H : ℝ) ^ 2 * N ^ 4 := by rw [hCeq, hxeq]
        _ ≤ 102400 * D * C_div ^ (4 * k + 2) * (1 / ε + 1) * (1 + (H : ℝ) * M / Q ^ 2) *
              x ^ ((4 * (k : ℝ) + 5) * ε) * (H : ℝ) ^ 2 * (N ^ 5 * Real.sqrt Q) :=
            mul_le_mul_of_nonneg_left hN4_le (by positivity)
        _ = 102400 * D * C_div ^ (4 * k + 2) * (1 / ε + 1) * (1 + (H : ℝ) * M / Q ^ 2) *
              x ^ ((4 * (k : ℝ) + 5) * ε) * (H : ℝ) ^ 2 * N ^ 5 * Real.sqrt Q := by ring
    have h4A : 4 * A_diag = 256 * C_div ^ (4 * k + 2) * (1 / ε + 1) *
        x ^ ((4 * (k : ℝ) + 5) * ε) * (Q / ((δ * δ₁ : ℕ) : ℝ)) * (H : ℝ) * N ^ 2 := by
      dsimp only [A_diag]; ring
    have h4C : 4 * C_off2 = 1228800 * D * C_div ^ (4 * k + 2) * (1 / ε + 1) *
        (1 + (H : ℝ) * M / Q ^ 2) * x ^ ((4 * (k : ℝ) + 5) * ε) * (H : ℝ) ^ 2 * N ^ 5 *
        Real.sqrt Q := by
      dsimp only [C_off2]; ring
    linarith only [hsum_step, hA_le, hB_le, hC_le, h4A, h4C]
  have h1_le_fac : (1 : ℝ) ≤ 1 + (H : ℝ) * M / Q ^ 2 := by
    have : 0 ≤ (H : ℝ) * M / Q ^ 2 := by
      have : 0 ≤ M := by linarith only [hN, hNM]
      positivity
    linarith only [this]
  have hD4_ge1 : (1 : ℝ) ≤ D ^ 4 := one_le_pow₀ hD
  have hD3_le_D4 : D ^ 3 ≤ D ^ 4 := by
    have : D ^ 4 = D ^ 3 * D := by ring
    nlinarith only [this, hD, pow_nonneg (by linarith only [hD] : (0 : ℝ) ≤ D) 3]
  have hcomb :
      (8 * ((δ * δ₁ : ℕ) : ℝ) / Q) * ∑ k'₂ ∈ K2, E k'₂ / (k'₂ : ℝ) ≤
      16000000 * D ^ 4 * C_div ^ (4 * k + 2) * (1 / ε + 1) * x ^ ((4 * (k : ℝ) + 5) * ε) *
        (1 + (H : ℝ) * M / Q ^ 2) *
        (N ^ 2 * (H : ℝ) + (H : ℝ) ^ 2 * N ^ 5 / Real.sqrt Q) := by
    have hs1_ne : ((δ * δ₁ : ℕ) : ℝ) ≠ 0 := by
      have : 0 < δ * δ₁ := Nat.mul_pos hδ hδ₁; positivity
    have hdiag_mul :
        (8 * ((δ * δ₁ : ℕ) : ℝ) / Q) *
          (256 * C_div ^ (4 * k + 2) * (1 / ε + 1) * x ^ ((4 * (k : ℝ) + 5) * ε) *
            (Q / ((δ * δ₁ : ℕ) : ℝ)) * (H : ℝ) * N ^ 2) ≤
        16000000 * D ^ 4 * C_div ^ (4 * k + 2) * (1 / ε + 1) * x ^ ((4 * (k : ℝ) + 5) * ε) *
          (1 + (H : ℝ) * M / Q ^ 2) * (N ^ 2 * (H : ℝ)) := by
      have heq :
          (8 * ((δ * δ₁ : ℕ) : ℝ) / Q) *
            (256 * C_div ^ (4 * k + 2) * (1 / ε + 1) * x ^ ((4 * (k : ℝ) + 5) * ε) *
              (Q / ((δ * δ₁ : ℕ) : ℝ)) * (H : ℝ) * N ^ 2) =
          2048 * (C_div ^ (4 * k + 2) * (1 / ε + 1) * x ^ ((4 * (k : ℝ) + 5) * ε) *
            (N ^ 2 * (H : ℝ))) := by field_simp [hQ_pos.ne', hs1_ne]; ring
      rw [heq]
      have hbase_nn : 0 ≤ C_div ^ (4 * k + 2) * (1 / ε + 1) * x ^ ((4 * (k : ℝ) + 5) * ε) *
          (N ^ 2 * (H : ℝ)) := by positivity
      have h2048 : 2048 ≤ 16000000 * D ^ 4 * (1 + (H : ℝ) * M / Q ^ 2) := by
        nlinarith only [hD4_ge1, h1_le_fac]
      have hm := mul_le_mul_of_nonneg_right h2048 hbase_nn
      exact hm.trans (le_of_eq (by ring))
    have hoff_mul :
        (8 * ((δ * δ₁ : ℕ) : ℝ) / Q) *
          (1331200 * D * C_div ^ (4 * k + 2) * (1 / ε + 1) * (1 + (H : ℝ) * M / Q ^ 2) *
            x ^ ((4 * (k : ℝ) + 5) * ε) * (H : ℝ) ^ 2 * N ^ 5 * Real.sqrt Q) ≤
        16000000 * D ^ 4 * C_div ^ (4 * k + 2) * (1 / ε + 1) * x ^ ((4 * (k : ℝ) + 5) * ε) *
          (1 + (H : ℝ) * M / Q ^ 2) * ((H : ℝ) ^ 2 * N ^ 5 / Real.sqrt Q) := by
      have hsqQ : Real.sqrt Q / Q = 1 / Real.sqrt Q := by
        have hsne : Real.sqrt Q ≠ 0 := (Real.sqrt_pos.mpr hQ_pos).ne'
        rw [div_eq_div_iff hQ_pos.ne' hsne, Real.mul_self_sqrt hQ_pos.le, one_mul]
      have h8D2 : 8 * ((δ * δ₁ : ℕ) : ℝ) / Q ≤ 8 * D ^ 2 / Q :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hs1D2 (by norm_num)) hQ_pos.le
      have hstep := mul_le_mul_of_nonneg_right h8D2
        (show 0 ≤ 1331200 * D * C_div ^ (4 * k + 2) * (1 / ε + 1) * (1 + (H : ℝ) * M / Q ^ 2) *
          x ^ ((4 * (k : ℝ) + 5) * ε) * (H : ℝ) ^ 2 * N ^ 5 * Real.sqrt Q by positivity)
      have heq :
          (8 * D ^ 2 / Q) *
            (1331200 * D * C_div ^ (4 * k + 2) * (1 / ε + 1) * (1 + (H : ℝ) * M / Q ^ 2) *
              x ^ ((4 * (k : ℝ) + 5) * ε) * (H : ℝ) ^ 2 * N ^ 5 * Real.sqrt Q) =
          10649600 * D ^ 3 * (C_div ^ (4 * k + 2) * (1 / ε + 1) * x ^ ((4 * (k : ℝ) + 5) * ε) *
            (1 + (H : ℝ) * M / Q ^ 2) * ((H : ℝ) ^ 2 * N ^ 5 / Real.sqrt Q)) := by
        calc
          _ = 10649600 * D ^ 3 * (C_div ^ (4 * k + 2) * (1 / ε + 1) *
                x ^ ((4 * (k : ℝ) + 5) * ε) * (1 + (H : ℝ) * M / Q ^ 2) *
                ((H : ℝ) ^ 2 * N ^ 5 * (Real.sqrt Q / Q))) := by ring
          _ = _ := by rw [hsqQ]; ring
      rw [heq] at hstep
      have hbase_nn : 0 ≤ C_div ^ (4 * k + 2) * (1 / ε + 1) * x ^ ((4 * (k : ℝ) + 5) * ε) *
          (1 + (H : ℝ) * M / Q ^ 2) * ((H : ℝ) ^ 2 * N ^ 5 / Real.sqrt Q) := by positivity
      have hcoeff : 10649600 * D ^ 3 ≤ 16000000 * D ^ 4 := by
        have hD3_nn : 0 ≤ D ^ 3 := by positivity
        nlinarith only [hD3_le_D4, hD3_nn]
      have hstep2 := mul_le_mul_of_nonneg_right hcoeff hbase_nn
      exact (hstep.trans hstep2).trans (le_of_eq (by ring))
    have hmul := mul_le_mul_of_nonneg_left (a := 8 * ((δ * δ₁ : ℕ) : ℝ) / Q) hE_sum_bd
      (by positivity)
    rw [mul_add] at hmul
    exact hmul.trans ((add_le_add hdiag_mul hoff_mul).trans (le_of_eq (mul_add _ _ _).symm))
  refine hk2_cs_step.trans ?_
  refine (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hcomb) (by norm_num)).trans ?_
  rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
    Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
    Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity)]
  have h4000 : Real.sqrt 16000000 = 4000 := by
    rw [show (16000000 : ℝ) = 4000 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hDsqrt : Real.sqrt (D ^ 4) = D ^ 2 := by
    rw [show D ^ 4 = (D ^ 2) ^ 2 by ring, Real.sqrt_sq (sq_nonneg D)]
  have hCsqrt : Real.sqrt (C_div ^ (4 * k + 2)) = C_div ^ (2 * k + 1) := by
    rw [show 4 * k + 2 = (2 * k + 1) * 2 by omega, pow_mul, Real.sqrt_sq (by positivity)]
  have hxsqrt : Real.sqrt (x ^ ((4 * (k : ℝ) + 5) * ε)) = x ^ (((4 * (k : ℝ) + 5) * ε) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hx_pos.le]; congr 1; ring
  have hfacsqrt : Real.sqrt (1 + (H : ℝ) * M / Q ^ 2) =
      (1 + (H : ℝ) * M / Q ^ 2) ^ ((1 : ℝ) / 2) := Real.sqrt_eq_rpow _
  have hsum_sqrt :
      Real.sqrt (N ^ 2 * (H : ℝ) + (H : ℝ) ^ 2 * N ^ 5 / Real.sqrt Q) ≤
      N * Real.sqrt (H : ℝ) + (H : ℝ) * N ^ ((5 : ℝ) / 2) / Q ^ ((1 : ℝ) / 4) := by
    refine (FouvryRadziwill.sqrt_add_le_sqrt_add_sqrt (by positivity) (by positivity)).trans
      (le_of_eq ?_)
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
  rw [h4000, hDsqrt, hCsqrt, hxsqrt, hfacsqrt]
  have hm := mul_le_mul_of_nonneg_left hsum_sqrt
    (show 0 ≤ 2 * (4000 * D ^ 2 * C_div ^ (2 * k + 1) * Real.sqrt (1 / ε + 1) *
      x ^ (((4 * (k : ℝ) + 5) * ε) / 2) * (1 + (H : ℝ) * M / Q ^ 2) ^ ((1 : ℝ) / 2)) by positivity)
  linarith only [hm]

end InnerCauchySchwarzAndWeil

theorem compWErr1Core_weil_bound (k : ℕ) (η : ℝ) (hk : 1 ≤ k) (hη : 0 < η) :
    ∃ (C : ℝ) (E_D : ℕ), 0 < C ∧
    ∀ (M N x Q D : ℝ) (H : ℕ) (a : ℤ) (t : ℝ) (c β : ℕ → ℂ),
      2 ≤ N → N ≤ M → M * N / 2 ≤ x → x ≤ 4 * M * N →
      2 * N < Q → Q ≤ x →
      1 ≤ D → D < N → D ^ (3 : ℕ) < Q →
      1 ≤ H → 64 * D ^ (3 : ℕ) * (H : ℝ) * (2 * N) ^ 3 < Q →
      1 ≤ a.natAbs → (a.natAbs : ℝ) ≤ x / 12 →
      1 / 2 ≤ t → t ≤ 5 / 2 →
      (∀ q : ℕ, ‖c q‖ ≤ 1) →
      (∀ n ∈ Finset.Ioc ⌊N⌋₊ ⌊2 * N⌋₊, ‖β n‖ ≤ ((n.divisors.card : ℝ) ^ k)) →
      ‖compWErr1Core M N Q D H a t c β‖ ≤
        C * (D ^ E_D) * (x ^ η) * (1 + (H : ℝ) * M / Q ^ 2) ^ ((1 : ℝ) / 2) *
        (N * Real.sqrt (H : ℝ) + (H : ℝ) * N ^ ((5 : ℝ) / 2) / Q ^ ((1 : ℝ) / 4)) := by
  have _ := hk
  set ε : ℝ := 2 * η / (4 * (k : ℝ) + 5)
  have hε : 0 < ε := by positivity
  obtain ⟨C_div, hC_div, hdiv⟩ := BettinChandee.divisor_bound ε hε
  refine ⟨8000 * C_div ^ (2 * k + 1) * Real.sqrt (1 / ε + 1), 14, by positivity, ?_⟩
  intro M N x Q D H a t c β hN hNM _hx_lo hx_hi _h2NQ hQx hD hDN _hD3Q hH hHQ
    _ha_lo ha_hi ht_lo ht_hi hc hβ
  have hexp_eq : ((4 * (k : ℝ) + 5) * ε) / 2 = η := by
    dsimp only [ε]
    have hne : (4 * (k : ℝ) + 5) ≠ 0 := by positivity
    field_simp [hne]
  set B_in : ℝ :=
    8000 * C_div ^ (2 * k + 1) * Real.sqrt (1 / ε + 1) *
      x ^ η * (1 + (H : ℝ) * M / Q ^ 2) ^ ((1 : ℝ) / 2) *
      (N * Real.sqrt (H : ℝ) + (H : ℝ) * N ^ ((5 : ℝ) / 2) / Q ^ ((1 : ℝ) / 4))
  have hB_nn : 0 ≤ B_in := by
    obtain ⟨_, h4096, _, _, _, _⟩ := comp_regime_Q_bounds hN hD hH hHQ
    have hx_nn : 0 ≤ x := by linarith only [h4096, hQx]
    have hM_nn : 0 ≤ M := by linarith only [hN, hNM]
    have hN_nn : 0 ≤ N := by linarith only [hN]
    have hQ_nn : 0 ≤ Q := by linarith only [h4096]
    positivity
  have hD_fl : (⌊D⌋₊ : ℝ) ≤ D := Nat.floor_le (by linarith only [hD])
  have hcard_IccD : ((Finset.Icc 1 ⌊D⌋₊).card : ℝ) ≤ D := by
    simp only [Nat.card_Icc, Nat.add_sub_cancel]; exact hD_fl
  rw [compWErr1Core_eq_sum_innerSum hN hD]
  have hδ_bound : ∀ δ ∈ Finset.Icc 1 ⌊D⌋₊,
      ‖∑ δ₁ ∈ (Finset.Icc 1 ⌊D⌋₊).filter (fun δ₁ => FouvryRadziwill.IsSmoothOver δ δ₁),
        ∑ δ₂ ∈ (Finset.Icc 1 ⌊D⌋₊).filter (fun δ₂ =>
            FouvryRadziwill.IsSmoothOver δ δ₂ ∧ Nat.Coprime δ₁ δ₂),
          (1 / ((δ * δ₁ * δ₂ : ℕ) : ℂ)) *
          ∑ d ∈ Finset.Icc 1 ⌊D⌋₊,
            ∑ d₁ ∈ (Finset.Icc 1 ⌊D⌋₊).filter (fun d₁ => FouvryRadziwill.IsSmoothOver d d₁),
              ∑ r₃ ∈ Finset.range (d * d₁),
                ∑ r₁ ∈ Finset.range (δ * δ₁ * δ₂ * d * d₁),
                  ∑ k'₂ ∈ compK2Set Q a δ δ₁ δ₂ d,
                    (starRingEnd ℂ (c (δ * δ₂ * k'₂)) / (k'₂ : ℂ)) *
                    ∑ k'₁ ∈ compK1Set Q a δ δ₁ δ₂ d d₁ r₁ k'₂,
                      (c (δ * δ₁ * k'₁) / (k'₁ : ℂ)) *
                      compInnerSum M a t β N H δ δ₁ δ₂ d d₁ r₁ r₃ k'₂ k'₁‖ ≤
        D ^ 13 * B_in := by
    intro δ hδ
    obtain ⟨hδ_lo, hδ_hi⟩ := Finset.mem_Icc.mp hδ
    have hδ_le : (δ : ℝ) ≤ D := (Nat.le_floor_iff (by linarith only [hD])).mp hδ_hi
    have hδ1_bound : ∀ δ₁ ∈ (Finset.Icc 1 ⌊D⌋₊).filter (fun δ₁ => FouvryRadziwill.IsSmoothOver δ δ₁),
        ‖∑ δ₂ ∈ (Finset.Icc 1 ⌊D⌋₊).filter (fun δ₂ =>
            FouvryRadziwill.IsSmoothOver δ δ₂ ∧ Nat.Coprime δ₁ δ₂),
          (1 / ((δ * δ₁ * δ₂ : ℕ) : ℂ)) *
          ∑ d ∈ Finset.Icc 1 ⌊D⌋₊,
            ∑ d₁ ∈ (Finset.Icc 1 ⌊D⌋₊).filter (fun d₁ => FouvryRadziwill.IsSmoothOver d d₁),
              ∑ r₃ ∈ Finset.range (d * d₁),
                ∑ r₁ ∈ Finset.range (δ * δ₁ * δ₂ * d * d₁),
                  ∑ k'₂ ∈ compK2Set Q a δ δ₁ δ₂ d,
                    (starRingEnd ℂ (c (δ * δ₂ * k'₂)) / (k'₂ : ℂ)) *
                    ∑ k'₁ ∈ compK1Set Q a δ δ₁ δ₂ d d₁ r₁ k'₂,
                      (c (δ * δ₁ * k'₁) / (k'₁ : ℂ)) *
                      compInnerSum M a t β N H δ δ₁ δ₂ d d₁ r₁ r₃ k'₂ k'₁‖ ≤
          D ^ 12 * B_in := by
      intro δ₁ hδ₁
      obtain ⟨hδ1I, _⟩ := Finset.mem_filter.mp hδ₁
      obtain ⟨hδ1_lo, hδ1_hi⟩ := Finset.mem_Icc.mp hδ1I
      have hδ1_le : (δ₁ : ℝ) ≤ D := (Nat.le_floor_iff (by linarith only [hD])).mp hδ1_hi
      have hδ2_bound : ∀ δ₂ ∈ (Finset.Icc 1 ⌊D⌋₊).filter (fun δ₂ =>
            FouvryRadziwill.IsSmoothOver δ δ₂ ∧ Nat.Coprime δ₁ δ₂),
          ‖(1 / ((δ * δ₁ * δ₂ : ℕ) : ℂ)) *
            ∑ d ∈ Finset.Icc 1 ⌊D⌋₊,
              ∑ d₁ ∈ (Finset.Icc 1 ⌊D⌋₊).filter (fun d₁ => FouvryRadziwill.IsSmoothOver d d₁),
                ∑ r₃ ∈ Finset.range (d * d₁),
                  ∑ r₁ ∈ Finset.range (δ * δ₁ * δ₂ * d * d₁),
                    ∑ k'₂ ∈ compK2Set Q a δ δ₁ δ₂ d,
                      (starRingEnd ℂ (c (δ * δ₂ * k'₂)) / (k'₂ : ℂ)) *
                      ∑ k'₁ ∈ compK1Set Q a δ δ₁ δ₂ d d₁ r₁ k'₂,
                        (c (δ * δ₁ * k'₁) / (k'₁ : ℂ)) *
                        compInnerSum M a t β N H δ δ₁ δ₂ d d₁ r₁ r₃ k'₂ k'₁‖ ≤
            D ^ 11 * B_in := by
        intro δ₂ hδ₂
        obtain ⟨hδ2I, hs2, _⟩ := Finset.mem_filter.mp hδ₂
        obtain ⟨hδ2_lo, hδ2_hi⟩ := Finset.mem_Icc.mp hδ2I
        have hδ2_le : (δ₂ : ℝ) ≤ D := (Nat.le_floor_iff (by linarith only [hD])).mp hδ2_hi
        have hγ_le : ((δ * δ₁ * δ₂ : ℕ) : ℝ) ≤ D ^ 3 := by
          push_cast
          calc
            (δ : ℝ) * (δ₁ : ℝ) * (δ₂ : ℝ) ≤ (D * D) * D :=
              mul_le_mul (mul_le_mul hδ_le hδ1_le (Nat.cast_nonneg _) (by linarith only [hD]))
                hδ2_le (Nat.cast_nonneg _) (by positivity)
            _ = D ^ 3 := by ring
        have hγ_inv : ‖(1 : ℂ) / ((δ * δ₁ * δ₂ : ℕ) : ℂ)‖ ≤ 1 := by
          rw [norm_div, norm_one, Complex.norm_natCast]
          exact div_le_one_of_le₀ (by exact_mod_cast Nat.mul_pos (Nat.mul_pos hδ_lo hδ1_lo) hδ2_lo)
            (Nat.cast_nonneg _)
        have hd_bound : ∀ d ∈ Finset.Icc 1 ⌊D⌋₊,
            ‖∑ d₁ ∈ (Finset.Icc 1 ⌊D⌋₊).filter (fun d₁ => FouvryRadziwill.IsSmoothOver d d₁),
              ∑ r₃ ∈ Finset.range (d * d₁),
                ∑ r₁ ∈ Finset.range (δ * δ₁ * δ₂ * d * d₁),
                  ∑ k'₂ ∈ compK2Set Q a δ δ₁ δ₂ d,
                    (starRingEnd ℂ (c (δ * δ₂ * k'₂)) / (k'₂ : ℂ)) *
                    ∑ k'₁ ∈ compK1Set Q a δ δ₁ δ₂ d d₁ r₁ k'₂,
                      (c (δ * δ₁ * k'₁) / (k'₁ : ℂ)) *
                      compInnerSum M a t β N H δ δ₁ δ₂ d d₁ r₁ r₃ k'₂ k'₁‖ ≤
              D ^ 10 * B_in := by
          intro d hd
          obtain ⟨hd_lo, hd_hi⟩ := Finset.mem_Icc.mp hd
          have hd_le : (d : ℝ) ≤ D := (Nat.le_floor_iff (by linarith only [hD])).mp hd_hi
          have hd1_bound : ∀ d₁ ∈ (Finset.Icc 1 ⌊D⌋₊).filter
              (fun d₁ => FouvryRadziwill.IsSmoothOver d d₁),
              ‖∑ r₃ ∈ Finset.range (d * d₁),
                ∑ r₁ ∈ Finset.range (δ * δ₁ * δ₂ * d * d₁),
                  ∑ k'₂ ∈ compK2Set Q a δ δ₁ δ₂ d,
                    (starRingEnd ℂ (c (δ * δ₂ * k'₂)) / (k'₂ : ℂ)) *
                    ∑ k'₁ ∈ compK1Set Q a δ δ₁ δ₂ d d₁ r₁ k'₂,
                      (c (δ * δ₁ * k'₁) / (k'₁ : ℂ)) *
                      compInnerSum M a t β N H δ δ₁ δ₂ d d₁ r₁ r₃ k'₂ k'₁‖ ≤
                D ^ 9 * B_in := by
            intro d₁ hd₁
            obtain ⟨hd1I, hsm_d⟩ := Finset.mem_filter.mp hd₁
            obtain ⟨hd1_lo, hd1_hi⟩ := Finset.mem_Icc.mp hd1I
            have hd1_le : (d₁ : ℝ) ≤ D := (Nat.le_floor_iff (by linarith only [hD])).mp hd1_hi
            have hdd1_le : ((d * d₁ : ℕ) : ℝ) ≤ D ^ 2 := by
              push_cast
              calc
                (d : ℝ) * (d₁ : ℝ) ≤ D * D :=
                  mul_le_mul hd_le hd1_le (Nat.cast_nonneg _) (by linarith only [hD])
                _ = D ^ 2 := by ring
            have hγdd1_le : ((δ * δ₁ * δ₂ * d * d₁ : ℕ) : ℝ) ≤ D ^ 5 := by
              have heq : ((δ * δ₁ * δ₂ * d * d₁ : ℕ) : ℝ) =
                  ((δ * δ₁ * δ₂ : ℕ) : ℝ) * ((d * d₁ : ℕ) : ℝ) := by push_cast; ring
              rw [heq]
              calc
                ((δ * δ₁ * δ₂ : ℕ) : ℝ) * ((d * d₁ : ℕ) : ℝ) ≤ D ^ 3 * D ^ 2 :=
                  mul_le_mul hγ_le hdd1_le (Nat.cast_nonneg _) (by positivity)
                _ = D ^ 5 := by ring
            calc
              _ ≤ ∑ r₃ ∈ Finset.range (d * d₁),
                    ∑ r₁ ∈ Finset.range (δ * δ₁ * δ₂ * d * d₁),
                      ‖∑ k'₂ ∈ compK2Set Q a δ δ₁ δ₂ d,
                        (starRingEnd ℂ (c (δ * δ₂ * k'₂)) / (k'₂ : ℂ)) *
                        ∑ k'₁ ∈ compK1Set Q a δ δ₁ δ₂ d d₁ r₁ k'₂,
                          (c (δ * δ₁ * k'₁) / (k'₁ : ℂ)) *
                          compInnerSum M a t β N H δ δ₁ δ₂ d d₁ r₁ r₃ k'₂ k'₁‖ :=
                  (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ => norm_sum_le _ _)
              _ ≤ ∑ _r₃ ∈ Finset.range (d * d₁),
                    ∑ _r₁ ∈ Finset.range (δ * δ₁ * δ₂ * d * d₁), (D ^ 2 * B_in) := by
                  refine Finset.sum_le_sum fun r₃ _ => Finset.sum_le_sum fun r₁ _ => ?_
                  have hbd := outer_k2_cauchy_schwarz_bound hN hNM hx_hi hQx hD hDN hH hHQ
                    ha_hi ht_lo ht_hi hc hβ hδ_lo hδ_hi hδ1_lo hδ1_hi hδ2_lo hδ2_hi hs2
                    hd_lo hd_hi hd1_lo hsm_d hC_div hε hdiv (r₁ := r₁) (r₃ := r₃)
                  rw [hexp_eq] at hbd
                  exact hbd.trans (le_of_eq (by dsimp only [B_in]; ring))
              _ = ((d * d₁ : ℕ) : ℝ) * (((δ * δ₁ * δ₂ * d * d₁ : ℕ) : ℝ) * (D ^ 2 * B_in)) := by
                  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
              _ ≤ D ^ 2 * (D ^ 5 * (D ^ 2 * B_in)) :=
                  mul_le_mul hdd1_le (mul_le_mul_of_nonneg_right hγdd1_le (by positivity))
                    (by positivity) (by positivity)
              _ = D ^ 9 * B_in := by ring
          have hcard_d1 :
              (((Finset.Icc 1 ⌊D⌋₊).filter (fun d₁ => FouvryRadziwill.IsSmoothOver d d₁)).card : ℝ) ≤ D :=
            (by exact_mod_cast Finset.card_filter_le _ _ :
              _ ≤ ((Finset.Icc 1 ⌊D⌋₊).card : ℝ)).trans hcard_IccD
          calc
            _ ≤ ∑ _d₁ ∈ (Finset.Icc 1 ⌊D⌋₊).filter (fun d₁ => FouvryRadziwill.IsSmoothOver d d₁),
                  (D ^ 9 * B_in) := (norm_sum_le _ _).trans (Finset.sum_le_sum hd1_bound)
            _ = (((Finset.Icc 1 ⌊D⌋₊).filter (fun d₁ => FouvryRadziwill.IsSmoothOver d d₁)).card : ℝ) *
                  (D ^ 9 * B_in) := by rw [Finset.sum_const, nsmul_eq_mul]
            _ ≤ D * (D ^ 9 * B_in) := mul_le_mul_of_nonneg_right hcard_d1 (by positivity)
            _ = D ^ 10 * B_in := by ring
        have hsum_d :
            ‖∑ d ∈ Finset.Icc 1 ⌊D⌋₊,
              ∑ d₁ ∈ (Finset.Icc 1 ⌊D⌋₊).filter (fun d₁ => FouvryRadziwill.IsSmoothOver d d₁),
                ∑ r₃ ∈ Finset.range (d * d₁),
                  ∑ r₁ ∈ Finset.range (δ * δ₁ * δ₂ * d * d₁),
                    ∑ k'₂ ∈ compK2Set Q a δ δ₁ δ₂ d,
                      (starRingEnd ℂ (c (δ * δ₂ * k'₂)) / (k'₂ : ℂ)) *
                      ∑ k'₁ ∈ compK1Set Q a δ δ₁ δ₂ d d₁ r₁ k'₂,
                        (c (δ * δ₁ * k'₁) / (k'₁ : ℂ)) *
                        compInnerSum M a t β N H δ δ₁ δ₂ d d₁ r₁ r₃ k'₂ k'₁‖ ≤
            D ^ 11 * B_in := by
          calc
            _ ≤ ∑ _d ∈ Finset.Icc 1 ⌊D⌋₊, (D ^ 10 * B_in) :=
                (norm_sum_le _ _).trans (Finset.sum_le_sum hd_bound)
            _ = ((Finset.Icc 1 ⌊D⌋₊).card : ℝ) * (D ^ 10 * B_in) := by
                rw [Finset.sum_const, nsmul_eq_mul]
            _ ≤ D * (D ^ 10 * B_in) := mul_le_mul_of_nonneg_right hcard_IccD (by positivity)
            _ = D ^ 11 * B_in := by ring
        rw [norm_mul]
        calc
          ‖(1 : ℂ) / ((δ * δ₁ * δ₂ : ℕ) : ℂ)‖ * _ ≤ 1 * (D ^ 11 * B_in) :=
            mul_le_mul hγ_inv hsum_d (norm_nonneg _) (by norm_num)
          _ = D ^ 11 * B_in := one_mul _
      have hcard_δ2 :
          (((Finset.Icc 1 ⌊D⌋₊).filter (fun δ₂ =>
            FouvryRadziwill.IsSmoothOver δ δ₂ ∧ Nat.Coprime δ₁ δ₂)).card : ℝ) ≤ D :=
        (by exact_mod_cast Finset.card_filter_le _ _ :
          _ ≤ ((Finset.Icc 1 ⌊D⌋₊).card : ℝ)).trans hcard_IccD
      calc
        _ ≤ ∑ _δ₂ ∈ (Finset.Icc 1 ⌊D⌋₊).filter (fun δ₂ =>
              FouvryRadziwill.IsSmoothOver δ δ₂ ∧ Nat.Coprime δ₁ δ₂), (D ^ 11 * B_in) :=
            (norm_sum_le _ _).trans (Finset.sum_le_sum hδ2_bound)
        _ = _ * (D ^ 11 * B_in) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ D * (D ^ 11 * B_in) := mul_le_mul_of_nonneg_right hcard_δ2 (by positivity)
        _ = D ^ 12 * B_in := by ring
    have hcard_δ1 :
        (((Finset.Icc 1 ⌊D⌋₊).filter (fun δ₁ => FouvryRadziwill.IsSmoothOver δ δ₁)).card : ℝ) ≤ D :=
      (by exact_mod_cast Finset.card_filter_le _ _ :
        _ ≤ ((Finset.Icc 1 ⌊D⌋₊).card : ℝ)).trans hcard_IccD
    calc
      _ ≤ ∑ _δ₁ ∈ (Finset.Icc 1 ⌊D⌋₊).filter (fun δ₁ => FouvryRadziwill.IsSmoothOver δ δ₁),
            (D ^ 12 * B_in) := (norm_sum_le _ _).trans (Finset.sum_le_sum hδ1_bound)
      _ = _ * (D ^ 12 * B_in) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ D * (D ^ 12 * B_in) := mul_le_mul_of_nonneg_right hcard_δ1 (by positivity)
      _ = D ^ 13 * B_in := by ring
  calc
    ‖∑ δ ∈ Finset.Icc 1 ⌊D⌋₊,
      ∑ δ₁ ∈ (Finset.Icc 1 ⌊D⌋₊).filter (fun δ₁ => FouvryRadziwill.IsSmoothOver δ δ₁),
        ∑ δ₂ ∈ (Finset.Icc 1 ⌊D⌋₊).filter (fun δ₂ =>
            FouvryRadziwill.IsSmoothOver δ δ₂ ∧ Nat.Coprime δ₁ δ₂),
          (1 / ((δ * δ₁ * δ₂ : ℕ) : ℂ)) *
          ∑ d ∈ Finset.Icc 1 ⌊D⌋₊,
            ∑ d₁ ∈ (Finset.Icc 1 ⌊D⌋₊).filter (fun d₁ => FouvryRadziwill.IsSmoothOver d d₁),
              ∑ r₃ ∈ Finset.range (d * d₁),
                ∑ r₁ ∈ Finset.range (δ * δ₁ * δ₂ * d * d₁),
                  ∑ k'₂ ∈ compK2Set Q a δ δ₁ δ₂ d,
                    (starRingEnd ℂ (c (δ * δ₂ * k'₂)) / (k'₂ : ℂ)) *
                    ∑ k'₁ ∈ compK1Set Q a δ δ₁ δ₂ d d₁ r₁ k'₂,
                      (c (δ * δ₁ * k'₁) / (k'₁ : ℂ)) *
                      compInnerSum M a t β N H δ δ₁ δ₂ d d₁ r₁ r₃ k'₂ k'₁‖
      ≤ ∑ _δ ∈ Finset.Icc 1 ⌊D⌋₊, (D ^ 13 * B_in) :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum hδ_bound)
    _ = ((Finset.Icc 1 ⌊D⌋₊).card : ℝ) * (D ^ 13 * B_in) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ D * (D ^ 13 * B_in) := mul_le_mul_of_nonneg_right hcard_IccD (by positivity)
    _ = (8000 * C_div ^ (2 * k + 1) * Real.sqrt (1 / ε + 1)) * (D ^ 14) * (x ^ η) *
          (1 + (H : ℝ) * M / Q ^ 2) ^ ((1 : ℝ) / 2) *
          (N * Real.sqrt (H : ℝ) + (H : ℝ) * N ^ ((5 : ℝ) / 2) / Q ^ ((1 : ℝ) / 4)) := by
        dsimp only [B_in]; ring

end FouvryRadziwillComp
