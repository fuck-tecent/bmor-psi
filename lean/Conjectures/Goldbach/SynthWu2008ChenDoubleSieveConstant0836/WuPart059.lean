import Mathlib
import Conjectures.Goldbach.SynthWu2008ChenDoubleSieveConstant0836.WuPart056

-- Adapted from subfish-zhou/goldbach-lean, Apache-2.0.

section

-- Source: MathlibNt.Wu2008DoubleSieve.TruncatedSixthLowerAP

namespace Wu2008DoubleSieve

open Finset Real Filter

open scoped Classical Topology

open AnalyticNumberTheory.LargeSieve.Bombieri1965Richert418

theorem truncatedSixthLower_two_window_sum (P Q : Finset ℕ) (f : ℕ → ℝ) :
    (∑ d ∈ boxConvolutionSupport ![P, Q], (convolutionCoeff ![P, Q] d : ℝ) * f d) =
      ∑ t ∈ P ×ˢ Q, f (t.1 * t.2) := by
  rw [boxConvolution_sum_fibres]
  have he : Fintype.piFinset ![P, Q] = (P ×ˢ Q).image (fun t => ![t.1, t.2]) := by
    ext t
    constructor
    · intro ht
      have hm := Fintype.mem_piFinset.mp ht
      refine mem_image.mpr ⟨(t 0, t 1), mem_product.mpr ⟨hm 0, hm 1⟩, ?_⟩
      funext j
      fin_cases j <;> rfl
    · intro ht
      obtain ⟨t, hmem, rfl⟩ := mem_image.mp ht
      apply Fintype.mem_piFinset.mpr
      intro j
      fin_cases j
      · exact (mem_product.mp hmem).1
      · exact (mem_product.mp hmem).2
  rw [he, sum_image]
  · apply sum_congr rfl
    intro t _
    simp
  · intro t _ u _ heq
    exact Prod.ext (congrFun heq 0) (congrFun heq 1)

theorem truncatedSixthLower_masked_remainder_le {N Q : ℕ}
    (P R : Finset ℕ) (S : Finset (ℕ × ℕ)) (hS : S ⊆ P ×ˢ R)
    (D : ℕ → ℕ) (z : ℝ)
    (hD : ∀ t ∈ S, D (t.1 * t.2) ≤ Q / (t.1 * t.2) + 1) :
    (∑ t ∈ S, |ordinaryRosserRemainder false N (t.1 * t.2) (D (t.1 * t.2)) z|) ≤
      convolutionAPError N Q ![P, R] := by
  rw [convolutionAPError_eq_support_sum]
  change _ ≤ ∑ d ∈ boxConvolutionSupport ![P, R], _
  rw [truncatedSixthLower_two_window_sum]
  calc
    _ ≤ ∑ t ∈ S,
        ∑ q ∈ (Icc 1 (Q / (t.1 * t.2))).filter (fun q => q.Coprime ((t.1 * t.2) * N)),
          |primeAPError N ((t.1 * t.2) * q) N| :=
      sum_le_sum (fun t ht => ordinaryRosserRemainder_le_AP z (hD t ht))
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg hS
      (fun _ _ _ => sum_nonneg (fun _ _ => abs_nonneg _))

theorem truncatedSixthLower_masked_AP_uniform {α δ A : ℝ}
    (hα : 0 < α) (hδ : 0 < δ) (hA : 0 < A) :
    ∃ C : ℝ, 0 < C ∧ ∃ T : ℕ, ∀ N : ℕ, T ≤ N →
      ∀ (P R : Finset ℕ), (∀ p ∈ P, p.Prime ∧ p.Coprime N ∧ (N : ℝ) ^ α ≤ p) →
      (∀ q ∈ R, q.Prime ∧ q.Coprime N ∧ (N : ℝ) ^ α ≤ q) →
      ∀ S : Finset (ℕ × ℕ), S ⊆ P ×ˢ R → ∀ z : ℝ,
      (∑ t ∈ S, |ordinaryRosserRemainder false N (t.1 * t.2)
        (⌊(N : ℝ) ^ (1 / 2 - δ) / (t.1 * t.2 : ℕ)⌋₊ + 1) z|) ≤
          C * (N : ℝ) / log N ^ A := by
  obtain ⟨C, hC, T, hBV⟩ := convolution_bombieri_vinogradov 2 hα hδ hA
  refine ⟨C, hC, T, ?_⟩
  intro N hN P R hP hR S hS z
  have hW : ∀ j p, p ∈ (![P, R] : Fin 2 → Finset ℕ) j →
      p.Prime ∧ p.Coprime N ∧ (N : ℝ) ^ α ≤ p := by
    intro j p hp
    fin_cases j
    · exact hP p hp
    · exact hR p hp
  have h := truncatedSixthLower_masked_remainder_le (N := N) P R S hS
    (fun d => ⌊(N : ℝ) ^ (1 / 2 - δ) / d⌋₊ + 1) z
    (Q := convolutionModulusCutoff N δ) (by
      intro t _
      rw [Nat.floor_div_natCast]
      rfl)
  exact h.trans (hBV N hN 2 le_rfl ![P, R] hW)

end Wu2008DoubleSieve

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.TruncatedSixthLowerPrimeGeometry

namespace Wu2008DoubleSieve

open Finset Real

open scoped Classical

noncomputable def truncatedSixthLowerPairs (N : ℕ) (δ : ℝ) : Finset (ℕ × ℕ) :=
  (truncatedSixthPairs N ((N : ℝ) ^ truncatedSixthLowerAlpha)
    ((N : ℝ) ^ truncatedSixthLowerBeta) ((N : ℝ) ^ truncatedSixthLowerSigma)).filter
      (fun t => (t.1 : ℝ) * t.2 ≤
        (N : ℝ) ^ (truncatedSixthLowerC δ - 2 * truncatedSixthLowerAlpha))

noncomputable def truncatedSixthLowerPrimeS (N : ℕ) (δ : ℝ) (t : ℕ × ℕ) : ℝ :=
  log ((N : ℝ) ^ (truncatedSixthLowerC δ) / (t.1 * t.2 : ℕ)) /
    log ((N : ℝ) ^ truncatedSixthLowerAlpha)

theorem truncatedSixthLower_coordinate_window {N p : ℕ} {a b : ℝ}
    (hN : 1 < N) (hp : p ∈ primeWindow N ((N : ℝ) ^ a) ((N : ℝ) ^ b)) :
    a ≤ log (p : ℝ) / log N ∧ log (p : ℝ) / log N < b := by
  obtain ⟨hp, _, hlo, hhi⟩ := mem_primeWindow.mp hp
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hlog : 0 < log (N : ℝ) := log_pos (by exact_mod_cast hN)
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  constructor
  · apply (le_div_iff₀ hlog).mpr
    simpa only [log_rpow hN0, mul_comm] using log_le_log (rpow_pos_of_pos hN0 _) hlo
  · apply (div_lt_iff₀ hlog).mpr
    simpa only [log_rpow hN0, mul_comm] using log_lt_log hp0 hhi

theorem truncatedSixthLower_prime_region {N : ℕ} {δ : ℝ} {t : ℕ × ℕ}
    (hN : 1 < N) (ht : t ∈ truncatedSixthLowerPairs N δ) :
    truncatedSixthLowerRegion δ (log (t.1 : ℝ) / log N) (log (t.2 : ℝ) / log N) := by
  obtain ⟨ht, hprod⟩ := mem_filter.mp ht
  obtain ⟨hp, hq⟩ := mem_product.mp ht
  have hpwin := truncatedSixthLower_coordinate_window hN hp
  have hqwin := truncatedSixthLower_coordinate_window hN hq
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hlog : 0 < log (N : ℝ) := log_pos (by exact_mod_cast hN)
  have hp0 : (0 : ℝ) < t.1 := by exact_mod_cast (mem_primeWindow.mp hp).1.pos
  have hq0 : (0 : ℝ) < t.2 := by exact_mod_cast (mem_primeWindow.mp hq).1.pos
  refine ⟨hpwin.1, hpwin.2.le, hqwin.1, hqwin.2.le, ?_⟩
  have h := log_le_log (mul_pos hp0 hq0) hprod
  rw [log_mul hp0.ne' hq0.ne', log_rpow hN0] at h
  rw [← add_div]
  exact (div_le_iff₀ hlog).mpr h

theorem truncatedSixthLower_prime_s_eq {N : ℕ} {δ : ℝ} {t : ℕ × ℕ}
    (hN : 1 < N) (ht : t ∈ truncatedSixthLowerPairs N δ) :
    truncatedSixthLowerPrimeS N δ t =
      truncatedSixthLowerS δ (log (t.1 : ℝ) / log N) (log (t.2 : ℝ) / log N) := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hlog : 0 < log (N : ℝ) := log_pos (by exact_mod_cast hN)
  obtain ⟨hp, hq⟩ := mem_product.mp (mem_filter.mp ht).1
  have hp0 : (0 : ℝ) < t.1 := by exact_mod_cast (mem_primeWindow.mp hp).1.pos
  have hq0 : (0 : ℝ) < t.2 := by exact_mod_cast (mem_primeWindow.mp hq).1.pos
  unfold truncatedSixthLowerPrimeS truncatedSixthLowerS
  rw [Nat.cast_mul, log_div (rpow_pos_of_pos hN0 _).ne' (mul_pos hp0 hq0).ne',
    log_mul hp0.ne' hq0.ne', log_rpow hN0, log_rpow hN0]
  field_simp
  ring

theorem truncatedSixthLower_pairs_subset {N : ℕ} {δ : ℝ}
    (hN : 1 < N) (hδ : 0 < δ) :
    truncatedSixthLowerPairs N δ ⊆
      truncatedSixthKept N ((N : ℝ) ^ truncatedSixthLowerAlpha)
        ((N : ℝ) ^ truncatedSixthLowerBeta) ((N : ℝ) ^ truncatedSixthLowerSigma)
        ((N : ℝ) ^ truncatedSixthLowerLambda) := by
  intro t ht
  obtain ⟨ht, hprod⟩ := mem_filter.mp ht
  refine mem_filter.mpr ⟨ht, hprod.trans_lt ?_⟩
  apply rpow_lt_rpow_of_exponent_lt (by exact_mod_cast hN)
  unfold truncatedSixthLowerC truncatedSixthLowerLambda
  linarith

theorem truncatedSixthLower_prime_s_bounds {N : ℕ} {δ : ℝ} {t : ℕ × ℕ}
    (hN : 1 < N) (hδ : 0 ≤ δ) (ht : t ∈ truncatedSixthLowerPairs N δ) :
    2 ≤ truncatedSixthLowerPrimeS N δ t ∧ truncatedSixthLowerPrimeS N δ t ≤ 5 := by
  rw [truncatedSixthLower_prime_s_eq hN ht]
  exact (truncatedSixthLower_region_bounds hδ (truncatedSixthLower_prime_region hN ht)).2.2.2

end Wu2008DoubleSieve

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.TruncatedSixthLowerClassical

namespace Wu2008DoubleSieve

open Finset Real Filter

open scoped Classical Topology

open AnalyticNumberTheory.LargeSieve.Bombieri1965Richert418

open MathlibNt.SieveTheory.JurkatRichert1965ChenGammaOneQOne

noncomputable def truncatedSixthLowerClassicalMain (N : ℕ) (δ ρ : ℝ)
    (S : Finset (ℕ × ℕ)) : ℝ :=
  ∑ t ∈ S, (logarithmicIntegral N / (Nat.totient (t.1 * t.2) : ℝ)) *
    ((jr1965f (truncatedSixthLowerPrimeS N δ t) - ρ) *
      localSieveProduct N ((N : ℝ) ^ truncatedSixthLowerAlpha))

theorem truncatedSixthLower_classical_masked {δ ρ A : ℝ}
    (hδ : 0 < δ) (hρ : 0 < ρ) (hA : 0 < A) :
    ∃ C : ℝ, 0 < C ∧ ∃ T : ℕ, 4 ≤ T ∧ ∀ N : ℕ, T ≤ N → Even N →
      ∀ S : Finset (ℕ × ℕ), S ⊆ truncatedSixthLowerPairs N δ →
        truncatedSixthLowerClassicalMain N δ ρ S - C * (N : ℝ) / log N ^ A ≤
          ∑ t ∈ S, (sieveCount N (t.1 * t.2) N
            ((N : ℝ) ^ truncatedSixthLowerAlpha) : ℝ) := by
  obtain ⟨z0, hlower⟩ := truncatedSixthLower_pair_signed hρ
  obtain ⟨C, hC, T1, hAP⟩ :=
    truncatedSixthLower_masked_AP_uniform truncatedSixthLower_parameters.1 hδ hA
  have hz := ((tendsto_rpow_atTop truncatedSixthLower_parameters.1).comp
    tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop (max z0 2))
  obtain ⟨T2, hT2⟩ := eventually_atTop.mp hz
  refine ⟨C, hC, max 4 (max T1 T2), le_max_left _ _, ?_⟩
  intro N hN he S hS
  have hN4 : 4 ≤ N := (le_max_left _ _).trans hN
  have hN1 : 1 < N := by omega
  have hNT1 : T1 ≤ N := (le_max_left _ _).trans ((le_max_right _ _).trans hN)
  have hNT2 : T2 ≤ N := (le_max_right _ _).trans ((le_max_right _ _).trans hN)
  have hz0 := (le_max_left z0 2).trans (hT2 N hNT2)
  have hz2 := (le_max_right z0 2).trans (hT2 N hNT2)
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hNW : (N : ℝ) ^ truncatedSixthLowerAlpha ≤ (N : ℝ) ^ truncatedSixthLowerBeta :=
    rpow_le_rpow_of_exponent_le (by exact_mod_cast hN1.le)
      truncatedSixthLower_parameters.2.1.le
  have hrect : S ⊆ primeWindow N ((N : ℝ) ^ truncatedSixthLowerAlpha)
      ((N : ℝ) ^ truncatedSixthLowerBeta) ×ˢ
      primeWindow N ((N : ℝ) ^ truncatedSixthLowerBeta)
        ((N : ℝ) ^ truncatedSixthLowerSigma) :=
    fun t ht => (mem_filter.mp (hS ht)).1
  have herr := hAP N hNT1 _ _
    (fun p hp => let h := mem_primeWindow.mp hp; ⟨h.1, h.2.1, h.2.2.1⟩)
    (fun q hq => let h := mem_primeWindow.mp hq; ⟨h.1, h.2.1, hNW.trans h.2.2.1⟩)
    S hrect ((N : ℝ) ^ truncatedSixthLowerAlpha)
  have hpoint : ∀ t ∈ S,
      (logarithmicIntegral N / (Nat.totient (t.1 * t.2) : ℝ)) *
        ((jr1965f (truncatedSixthLowerPrimeS N δ t) - ρ) *
          localSieveProduct N ((N : ℝ) ^ truncatedSixthLowerAlpha)) ≤
      (sieveCount N (t.1 * t.2) N ((N : ℝ) ^ truncatedSixthLowerAlpha) : ℝ) +
        |ordinaryRosserRemainder false N (t.1 * t.2)
          (⌊(N : ℝ) ^ (1 / 2 - δ) / (t.1 * t.2 : ℕ)⌋₊ + 1)
          ((N : ℝ) ^ truncatedSixthLowerAlpha)| := by
    intro t ht
    obtain ⟨hp, hq⟩ := mem_product.mp (hrect ht)
    have hp' := mem_primeWindow.mp hp
    have hq' := mem_primeWindow.mp hq
    have hprod : (0 : ℝ) < (t.1 * t.2 : ℕ) := by
      exact_mod_cast mul_pos hp'.1.pos hq'.1.pos
    have hs := truncatedSixthLower_prime_s_bounds hN1 hδ.le (hS ht)
    have h := hlower N t.1 t.2 he (by omega) hp'.1 hq'.1
      ((N : ℝ) ^ truncatedSixthLowerAlpha)
      ((N : ℝ) ^ truncatedSixthLowerC δ / (t.1 * t.2 : ℕ))
      (truncatedSixthLowerPrimeS N δ t) hp'.2.2.1 (hNW.trans hq'.2.2.1)
      hz0 hz2 (div_pos (rpow_pos_of_pos hN0 _) hprod) rfl hs.1 (by linarith [hs.2])
    have hr := neg_abs_le (ordinaryRosserRemainder false N (t.1 * t.2)
      (⌊(N : ℝ) ^ (1 / 2 - δ) / (t.1 * t.2 : ℕ)⌋₊ + 1)
      ((N : ℝ) ^ truncatedSixthLowerAlpha))
    change _ + ordinaryRosserRemainder false N (t.1 * t.2)
      (⌊(N : ℝ) ^ (1 / 2 - δ) / (t.1 * t.2 : ℕ)⌋₊ + 1)
      ((N : ℝ) ^ truncatedSixthLowerAlpha) ≤ _ at h
    linarith
  have hsum := sum_le_sum hpoint
  rw [sum_add_distrib] at hsum
  unfold truncatedSixthLowerClassicalMain
  linarith

end Wu2008DoubleSieve

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.TruncatedSixthLowerGain

namespace Wu2008DoubleSieve

open Finset Real

open scoped Classical

theorem truncatedSixthLower_source_box {N : ℕ} {δ Δ x y : ℝ}
    (hN : 1 ≤ N) (hδ : 0 < δ) (hδhi : δ < 1 / 100)
    (hΔlo : 1 + log (N : ℝ) ^ (-4 : ℝ) ≤ Δ)
    (hΔhi : Δ < 1 + 2 * log (N : ℝ) ^ (-4 : ℝ))
    (hxy : truncatedSixthLowerAdmissibleRegion δ x y) :
    wuSourceBox 2 δ N 2 Δ ![(N : ℝ) ^ y, (N : ℝ) ^ x] := by
  have hNreal : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hN0 : (0 : ℝ) ≤ N := by positivity
  have hyx : x ≤ y := hxy.1.2.1.trans hxy.1.2.2.1
  have hd := truncatedSixthLower_depth_two hδ hδhi
  refine ⟨le_rfl, hΔlo, hΔhi, ?_, ?_, ?_⟩
  · intro j k hjk
    fin_cases j <;> fin_cases k
    · exact le_rfl
    · exact rpow_le_rpow_of_exponent_le hNreal hyx
    · simp at hjk
    · exact le_rfl
  · intro j
    fin_cases j
    · exact rpow_le_rpow_of_exponent_le hNreal
        (hd.le.trans (hxy.1.1.trans hyx))
    · exact rpow_le_rpow_of_exponent_le hNreal (hd.le.trans hxy.1.1)
  · intro j
    fin_cases j
    · norm_num [Finset.prod_filter, Fin.prod_univ_two]
      change ((N : ℝ) ^ y) ^ 2 ≤ (N : ℝ) ^ (1 / 2 - δ)
      rw [← rpow_natCast, ← rpow_mul hN0]
      apply rpow_le_rpow_of_exponent_le hNreal
      change y * 2 ≤ truncatedSixthLowerC δ
      linarith [hxy.2]
    · norm_num [Finset.prod_filter, Fin.prod_univ_two]
      change (N : ℝ) ^ y * ((N : ℝ) ^ x) ^ 2 ≤ (N : ℝ) ^ (1 / 2 - δ)
      rw [← rpow_natCast, ← rpow_mul hN0, ← rpow_add (by linarith : (0 : ℝ) < N)]
      apply rpow_le_rpow_of_exponent_le hNreal
      have hm := truncatedSixthLower_parameters.2.2.2.2
      have hs := truncatedSixthLower_prefix_slack hxy.1
      change y + x * 2 ≤ truncatedSixthLowerC δ
      linarith

theorem truncatedSixthLower_box_cutoff {N d : ℕ} {δ x y t : ℝ}
    (hN : 1 < N) (hd : 0 < d) (ht : 0 < t)
    (hprod : (d : ℝ) ≤ (N : ℝ) ^ (x + y))
    (hs : t ≤ truncatedSixthLowerS δ x y) :
    (N : ℝ) ^ truncatedSixthLowerAlpha ≤ wuLocalCutoff N δ d t := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hα := truncatedSixthLower_parameters.1
  have hst : truncatedSixthLowerAlpha ≤ (truncatedSixthLowerC δ - (x + y)) / t := by
    apply (le_div_iff₀ ht).mpr
    have h := (le_div_iff₀ hα).mp hs
    linarith
  have hlevel : (N : ℝ) ^ (truncatedSixthLowerC δ - (x + y)) ≤
      (N : ℝ) ^ (1 / 2 - δ) / d := by
    rw [rpow_sub hN0]
    exact div_le_div_of_nonneg_left (rpow_nonneg hN0.le _) hd0 hprod
  calc
    _ ≤ (N : ℝ) ^ ((truncatedSixthLowerC δ - (x + y)) / t) :=
      rpow_le_rpow_of_exponent_le (by exact_mod_cast hN.le) hst
    _ = ((N : ℝ) ^ (truncatedSixthLowerC δ - (x + y))) ^ (1 / t) := by
      rw [← rpow_mul hN0.le, div_eq_mul_inv, one_div]
    _ ≤ wuLocalCutoff N δ d t :=
      rpow_le_rpow (rpow_nonneg hN0.le _) hlevel (by positivity)

theorem truncatedSixthLower_source_count_cutoff {N p q : ℕ} {z Z : ℝ}
    (hp : p.Prime) (hq : q.Prime) (hzp : z ≤ (p : ℝ))
    (hzq : z ≤ (q : ℝ)) (hcut : z ≤ Z) :
    (sourceSieveCount N (p * q) ((p * q) * N) Z : ℝ) ≤
      (sieveCount N (p * q) N z : ℝ) := by
  have hcar : sourceSieveCarrier N (p * q) ((p * q) * N) Z ⊆
      sourceSieveCarrier N (p * q) ((p * q) * N) z := by
    intro r hr
    obtain ⟨hrange, hp, hd, hs⟩ := mem_filter.mp hr
    exact mem_filter.mpr ⟨hrange, hp, hd,
      fun a ha hcop haz => hs a ha hcop (haz.trans_le hcut)⟩
  rw [(truncatedSixthLower_carrier_bridge hp hq hzp hzq).1] at hcar
  unfold sourceSieveCount sieveCount
  exact_mod_cast Finset.card_le_card hcar

theorem truncatedSixthLower_box_phi_le {N : ℕ} {δ Δ x y t : ℝ}
    (hN : 1 < N) (ht : 0 < t)
    (hplo : (N : ℝ) ^ truncatedSixthLowerAlpha ≤ (N : ℝ) ^ x / Δ)
    (hqlo : (N : ℝ) ^ truncatedSixthLowerAlpha ≤ (N : ℝ) ^ y / Δ)
    (hs : t ≤ truncatedSixthLowerS δ x y) :
    wuBoxPhi N δ (convolutionWuWindows N Δ ![(N : ℝ) ^ y, (N : ℝ) ^ x]) t ≤
      ∑ b ∈ primeWindow N ((N : ℝ) ^ y / Δ) ((N : ℝ) ^ y) ×ˢ
        primeWindow N ((N : ℝ) ^ x / Δ) ((N : ℝ) ^ x),
          (sieveCount N (b.1 * b.2) N ((N : ℝ) ^ truncatedSixthLowerAlpha) : ℝ) := by
  have hW : convolutionWuWindows N Δ ![(N : ℝ) ^ y, (N : ℝ) ^ x] =
      ![primeWindow N ((N : ℝ) ^ y / Δ) ((N : ℝ) ^ y),
        primeWindow N ((N : ℝ) ^ x / Δ) ((N : ℝ) ^ x)] := by
    funext j
    fin_cases j <;> rfl
  rw [hW]
  unfold wuBoxPhi convolutionSieveCount
  change (∑ d ∈ boxConvolutionSupport _, _) ≤ _
  rw [truncatedSixthLower_two_window_sum]
  apply sum_le_sum
  intro b hb
  obtain ⟨hq, hp⟩ := mem_product.mp hb
  have hq' := mem_primeWindow.mp hq
  have hp' := mem_primeWindow.mp hp
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hprod : (b.1 * b.2 : ℕ) ≤ (N : ℝ) ^ (x + y) := by
    rw [Nat.cast_mul, add_comm x y, rpow_add hN0]
    exact mul_le_mul hq'.2.2.2.le hp'.2.2.2.le (Nat.cast_nonneg _) (rpow_nonneg hN0.le _)
  exact truncatedSixthLower_source_count_cutoff hq'.1 hp'.1
    (hqlo.trans hq'.2.2.1) (hplo.trans hp'.2.2.1)
    (truncatedSixthLower_box_cutoff hN (mul_pos hq'.1.pos hp'.1.pos) ht hprod hs)

theorem truncatedSixthLower_finite_grid_gain {δ η : ℝ}
    (hδ : 0 < δ) (hδhi : δ < 1 / 100) (hη : 0 < η)
    (G : Finset ℝ) (hG : ∀ t ∈ G, 2 ≤ t ∧ t ≤ 5) :
    ∃ T : ℕ, 4 ≤ T ∧ ∀ N : ℕ, T ≤ N → Even N →
      ∀ Δ x y : ℝ,
      1 + log (N : ℝ) ^ (-4 : ℝ) ≤ Δ →
      Δ < 1 + 2 * log (N : ℝ) ^ (-4 : ℝ) →
      truncatedSixthLowerAdmissibleRegion δ x y →
      (N : ℝ) ^ truncatedSixthLowerAlpha ≤ (N : ℝ) ^ x / Δ →
      (N : ℝ) ^ truncatedSixthLowerAlpha ≤ (N : ℝ) ^ y / Δ →
      ∀ t ∈ G, t ≤ truncatedSixthLowerS δ x y →
      (wuLowerCoefficient t + wuImprovementLimit false δ t - η) *
          boxTheta N ((N : ℝ) ^ (1 / 2 - δ))
            (convolutionWuWindows N Δ ![(N : ℝ) ^ y, (N : ℝ) ^ x]) ≤
        ∑ b ∈ primeWindow N ((N : ℝ) ^ y / Δ) ((N : ℝ) ^ y) ×ˢ
          primeWindow N ((N : ℝ) ^ x / Δ) ((N : ℝ) ^ x),
            (sieveCount N (b.1 * b.2) N ((N : ℝ) ^ truncatedSixthLowerAlpha) : ℝ) := by
  have hmem (t : G) : ∃ T : ℕ,
      wuImprovementLimit false δ t - η ∈ wuAdmissibleImprovements false 2 δ t T := by
    exact wuImprovementLimit_sub_mem false 1 hδ (by linarith)
      (by linarith [(hG t t.2).1]) (by linarith [(hG t t.2).2]) hη
  choose T hT using hmem
  refine ⟨max 4 (univ.sup T), le_max_left _ _, ?_⟩
  intro N hN he Δ x y hΔlo hΔhi hxy hplo hqlo t ht hs
  have hN4 : 4 ≤ N := (le_max_left _ _).trans hN
  have hTN : T ⟨t, ht⟩ ≤ N :=
    (le_sup (f := T) (mem_univ ⟨t, ht⟩)).trans ((le_max_right _ _).trans hN)
  have hbox := truncatedSixthLower_source_box (by omega) hδ hδhi hΔlo hΔhi hxy
  have hgain := hT ⟨t, ht⟩ N hTN hN4 he 2 Δ
    ![(N : ℝ) ^ y, (N : ℝ) ^ x] hbox
  simp only [wuImprovementComparison, Bool.false_eq_true, ite_false] at hgain
  rw [← add_sub_assoc] at hgain
  exact hgain.trans (truncatedSixthLower_box_phi_le (by omega)
    (by linarith [(hG t ht).1]) hplo hqlo hs)

end Wu2008DoubleSieve

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.TruncatedSixthLowerNormalization

namespace Wu2008DoubleSieve

open Finset Real Filter

open scoped Classical Topology

open AnalyticNumberTheory.LargeSieve.Bombieri1965Richert418

open MathlibNt.SieveTheory.JurkatRichert1965ChenGammaOneQOne

noncomputable def truncatedSixthLowerClassicalTheta (N : ℕ) (δ : ℝ)
    (t : ℕ × ℕ) : ℝ :=
  4 * logarithmicIntegral N * wuSingularSeries N /
    ((Nat.totient (t.1 * t.2) : ℝ) *
      log ((N : ℝ) ^ truncatedSixthLowerC δ / (t.1 * t.2 : ℕ)))

noncomputable def truncatedSixthLowerNormalizedMain (N : ℕ) (δ η : ℝ)
    (S : Finset (ℕ × ℕ)) : ℝ :=
  ∑ t ∈ S, (wuLowerCoefficient (truncatedSixthLowerPrimeS N δ t) - 15 * η) *
    truncatedSixthLowerClassicalTheta N δ t

theorem truncatedSixthLower_local_relative {η : ℝ} (hη : 0 < η) :
    ∀ᶠ N : ℕ in atTop, Even N →
      |localSieveProduct N ((N : ℝ) ^ truncatedSixthLowerAlpha) /
        (2 * exp (-eulerMascheroniConstant) * wuSingularSeries N /
          log ((N : ℝ) ^ truncatedSixthLowerAlpha)) - 1| ≤ η := by
  have hα := truncatedSixthLower_parameters.1
  have hlocal := eventually_localSieveProduct_relative (1 / truncatedSixthLowerAlpha) η
    (by positivity) hη
  have ht := ((tendsto_rpow_atTop hα).comp tendsto_natCast_atTop_atTop).eventually hlocal
  filter_upwards [ht, eventually_ge_atTop (1 : ℕ)] with N hN hN1 he
  have hN0 : (0 : ℝ) ≤ N := by positivity
  apply hN N (by omega) he
  change (N : ℝ) ≤ ((N : ℝ) ^ truncatedSixthLowerAlpha) ^ (1 / truncatedSixthLowerAlpha)
  rw [← rpow_mul hN0, mul_one_div_cancel hα.ne', rpow_one]

theorem truncatedSixthLower_normalized_main_le {δ η : ℝ}
    (hδ : 0 ≤ δ) (hη : 0 < η) (hηhi : η ≤ 1) :
    ∀ᶠ N : ℕ in atTop, Even N →
      ∀ S : Finset (ℕ × ℕ), S ⊆ truncatedSixthLowerPairs N δ →
      truncatedSixthLowerNormalizedMain N δ η S ≤
        truncatedSixthLowerClassicalMain N δ (exp eulerMascheroniConstant * η / 2) S := by
  filter_upwards [truncatedSixthLower_local_relative hη,
    eventually_ge_atTop (4 : ℕ)] with N hlocal hN he S hS
  have hN0 : 0 < N := by omega
  have hNR : (0 : ℝ) < N := by exact_mod_cast hN0
  have hα := truncatedSixthLower_parameters.1
  have hlogN : 0 < log (N : ℝ) := log_pos (by exact_mod_cast (show 1 < N by omega))
  have hlogz : 0 < log ((N : ℝ) ^ truncatedSixthLowerAlpha) := by
    rw [log_rpow hNR]
    positivity
  unfold truncatedSixthLowerNormalizedMain truncatedSixthLowerClassicalMain
  apply sum_le_sum
  intro t ht
  have hs := truncatedSixthLower_prime_s_bounds (by omega) hδ (hS ht)
  let s := truncatedSixthLowerPrimeS N δ t
  let l := log ((N : ℝ) ^ truncatedSixthLowerC δ / (t.1 * t.2 : ℕ))
  have hsl : s * log ((N : ℝ) ^ truncatedSixthLowerAlpha) = l :=
    div_mul_cancel₀ _ hlogz.ne'
  have hl : 0 < l := by
    rw [← hsl]
    exact mul_pos (by dsimp [s]; linarith [hs.1]) hlogz
  have hM : 2 * s * wuSingularSeries N / (exp eulerMascheroniConstant * l) =
      2 * exp (-eulerMascheroniConstant) * wuSingularSeries N /
        log ((N : ℝ) ^ truncatedSixthLowerAlpha) := by
    rw [exp_neg]
    dsimp [s, truncatedSixthLowerPrimeS]
    change 2 * (l / log ((N : ℝ) ^ truncatedSixthLowerAlpha)) * wuSingularSeries N /
      (exp eulerMascheroniConstant * l) = _
    field_simp
  have hV := hlocal he
  rw [← hM] at hV
  have hbudget := canonical_lower_bounded_normalization_budget hs.1
    (by linarith [hs.2]) (wuSingularSeries_pos N hN0) hl hη.le hηhi hV
  have hX : 0 ≤ logarithmicIntegral N / (Nat.totient (t.1 * t.2) : ℝ) :=
    div_nonneg (MathlibNt.SieveTheory.LiuWeight.liuLogarithmicIntegral_nonneg 0
      le_rfl (by exact_mod_cast (show 2 ≤ N by omega))) (Nat.cast_nonneg _)
  have h := mul_le_mul_of_nonneg_left hbudget hX
  change (logarithmicIntegral N / (Nat.totient (t.1 * t.2) : ℝ)) *
    ((wuLowerCoefficient s - 15 * η) * (4 * wuSingularSeries N / l)) ≤ _ at h
  calc
    _ = (logarithmicIntegral N / (Nat.totient (t.1 * t.2) : ℝ)) *
        ((wuLowerCoefficient s - 15 * η) * (4 * wuSingularSeries N / l)) := by
      dsimp [s, l, truncatedSixthLowerClassicalTheta]
      ring
    _ ≤ _ := h

theorem truncatedSixthLower_normalized_masked {δ η A : ℝ}
    (hδ : 0 < δ) (hη : 0 < η) (hηhi : η ≤ 1) (hA : 0 < A) :
    ∃ C : ℝ, 0 < C ∧ ∃ T : ℕ, 4 ≤ T ∧ ∀ N : ℕ, T ≤ N → Even N →
      ∀ S : Finset (ℕ × ℕ), S ⊆ truncatedSixthLowerPairs N δ →
        truncatedSixthLowerNormalizedMain N δ η S - C * (N : ℝ) / log N ^ A ≤
          ∑ t ∈ S, (sieveCount N (t.1 * t.2) N
            ((N : ℝ) ^ truncatedSixthLowerAlpha) : ℝ) := by
  obtain ⟨C, hC, T, hT4, hT⟩ := truncatedSixthLower_classical_masked hδ
    (show 0 < exp eulerMascheroniConstant * η / 2 by positivity) hA
  obtain ⟨T1, hT1⟩ := eventually_atTop.mp
    (truncatedSixthLower_normalized_main_le hδ.le hη hηhi)
  refine ⟨C, hC, max T T1, hT4.trans (le_max_left _ _), ?_⟩
  intro N hN he S hS
  exact (sub_le_sub_right (hT1 N ((le_max_right _ _).trans hN) he S hS) _).trans
    (hT N ((le_max_left _ _).trans hN) he S hS)

end Wu2008DoubleSieve

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.CoefficientRecurrence

namespace Wu2008DoubleSieve

open Set Real MeasureTheory

open scoped Interval

open MathlibNt.SieveTheory.JurkatRichert1965ChenGammaOneQOne

theorem wuUpperCoefficient_div {t : ℝ} (ht : t ≠ 0) :
    wuUpperCoefficient t / t =
      jr1965F t / (2 * exp eulerMascheroniConstant) := by
  unfold wuUpperCoefficient
  field_simp

theorem wuLowerCoefficient_div {t : ℝ} (ht : t ≠ 0) :
    wuLowerCoefficient t / t =
      jr1965f t / (2 * exp eulerMascheroniConstant) := by
  unfold wuLowerCoefficient
  field_simp

theorem wuLowerCoefficient_sub_eq_integral {s s' : ℝ}
    (hs : 2 ≤ s) (hss' : s ≤ s') :
    wuLowerCoefficient s' - wuLowerCoefficient s =
      ∫ t in (s - 1)..(s' - 1), wuUpperCoefficient t / t := by
  have hrec := jr1965f_integral_recurrence hs hss'
  rw [intervalIntegral.integral_comp_sub_right] at hrec
  calc
    _ = (∫ t in (s - 1)..(s' - 1), jr1965F t) /
        (2 * exp eulerMascheroniConstant) := by
      unfold wuLowerCoefficient
      rw [hrec]
      ring
    _ = ∫ t in (s - 1)..(s' - 1),
        jr1965F t / (2 * exp eulerMascheroniConstant) := by
      rw [intervalIntegral.integral_div]
    _ = _ := by
      apply intervalIntegral.integral_congr
      intro t ht
      rw [uIcc_of_le (by linarith : s - 1 ≤ s' - 1)] at ht
      exact (wuUpperCoefficient_div (by linarith [ht.1])).symm

theorem wuUpperCoefficient_sub_eq_integral {s s' : ℝ}
    (hs : 2 ≤ s) (hss' : s ≤ s') :
    wuUpperCoefficient s' - wuUpperCoefficient s =
      ∫ t in (s - 1)..(s' - 1), wuLowerCoefficient t / t := by
  have hrec := jr1965F_integral_recurrence hs hss'
  rw [intervalIntegral.integral_comp_sub_right] at hrec
  calc
    _ = (∫ t in (s - 1)..(s' - 1), jr1965f t) /
        (2 * exp eulerMascheroniConstant) := by
      unfold wuUpperCoefficient
      rw [hrec]
      ring
    _ = ∫ t in (s - 1)..(s' - 1),
        jr1965f t / (2 * exp eulerMascheroniConstant) := by
      rw [intervalIntegral.integral_div]
    _ = _ := by
      apply intervalIntegral.integral_congr
      intro t ht
      rw [uIcc_of_le (by linarith : s - 1 ≤ s' - 1)] at ht
      exact (wuLowerCoefficient_div (by linarith [ht.1])).symm

theorem wuUpperCoefficient_div_intervalIntegrable {a b : ℝ}
    (ha : 0 < a) (hab : a ≤ b) :
    IntervalIntegrable (fun t => wuUpperCoefficient t / t) volume a b := by
  apply ContinuousOn.intervalIntegrable
  apply (continuousOn_wuUpperCoefficient.mono ?_).div continuousOn_id ?_
  · intro t ht
    rw [uIcc_of_le hab] at ht
    exact ha.trans_le ht.1
  · intro t ht
    rw [uIcc_of_le hab] at ht
    exact (ha.trans_le ht.1).ne'

theorem wuLowerCoefficient_div_intervalIntegrable {a b : ℝ}
    (ha : 0 < a) (hab : a ≤ b) :
    IntervalIntegrable (fun t => wuLowerCoefficient t / t) volume a b := by
  apply ContinuousOn.intervalIntegrable
  apply (continuousOn_wuLowerCoefficient.mono ?_).div continuousOn_id ?_
  · intro t ht
    rw [uIcc_of_le hab] at ht
    exact ha.trans_le ht.1
  · intro t ht
    rw [uIcc_of_le hab] at ht
    exact (ha.trans_le ht.1).ne'

end Wu2008DoubleSieve

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.PrimeCoefficientIntegral

namespace Wu2008DoubleSieve

open Finset Set Filter Real MeasureTheory

open scoped Classical Topology Interval

open AnalyticNumberTheory.LargeSieve.Bombieri1965Richert418

open MathlibNt.SieveTheory.JurkatRichert1965ChenGammaOneQOne

noncomputable def wuEffectiveCoefficient (upper : Bool) (k : ℕ) (δ : ℝ)
    (N0 : ℕ) (t : ℝ) : ℝ :=
  if upper then wuUpperCoefficient t - wuImprovementAt upper k δ t N0
  else wuLowerCoefficient t + wuImprovementAt upper k δ t N0

theorem wuEffectiveCoefficient_uniform_monotone_bound (upper : Bool)
    (k : ℕ) (hk : 1 ≤ k) {δ : ℝ} (hδ : 0 < δ) (hδhi : δ < 1 / 2) :
    ∀ᶠ N0 : ℕ in atTop,
      MonotoneOn (wuEffectiveCoefficient upper k δ N0) (Icc 1 10) ∧
      ∀ t ∈ Icc (1 : ℝ) 10, |wuEffectiveCoefficient upper k δ N0 t| ≤ 110 := by
  filter_upwards [wu_effective_threshold_uniform_monotone upper k hk hδ hδhi,
    wuImprovementAt_uniform_div_norm_bound upper k hk hδ hδhi] with N0 hm hb
  refine ⟨hm, ?_⟩
  intro t ht
  have ht0 : 0 < t := by linarith [ht.1]
  have hI : |wuImprovementAt upper k δ t N0| ≤ 100 := by
    have h := hb t ht.1 ht.2
    rw [Real.norm_eq_abs, abs_div, abs_of_pos ht0] at h
    have := (div_le_iff₀ ht0).mp h
    linarith [ht.2]
  have hA0 : 0 ≤ wuUpperCoefficient t :=
    div_nonneg (mul_nonneg ht0.le
      ((jr1965f_nonneg ht0).trans (jr1965f_lt_jr1965F ht0).le)) (by positivity)
  have hA : wuUpperCoefficient t ≤ 10 := by
    unfold wuUpperCoefficient
    apply (div_le_iff₀ (by positivity : 0 < 2 * exp eulerMascheroniConstant)).2
    have hf := mul_le_mul_of_nonneg_left (jr1965F_le_delayConstant ht.1) ht0.le
    unfold jr1965DelayConstant at hf
    nlinarith [exp_pos eulerMascheroniConstant, ht.2]
  have ha0 : 0 ≤ wuLowerCoefficient t :=
    div_nonneg (mul_nonneg ht0.le (jr1965f_nonneg ht0)) (by positivity)
  have ha : wuLowerCoefficient t ≤ 10 := by
    apply le_trans _ hA
    unfold wuLowerCoefficient wuUpperCoefficient
    gcongr
    exact (jr1965f_lt_jr1965F ht0).le
  cases upper
  · exact (abs_add_le _ _).trans (by
      rw [abs_of_nonneg ha0]
      change wuLowerCoefficient t + |wuImprovementAt false k δ t N0| ≤ 110
      linarith)
  · exact (abs_sub _ _).trans (by
      rw [abs_of_nonneg hA0]
      change wuUpperCoefficient t + |wuImprovementAt true k δ t N0| ≤ 110
      linarith)

noncomputable def wuPrimeCoefficientWeight (f : ℝ → ℝ) (q : ℝ) (p : ℕ) : ℝ :=
  f (log q / log p - 1) / (((p : ℝ) - 2) * (1 - log p / log q))

noncomputable def primeWeightVariation (w : ℕ → ℝ) (a b : ℕ) : ℝ :=
  |w (a + 1)| + |w (b + 1)| +
    ∑ n ∈ Finset.Ico (a + 1) (b + 1), |w (n + 1) - w n|

private theorem wu479_prefix_card_increment (n : ℕ) :
    ((boxPrimePrefix (n + 1)).card : ℝ) - (boxPrimePrefix n).card =
      if (n + 1).Prime then 1 else 0 := by
  have hn : n + 1 ∉ boxPrimePrefix n := by
    simp only [mem_boxPrimePrefix]
    omega
  have he : boxPrimePrefix (n + 1) =
      if (n + 1).Prime then insert (n + 1) (boxPrimePrefix n) else boxPrimePrefix n := by
    ext p
    by_cases h : (n + 1).Prime
    · rw [ite_eq_left h]
      simp only [Finset.mem_insert, mem_boxPrimePrefix]
      constructor
      · intro hp
        by_cases he : p = n + 1
        · exact Or.inl he
        · exact Or.inr ⟨hp.1, by omega⟩
      · rintro (rfl | hp)
        · exact ⟨h, le_rfl⟩
        · exact ⟨hp.1, by omega⟩
    · rw [ite_eq_right h]
      simp only [mem_boxPrimePrefix]
      constructor
      · intro hp
        refine ⟨hp.1, ?_⟩
        by_contra hn'
        have he : p = n + 1 := by omega
        exact h (he ▸ hp.1)
      · intro hp
        exact ⟨hp.1, by omega⟩
  rw [he]
  split_ifs
  · rw [card_insert_of_notMem hn]
    push_cast
    ring
  · ring

private theorem wu479_abel_error_bound (e w : ℕ → ℝ) {a b : ℕ} (hab : a ≤ b)
    {E : ℝ} (he : ∀ n ∈ Finset.Icc a b, |e n| ≤ E) :
    |∑ n ∈ Finset.Ico a b, (e (n + 1) - e n) * w (n + 1)| ≤
      E * primeWeightVariation w a b := by
  have h := MathlibNt.SieveTheory.SwitchingPrinciple.finiteAbelIdentity
    (fun n => -e n) (fun n => w (n + 1)) a b hab
  simp only [neg_sub_neg] at h
  rw [h]
  have hend :
      |(-e a) * w (a + 1) - (-e b) * w (b + 1)| ≤
        E * |w (a + 1)| + E * |w (b + 1)| := by
    apply (abs_sub _ _).trans
    simp only [abs_mul, abs_neg]
    exact add_le_add
      (mul_le_mul_of_nonneg_right (he a (mem_Icc.mpr ⟨le_rfl, hab⟩)) (abs_nonneg _))
      (mul_le_mul_of_nonneg_right (he b (mem_Icc.mpr ⟨hab, le_rfl⟩)) (abs_nonneg _))
  have hsum :
      |∑ n ∈ Finset.Ico (a + 1) (b + 1),
        (-e n) * (w (n + 1) - w (n - 1 + 1))| ≤
      E * ∑ n ∈ Finset.Ico (a + 1) (b + 1), |w (n + 1) - w n| := by
    apply (abs_sum_le_sum_abs _ _).trans
    rw [mul_sum]
    apply sum_le_sum
    intro n hn
    have hn' := mem_Ico.mp hn
    rw [Nat.sub_add_cancel (by omega : 1 ≤ n), abs_mul, abs_neg]
    exact mul_le_mul_of_nonneg_right (he n (mem_Icc.mpr ⟨by omega, by omega⟩))
      (abs_nonneg _)
  calc
    _ ≤ |(-e a) * w (a + 1) - (-e b) * w (b + 1)| +
        |∑ n ∈ Finset.Ico (a + 1) (b + 1),
          (-e n) * (w (n + 1) - w (n - 1 + 1))| := abs_add_le _ _
    _ ≤ _ := by
      unfold primeWeightVariation
      nlinarith [hend, hsum]

theorem primeWeight_trueLi_quadrature (A : ℝ) (hA : 0 < A) :
    ∃ C : ℝ, 0 < C ∧ ∃ X0 : ℕ, ∀ X : ℕ, X0 ≤ X →
      ∀ a b : ℕ, 2 ≤ a → a ≤ b → b ≤ X → ∀ w : ℕ → ℝ,
        |(∑ n ∈ (Finset.Ico a b).filter (fun n => (n + 1).Prime), w (n + 1)) -
          ∑ n ∈ Finset.Ico a b,
            (logarithmicIntegral (n + 1) - logarithmicIntegral n) * w (n + 1)| ≤
          (C * (X : ℝ) / log X ^ A) * primeWeightVariation w a b := by
  obtain ⟨C, hC, X0, hPNT⟩ := boxPrimePrefix_trueLi A hA
  refine ⟨C, hC, X0, ?_⟩
  intro X hX a b ha hab hb w
  let e : ℕ → ℝ := fun n => (boxPrimePrefix n).card - logarithmicIntegral n
  have he : ∀ n ∈ Finset.Icc a b, |e n| ≤ C * (X : ℝ) / log X ^ A := by
    intro n hn
    exact hPNT X hX n (ha.trans (mem_Icc.mp hn).1) ((mem_Icc.mp hn).2.trans hb)
  have h := wu479_abel_error_bound e w hab he
  convert h using 1
  congr 1
  rw [sum_filter, ← sum_sub_distrib]
  apply sum_congr rfl
  intro n _
  dsimp [e]
  have hn := wu479_prefix_card_increment n
  push_cast
  split_ifs with hp
  · rw [ite_eq_left hp] at hn
    have := congrArg (fun x : ℝ => x * w (n + 1)) hn
    nlinarith only [this]
  · rw [ite_eq_right hp] at hn
    have := congrArg (fun x : ℝ => x * w (n + 1)) hn
    nlinarith only [this]

end Wu2008DoubleSieve

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.PrimeCoefficientIntegralVariation

namespace Wu2008DoubleSieve

open Finset Set Filter Real

open scoped Classical Topology

open AnalyticNumberTheory.LargeSieve.Bombieri1965Richert418

private theorem wu501_sum_forward_sub (u : ℕ → ℝ) {a b : ℕ} (hab : a ≤ b) :
    ∑ n ∈ Finset.Ico a b, (u n - u (n + 1)) = u a - u b := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ b hab ih =>
    rw [Finset.sum_Ico_succ_top hab, ih]
    ring

theorem primeWeightVariation_mul_le {u v : ℕ → ℝ} {a b : ℕ} (hab : a ≤ b)
    (hu : AntitoneOn u (Set.Icc (a + 1) (b + 1)))
    (hv : AntitoneOn v (Set.Icc (a + 1) (b + 1)))
    {B : ℝ} (hB : 0 ≤ B)
    (hub : ∀ n ∈ Set.Icc (a + 1) (b + 1), |u n| ≤ B)
    (hv0 : ∀ n ∈ Set.Icc (a + 1) (b + 1), 0 ≤ v n) :
    primeWeightVariation (fun n => u n * v n) a b ≤ 5 * B * v (a + 1) := by
  have hleft : a + 1 ∈ Set.Icc (a + 1) (b + 1) := ⟨le_rfl, by omega⟩
  have hright : b + 1 ∈ Set.Icc (a + 1) (b + 1) := ⟨by omega, le_rfl⟩
  have hvl := hv0 _ hleft
  have hvr := hv0 _ hright
  have hvrl := hv hleft hright (by omega)
  have hsum :
      (∑ n ∈ Finset.Ico (a + 1) (b + 1),
        |u (n + 1) * v (n + 1) - u n * v n|) ≤
      v (a + 1) * (u (a + 1) - u (b + 1)) +
        B * (v (a + 1) - v (b + 1)) := by
    calc
      _ ≤ ∑ n ∈ Finset.Ico (a + 1) (b + 1),
          (v (a + 1) * (u n - u (n + 1)) + B * (v n - v (n + 1))) := by
        apply Finset.sum_le_sum
        intro n hn
        have hn' := Finset.mem_Ico.mp hn
        have hn0 : n ∈ Set.Icc (a + 1) (b + 1) := ⟨hn'.1, hn'.2.le⟩
        have hn1 : n + 1 ∈ Set.Icc (a + 1) (b + 1) := ⟨by omega, by omega⟩
        have hun := hu hn0 hn1 (by omega)
        have hvn := hv hn0 hn1 (by omega)
        have hvln := hv hleft hn1 (by omega)
        have heq : u (n + 1) * v (n + 1) - u n * v n =
            (u (n + 1) - u n) * v (n + 1) + u n * (v (n + 1) - v n) := by ring
        rw [heq]
        calc
          _ ≤ |(u (n + 1) - u n) * v (n + 1)| +
              |u n * (v (n + 1) - v n)| := abs_add_le _ _
          _ = (u n - u (n + 1)) * v (n + 1) +
              |u n| * (v n - v (n + 1)) := by
            rw [abs_mul, abs_mul, abs_of_nonneg (hv0 _ hn1),
              abs_of_nonpos (sub_nonpos.mpr hun), abs_of_nonpos (sub_nonpos.mpr hvn)]
            ring
          _ ≤ _ := by
            have h1 := mul_le_mul_of_nonneg_left hvln (sub_nonneg.mpr hun)
            have h2 := mul_le_mul_of_nonneg_right (hub n hn0) (sub_nonneg.mpr hvn)
            nlinarith only [h1, h2]
      _ = _ := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
          wu501_sum_forward_sub u (by omega), wu501_sum_forward_sub v (by omega)]
  have hends : |u (a + 1) * v (a + 1)| + |u (b + 1) * v (b + 1)| ≤
      2 * B * v (a + 1) := by
    rw [abs_mul, abs_mul, abs_of_nonneg hvl, abs_of_nonneg hvr]
    have h1 := mul_le_mul_of_nonneg_right (hub _ hleft) hvl
    have h2 := mul_le_mul_of_nonneg_right (hub _ hright) hvr
    have h3 := mul_le_mul_of_nonneg_left hvrl hB
    linarith
  have hub1 := (abs_le.mp (hub _ hleft)).2
  have hub2 := (abs_le.mp (hub _ hright)).1
  have hcoef : v (a + 1) * (u (a + 1) - u (b + 1)) ≤
      2 * B * v (a + 1) := by nlinarith
  have hlast : B * (v (a + 1) - v (b + 1)) ≤ B * v (a + 1) := by
    nlinarith
  unfold primeWeightVariation
  linarith

theorem wuPrimeKernel_le {q p r : ℝ} (hq : 1 < q) (hlogq : 2 ≤ log q)
    (hp : 4 ≤ p) (hpr : p ≤ r) (hr : r ≤ q ^ (1 / 2 : ℝ)) :
    0 ≤ 1 / ((r - 2) * (1 - log r / log q)) ∧
      1 / ((r - 2) * (1 - log r / log q)) ≤
        1 / ((p - 2) * (1 - log p / log q)) := by
  have hp0 : 0 < p := by linarith
  have hr0 : 0 < r := hp0.trans_le hpr
  have hlq : 0 < log q := log_pos hq
  have hrhalf := reboxing_log_ratio_half hq hr0 hr
  have hphalf := reboxing_log_ratio_half hq hp0 (hpr.trans hr)
  have hdenp : 0 < (p - 2) * (1 - log p / log q) :=
    mul_pos (by linarith) (by linarith)
  have hdenr : 0 < (r - 2) * (1 - log r / log q) :=
    mul_pos (by linarith) (by linarith)
  refine ⟨by positivity, one_div_le_one_div_of_le hdenp ?_⟩
  have hlog := log_le_sub_one_of_pos (div_pos hr0 hp0)
  rw [log_div hr0.ne' hp0.ne'] at hlog
  have hlog' : (log r - log p) * p ≤ r - p := by
    have := (le_div_iff₀ hp0).mp (show log r - log p ≤ (r - p) / p by
      convert hlog using 1; field_simp)
    exact this
  have hlognonneg : 0 ≤ log r - log p := sub_nonneg.mpr (log_le_log hp0 hpr)
  have hlog'' : (p - 2) * (log r - log p) ≤ r - p := by nlinarith
  have hhalf : (r - p) * (log q - log r) ≥ (r - p) * (log q / 2) := by
    have hrlog : log r ≤ log q / 2 :=
      (div_le_iff₀ hlq).mp (by linarith : log r / log q ≤ 1 / 2) |>.trans_eq (by ring)
    exact mul_le_mul_of_nonneg_left (by linarith) (sub_nonneg.mpr hpr)
  have hprod : r - p ≤ (r - p) * (log q / 2) := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hpr) (show 0 ≤ log q - 2 by linarith)]
  apply (mul_le_mul_iff_left₀ hlq).mp
  field_simp
  nlinarith only [hlog'', hhalf, hprod]

theorem wuPrimeCoefficientWeight_variation_le {f : ℝ → ℝ} {q B : ℝ}
    (hf : MonotoneOn f (Set.Icc 1 10))
    (hB : 0 ≤ B) (hfb : ∀ t ∈ Set.Icc (1 : ℝ) 10, |f t| ≤ B)
    {a b : ℕ} (ha : 3 ≤ a) (hab : a ≤ b) (hq : 1 < q) (hlogq : 2 ≤ log q)
    (hb : ((b + 1 : ℕ) : ℝ) ≤ q ^ (1 / 2 : ℝ))
    (haq : log q / log (a + 1 : ℕ) - 1 ≤ 10) :
    primeWeightVariation (wuPrimeCoefficientWeight f q) a b ≤
      20 * B / (a + 1 : ℕ) := by
  let u : ℕ → ℝ := fun n => f (log q / log n - 1)
  let v : ℕ → ℝ := fun n => 1 / (((n : ℝ) - 2) * (1 - log n / log q))
  have hlarge (n : ℕ) (hn : n ∈ Set.Icc (a + 1) (b + 1)) : (4 : ℝ) ≤ n := by
    have := hn.1
    exact_mod_cast (show 4 ≤ n by omega)
  have hlog (n : ℕ) (hn : n ∈ Set.Icc (a + 1) (b + 1)) : 0 < log (n : ℝ) :=
    log_pos (by linarith [hlarge n hn])
  have hlq : 0 < log q := log_pos hq
  have hanti : AntitoneOn (fun n : ℕ => log q / log n - 1)
      (Set.Icc (a + 1) (b + 1)) := by
    intro n hn m _ hnm
    have hlognm : log (n : ℝ) ≤ log (m : ℝ) :=
      log_le_log (by linarith [hlarge n hn]) (by exact_mod_cast hnm)
    exact sub_le_sub_right (div_le_div_of_nonneg_left hlq.le (hlog n hn) hlognm) 1
  have hleft : a + 1 ∈ Set.Icc (a + 1) (b + 1) := ⟨le_rfl, by omega⟩
  have hdomain (n : ℕ) (hn : n ∈ Set.Icc (a + 1) (b + 1)) :
      log q / log n - 1 ∈ Set.Icc (1 : ℝ) 10 := by
    refine ⟨?_, (hanti hleft hn hn.1).trans haq⟩
    have hnq : (n : ℝ) ≤ q ^ (1 / 2 : ℝ) :=
      (by exact_mod_cast hn.2 : (n : ℝ) ≤ (b + 1 : ℕ)).trans hb
    have hln := log_le_log (by linarith [hlarge n hn] : (0 : ℝ) < n) hnq
    rw [log_rpow (by linarith : 0 < q)] at hln
    have : 2 ≤ log q / log n := (le_div_iff₀ (hlog n hn)).2 (by linarith)
    linarith
  have hu : AntitoneOn u (Set.Icc (a + 1) (b + 1)) := by
    intro n hn m hm hnm
    exact hf (hdomain m hm) (hdomain n hn) (hanti hn hm hnm)
  have hv : AntitoneOn v (Set.Icc (a + 1) (b + 1)) := by
    intro n hn m hm hnm
    exact (wuPrimeKernel_le hq hlogq (hlarge n hn) (by exact_mod_cast hnm)
      ((by exact_mod_cast hm.2 : (m : ℝ) ≤ (b + 1 : ℕ)).trans hb)).2
  have hv0 : ∀ n ∈ Set.Icc (a + 1) (b + 1), 0 ≤ v n := by
    intro n hn
    exact (wuPrimeKernel_le hq hlogq (hlarge n hn) le_rfl
      ((by exact_mod_cast hn.2 : (n : ℝ) ≤ (b + 1 : ℕ)).trans hb)).1
  have hvar := primeWeightVariation_mul_le hab hu hv hB
    (fun n hn => hfb _ (hdomain n hn)) hv0
  have hvleft : v (a + 1) ≤ 4 / (a + 1 : ℕ) :=
    (reboxing_prime_weight_le_four_div hq (hlarge _ hleft)
      ((by exact_mod_cast hleft.2 : ((a + 1 : ℕ) : ℝ) ≤ (b + 1 : ℕ)).trans hb)).2
  have heq : wuPrimeCoefficientWeight f q = fun n => u n * v n := by
    funext n
    unfold wuPrimeCoefficientWeight u v
    ring
  rw [heq]
  apply hvar.trans
  have hmul := mul_le_mul_of_nonneg_left hvleft (show 0 ≤ 5 * B by positivity)
  convert hmul using 1; ring

theorem primeCoefficient_trueLi_quadrature (A : ℝ) (hA : 0 < A) :
    ∃ C : ℝ, 0 < C ∧ ∃ X0 : ℕ, ∀ X : ℕ, X0 ≤ X →
      ∀ (f : ℝ → ℝ) (B q : ℝ), MonotoneOn f (Set.Icc 1 10) →
        0 ≤ B → (∀ t ∈ Set.Icc (1 : ℝ) 10, |f t| ≤ B) →
      ∀ a b : ℕ, 3 ≤ a → a ≤ b → b ≤ X → 1 < q → 2 ≤ log q →
        ((b + 1 : ℕ) : ℝ) ≤ q ^ (1 / 2 : ℝ) →
        log q / log (a + 1 : ℕ) - 1 ≤ 10 →
        |(∑ n ∈ (Finset.Ico a b).filter (fun n => (n + 1).Prime),
            wuPrimeCoefficientWeight f q (n + 1)) -
          ∑ n ∈ Finset.Ico a b,
            (logarithmicIntegral (n + 1) - logarithmicIntegral n) *
              wuPrimeCoefficientWeight f q (n + 1)| ≤
          (C * (X : ℝ) / log X ^ A) * (20 * B / (a + 1 : ℕ)) := by
  obtain ⟨C, hC, X0, hPNT⟩ := primeWeight_trueLi_quadrature A hA
  refine ⟨C, hC, X0, ?_⟩
  intro X hX f B q hf hB hfb a b ha hab hb hq hlq hqb haq
  have hE : 0 ≤ C * (X : ℝ) / log X ^ A := by
    have hX1 : (1 : ℝ) ≤ X := by exact_mod_cast (show 1 ≤ X by omega)
    exact div_nonneg (mul_nonneg hC.le (Nat.cast_nonneg X))
      (rpow_nonneg (log_nonneg hX1) A)
  exact (hPNT X hX a b (by omega) hab hb (wuPrimeCoefficientWeight f q)).trans
    (mul_le_mul_of_nonneg_left
      (wuPrimeCoefficientWeight_variation_le hf hB hfb ha hab hq hlq hqb haq) hE)

end Wu2008DoubleSieve

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.PrimeCoefficientIntegralBounds

namespace Wu2008DoubleSieve

open Set Filter Real

open scoped Topology

open MathlibNt.SieveTheory.JurkatRichert1965ChenGammaOneQOne

theorem wuEffectiveCoefficient_uniform_signed_bounds (upper : Bool)
    (k : ℕ) (hk : 1 ≤ k) {δ : ℝ} (hδ : 0 < δ) (hδhi : δ < 1 / 2) :
    ∀ᶠ N0 : ℕ in atTop, ∀ t ∈ Icc (1 : ℝ) 10,
      if upper then
        0 ≤ wuEffectiveCoefficient upper k δ N0 t ∧
          wuEffectiveCoefficient upper k δ N0 t ≤ 11
      else
        -1 ≤ wuEffectiveCoefficient upper k δ N0 t ∧
          wuEffectiveCoefficient upper k δ N0 t ≤ 10 := by
  filter_upwards [wuImprovementAt_uniform_eventually_attained upper k hk hδ hδhi]
    with N0 hN0
  intro t ht
  have ht0 : 0 < t := by linarith [ht.1]
  have hmem : wuImprovementAt upper k δ t N0 ∈ wuEventualImprovements upper k δ t :=
    ⟨N0, (hN0 t ht.1 ht.2).2.1⟩
  have hlow := (hN0 t ht.1 ht.2).2.2
  have ha : 0 ≤ wuLowerCoefficient t :=
    div_nonneg (mul_nonneg ht0.le (jr1965f_nonneg ht0)) (by positivity)
  have hA : wuUpperCoefficient t ≤ 10 := by
    unfold wuUpperCoefficient
    apply (div_le_iff₀ (by positivity : 0 < 2 * exp eulerMascheroniConstant)).2
    have hf := mul_le_mul_of_nonneg_left (jr1965F_le_delayConstant ht.1) ht0.le
    unfold jr1965DelayConstant at hf
    nlinarith [exp_pos eulerMascheroniConstant, ht.2]
  cases upper
  · have hup := wuEventualImprovements_lower_le hδ hδhi ht.1 ht.2 hmem
    change -1 ≤ wuLowerCoefficient t + wuImprovementAt false k δ t N0 ∧
      wuLowerCoefficient t + wuImprovementAt false k δ t N0 ≤ 10
    constructor <;> linarith
  · have hup := wuEventualImprovements_upper_le hδhi hmem
    change 0 ≤ wuUpperCoefficient t - wuImprovementAt true k δ t N0 ∧
      wuUpperCoefficient t - wuImprovementAt true k δ t N0 ≤ 11
    constructor <;> linarith

theorem wuEffectiveCoefficient_uniform_abs_le_eleven (upper : Bool)
    (k : ℕ) (hk : 1 ≤ k) {δ : ℝ} (hδ : 0 < δ) (hδhi : δ < 1 / 2) :
    ∀ᶠ N0 : ℕ in atTop, ∀ t ∈ Icc (1 : ℝ) 10,
      |wuEffectiveCoefficient upper k δ N0 t| ≤ 11 := by
  filter_upwards [wuEffectiveCoefficient_uniform_signed_bounds upper k hk hδ hδhi]
    with N0 hN0
  intro t ht
  have h := hN0 t ht
  apply abs_le.mpr
  cases upper <;> simp only [Bool.false_eq_true, ite_false, ite_true] at h <;>
    constructor <;> linarith

end Wu2008DoubleSieve

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.PrimeCoefficientIntegralGlobal

namespace Wu2008DoubleSieve

open Finset Set Filter Real

open scoped Classical Topology

open AnalyticNumberTheory.LargeSieve.Bombieri1965Richert418

noncomputable def primeCoefficientQuadratureError (f : ℝ → ℝ) (q : ℝ)
    (a b : ℕ) : ℝ :=
  (∑ n ∈ (Finset.Ico a b).filter (fun n => (n + 1).Prime),
    wuPrimeCoefficientWeight f q (n + 1)) -
  ∑ n ∈ Finset.Ico a b,
    (logarithmicIntegral (n + 1) - logarithmicIntegral n) *
      wuPrimeCoefficientWeight f q (n + 1)

theorem primeCoefficientQuadratureError_add (f : ℝ → ℝ) (q : ℝ)
    {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c) :
    primeCoefficientQuadratureError f q a b +
      primeCoefficientQuadratureError f q b c =
        primeCoefficientQuadratureError f q a c := by
  unfold primeCoefficientQuadratureError
  simp only [Finset.sum_filter, ← Finset.sum_sub_distrib]
  exact Finset.sum_Ico_consecutive _ hab hbc

private theorem wu502_doubling_block_budget {C B : ℝ} (hC : 0 ≤ C) (hB : 0 ≤ B)
    {a : ℕ} (ha : 3 ≤ a) :
    (C * (2 * a : ℕ) / log (2 * a : ℕ) ^ (2 : ℝ)) * (20 * B / (a + 1 : ℕ)) ≤
      (40 * B * C / log 2) * (1 / log (a : ℝ) - 1 / log (2 * a : ℕ)) := by
  have ha0 : (0 : ℝ) < a := by exact_mod_cast (show 0 < a by omega)
  have hla : 0 < log (a : ℝ) := log_pos (by exact_mod_cast (show 1 < a by omega))
  have hl2 : 0 < log (2 : ℝ) := log_pos (by norm_num)
  have hle : log (a : ℝ) ≤ log ((2 * a : ℕ) : ℝ) :=
    log_le_log ha0 (by push_cast; linarith)
  have hlt : 0 < log ((2 * a : ℕ) : ℝ) := hla.trans_le hle
  have hlog : log ((2 * a : ℕ) : ℝ) = log 2 + log (a : ℝ) := by
    push_cast
    rw [log_mul (by norm_num : (2 : ℝ) ≠ 0) ha0.ne']
  rw [show (2 : ℝ) = (2 : ℕ) by norm_num, rpow_natCast]
  calc
    _ ≤ (C * (2 * a : ℕ) / log (2 * a : ℕ) ^ 2) * (20 * B / (a : ℝ)) := by
      apply mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_left (by positivity) ha0 (by push_cast; linarith))
      positivity
    _ = 40 * B * C / log (2 * a : ℕ) ^ 2 := by
      push_cast
      field_simp
      ring
    _ ≤ 40 * B * C / (log (a : ℝ) * log (2 * a : ℕ)) := by
      apply div_le_div_of_nonneg_left (by positivity) (mul_pos hla hlt)
      nlinarith
    _ = _ := by
      rw [hlog]
      field_simp
      ring_nf

theorem primeCoefficient_global_trueLi_quadrature :
    ∃ C : ℝ, 0 < C ∧ ∃ X0 : ℕ, ∀ (f : ℝ → ℝ) (B q : ℝ),
      MonotoneOn f (Set.Icc 1 10) → 0 ≤ B →
      (∀ t ∈ Set.Icc (1 : ℝ) 10, |f t| ≤ B) →
      ∀ a b : ℕ, X0 ≤ a → 3 ≤ a → a ≤ b →
        1 < q → 2 ≤ log q →
        ((b + 1 : ℕ) : ℝ) ≤ q ^ (1 / 2 : ℝ) →
        log q / log (a + 1 : ℕ) - 1 ≤ 10 →
        |primeCoefficientQuadratureError f q a b| ≤ C * B / log (a : ℝ) := by
  obtain ⟨C, hC, X0, hPNT⟩ := primeCoefficient_trueLi_quadrature 2 (by norm_num)
  have hl2 : 0 < log (2 : ℝ) := log_pos (by norm_num)
  refine ⟨40 * C / log 2, by positivity, X0, ?_⟩
  intro f B q hf hB hfb a b hXa ha hab hq hlq hqb haq
  have ha0 : (0 : ℝ) < a := by exact_mod_cast (show 0 < a by omega)
  have hla : 0 < log (a : ℝ) := log_pos (by exact_mod_cast (show 1 < a by omega))
  let K : ℝ := 40 * B * C / log 2
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have harg (c : ℕ) (hac : a ≤ c) : log q / log (c + 1 : ℕ) - 1 ≤ 10 := by
    apply le_trans _ haq
    have halog : 0 < log (a + 1 : ℕ) :=
      log_pos (by exact_mod_cast (show 1 < a + 1 by omega))
    apply sub_le_sub_right
    apply div_le_div_of_nonneg_left (log_pos hq).le halog
    exact log_le_log (by exact_mod_cast (show 0 < a + 1 by omega))
      (by exact_mod_cast (show a + 1 ≤ c + 1 by omega))
  have hsteps : ∀ m : ℕ, ∀ z : ℕ, a ≤ z → z ≤ b → z ≤ 2 ^ m * a →
      |primeCoefficientQuadratureError f q a z| ≤
        K * (1 / log (a : ℝ) - 1 / log (2 ^ m * a : ℕ)) := by
    intro m
    induction m with
    | zero =>
      intro z haz _ hz
      simp only [pow_zero, one_mul] at hz
      have he : z = a := le_antisymm hz haz
      subst z
      simp [primeCoefficientQuadratureError]
    | succ m ih =>
      intro z haz hzb hz
      let c : ℕ := 2 ^ m * a
      have hac : a ≤ c := by
        have hp : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by norm_num)
        dsimp [c]
        nlinarith
      have hc3 : 3 ≤ c := ha.trans hac
      have hcx : X0 ≤ 2 * c := hXa.trans (hac.trans (by omega))
      have hc0 : (0 : ℝ) < c := by exact_mod_cast (show 0 < c by omega)
      have hlc : 0 < log (c : ℝ) := log_pos (by exact_mod_cast (show 1 < c by omega))
      have hnext : 2 ^ (m + 1) * a = 2 * c := by dsimp [c]; rw [pow_succ]; ring
      rw [hnext]
      have hlogstep : 1 / log (2 * c : ℕ) ≤ 1 / log (c : ℝ) :=
        one_div_le_one_div_of_le hlc
          (log_le_log hc0 (by push_cast; linarith))
      by_cases hzc : z ≤ c
      · have hi := ih z haz hzb hzc
        change _ ≤ K * (1 / log (a : ℝ) - 1 / log (c : ℝ)) at hi
        exact hi.trans (mul_le_mul_of_nonneg_left (by linarith) hK)
      · have hcz : c ≤ z := (lt_of_not_ge hzc).le
        have hcb : c ≤ b := hcz.trans hzb
        have hi := ih c hac hcb le_rfl
        change _ ≤ K * (1 / log (a : ℝ) - 1 / log (c : ℝ)) at hi
        have hz2c : z ≤ 2 * c := by rwa [hnext] at hz
        have hzbR : ((z + 1 : ℕ) : ℝ) ≤ (b + 1 : ℕ) := by
          exact_mod_cast (show z + 1 ≤ b + 1 by omega)
        have hlocal := hPNT (2 * c) hcx f B q hf hB hfb c z hc3 hcz hz2c hq hlq
          (hzbR.trans hqb) (harg c hac)
        change |primeCoefficientQuadratureError f q c z| ≤ _ at hlocal
        have hbudget := wu502_doubling_block_budget hC.le hB hc3
        change _ ≤ K * (1 / log (c : ℝ) - 1 / log (2 * c : ℕ)) at hbudget
        rw [← primeCoefficientQuadratureError_add f q hac hcz]
        exact (abs_add_le _ _).trans (by linarith [hi, hlocal.trans hbudget])
  have hpow : b ≤ 2 ^ b * a := by
    have hbpow := (Nat.lt_two_pow_self (n := b)).le
    have ha1 : 1 ≤ a := by omega
    nlinarith
  have hfinal := hsteps b b hab le_rfl hpow
  have hbig0 : 0 < log ((2 ^ b * a : ℕ) : ℝ) := by
    apply log_pos
    exact_mod_cast (show 1 < 2 ^ b * a by omega)
  have hdrop : K * (1 / log (a : ℝ) - 1 / log (2 ^ b * a : ℕ)) ≤
      K / log (a : ℝ) := by
    have : 0 ≤ 1 / log ((2 ^ b * a : ℕ) : ℝ) := by positivity
    calc
      _ ≤ K * (1 / log (a : ℝ)) :=
        mul_le_mul_of_nonneg_left (by linarith) hK
      _ = _ := by ring
  calc
    _ ≤ K / log (a : ℝ) := hfinal.trans hdrop
    _ = _ := by dsimp [K]; ring

end Wu2008DoubleSieve

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.PrimeCoefficientContinuous

namespace Wu2008DoubleSieve

open Finset Set Filter Real MeasureTheory

open scoped Classical Topology Interval

open AnalyticNumberTheory.LargeSieve.Bombieri1965Richert418

private theorem wu503_sum_real_forward_sub (u : ℝ → ℝ) {a b : ℕ} (hab : a ≤ b) :
    ∑ n ∈ Finset.Ico a b, (u n - u (n + 1)) = u a - u b := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ b hab ih =>
    rw [Finset.sum_Ico_succ_top hab, ih]
    push_cast
    ring

theorem antitone_product_right_quadrature
    {u v ρ : ℝ → ℝ} {a b : ℕ} (hab : a ≤ b)
    (hu : AntitoneOn u (Set.Icc (a : ℝ) b))
    (hv : AntitoneOn v (Set.Icc (a : ℝ) b))
    (hvc : ContinuousOn v (Set.Icc (a : ℝ) b))
    (hρc : ContinuousOn ρ (Set.Icc (a : ℝ) b))
    {B R : ℝ} (hB : 0 ≤ B) (hR : 0 ≤ R)
    (hub : ∀ x ∈ Set.Icc (a : ℝ) b, |u x| ≤ B)
    (hv0 : ∀ x ∈ Set.Icc (a : ℝ) b, 0 ≤ v x)
    (hρ : ∀ x ∈ Set.Icc (a : ℝ) b, 0 ≤ ρ x ∧ ρ x ≤ R) :
    |(∑ n ∈ Finset.Ico a b,
        (∫ x in (n : ℝ)..(n + 1 : ℕ), ρ x) * (u (n + 1) * v (n + 1))) -
      ∫ x in (a : ℝ)..b, u x * v x * ρ x| ≤ 3 * B * v a * R := by
  have habR : (a : ℝ) ≤ b := by exact_mod_cast hab
  have hui : IntervalIntegrable u volume (a : ℝ) b := by
    apply AntitoneOn.intervalIntegrable
    simpa only [uIcc_of_le habR] using hu
  have hvi : ContinuousOn v (uIcc (a : ℝ) b) := by
    simpa only [uIcc_of_le habR] using hvc
  have hρi : ContinuousOn ρ (uIcc (a : ℝ) b) := by
    simpa only [uIcc_of_le habR] using hρc
  have hi := (hui.mul_continuousOn hvi).mul_continuousOn hρi
  have hcell (n : ℕ) (hn : n ∈ Finset.Ico a b) :
      uIcc (n : ℝ) (n + 1 : ℕ) ⊆ Icc (a : ℝ) b := by
    rw [Set.uIcc_of_le (by exact_mod_cast (show n ≤ n + 1 by omega))]
    exact Icc_subset_Icc (by exact_mod_cast (mem_Ico.mp hn).1)
      (by exact_mod_cast (show n + 1 ≤ b by have := mem_Ico.mp hn; omega))
  have hlocal (n : ℕ) (hn : n ∈ Finset.Ico a b) :
      |(∫ x in (n : ℝ)..(n + 1 : ℕ), ρ x) * (u (n + 1) * v (n + 1)) -
        ∫ x in (n : ℝ)..(n + 1 : ℕ), u x * v x * ρ x| ≤
      (v a * (u n - u (n + 1)) + B * (v n - v (n + 1))) * R := by
    have hnR : (n : ℝ) ≤ (n + 1 : ℕ) := by exact_mod_cast (Nat.le_succ n)
    have hn0 := hcell n hn (left_mem_uIcc : (n : ℝ) ∈ uIcc (n : ℝ) (n + 1 : ℕ))
    have hn1 := hcell n hn (right_mem_uIcc : ((n + 1 : ℕ) : ℝ) ∈
      uIcc (n : ℝ) (n + 1 : ℕ))
    have hsub : uIcc (n : ℝ) (n + 1 : ℕ) ⊆ uIcc (a : ℝ) b := by
      simpa only [uIcc_of_le habR] using hcell n hn
    have hρni : IntervalIntegrable ρ volume (n : ℝ) (n + 1 : ℕ) :=
      (hρi.mono hsub).intervalIntegrable
    have hni := hi.mono_set hsub
    rw [← intervalIntegral.integral_mul_const,
      ← intervalIntegral.integral_sub (hρni.mul_const _) hni]
    have hbound := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := (n : ℝ)) (b := (n + 1 : ℕ))
      (C := (v a * (u n - u (n + 1)) + B * (v n - v (n + 1))) * R)
      (f := fun x => ρ x * (u (n + 1) * v (n + 1)) - u x * v x * ρ x) ?_
    · simpa only [Real.norm_eq_abs, Nat.cast_add, Nat.cast_one, add_sub_cancel_left, abs_one, mul_one] using hbound
    intro x hx
    have hx' : (n : ℝ) ≤ x ∧ x ≤ (n + 1 : ℕ) := by
      rw [uIoc_of_le hnR] at hx
      exact ⟨hx.1.le, hx.2⟩
    have hx0 := hcell n hn (by rw [uIcc_of_le hnR]; exact hx')
    have hunx := hu hn0 hx0 hx'.1
    have hux1 := hu hx0 hn1 hx'.2
    have hvnx := hv hn0 hx0 hx'.1
    have hvx1 := hv hx0 hn1 hx'.2
    have hva1 := hv ⟨le_rfl, habR⟩ hn1 hn1.1
    push_cast at hn1 hux1 hvx1 hva1
    have huv :
        |u (n + 1) * v (n + 1) - u x * v x| ≤
          v a * (u n - u (n + 1)) + B * (v n - v (n + 1)) := by
      have heq : u (n + 1) * v (n + 1) - u x * v x =
          (u (n + 1) - u x) * v (n + 1) + u x * (v (n + 1) - v x) := by ring
      rw [heq]
      apply (abs_add_le _ _).trans
      rw [abs_mul, abs_mul, abs_of_nonneg (hv0 _ hn1),
        abs_of_nonpos (sub_nonpos.mpr hux1),
        abs_of_nonpos (sub_nonpos.mpr hvx1)]
      have h1 := mul_le_mul (show u x - u (n + 1) ≤ u n - u (n + 1) by linarith)
        hva1 (hv0 _ hn1) (show 0 ≤ u n - u (n + 1) by linarith)
      have h2 := mul_le_mul (hub x hx0)
        (show v x - v (n + 1) ≤ v n - v (n + 1) by linarith)
        (sub_nonneg.mpr hvx1) hB
      nlinarith only [h1, h2]
    rw [Real.norm_eq_abs,
      show ρ x * (u (n + 1) * v (n + 1)) - u x * v x * ρ x =
        (u (n + 1) * v (n + 1) - u x * v x) * ρ x by ring,
      abs_mul, abs_of_nonneg (hρ x hx0).1]
    exact mul_le_mul huv (hρ x hx0).2 (hρ x hx0).1 (le_trans (abs_nonneg _) huv)
  have hsumint :
      ∑ n ∈ Finset.Ico a b, ∫ x in (n : ℝ)..(n + 1 : ℕ), u x * v x * ρ x =
        ∫ x in (a : ℝ)..b, u x * v x * ρ x := by
    apply intervalIntegral.sum_integral_adjacent_intervals_Ico hab
    intro n hn
    apply hi.mono_set
    simpa only [uIcc_of_le habR] using hcell n (Finset.mem_Ico.mpr hn)
  rw [← hsumint, ← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ n ∈ Finset.Ico a b,
        |(∫ x in (n : ℝ)..(n + 1 : ℕ), ρ x) * (u (n + 1) * v (n + 1)) -
          ∫ x in (n : ℝ)..(n + 1 : ℕ), u x * v x * ρ x| :=
      abs_sum_le_sum_abs _ _
    _ ≤ ∑ n ∈ Finset.Ico a b,
        (v a * (u n - u (n + 1)) + B * (v n - v (n + 1))) * R :=
      Finset.sum_le_sum hlocal
    _ = (v a * (u a - u b) + B * (v a - v b)) * R := by
      rw [← Finset.sum_mul, Finset.sum_add_distrib,
        ← Finset.mul_sum, ← Finset.mul_sum,
        wu503_sum_real_forward_sub u hab, wu503_sum_real_forward_sub v hab]
    _ ≤ _ := by
      have hua := (abs_le.mp (hub _ ⟨le_rfl, habR⟩)).2
      have hub' := (abs_le.mp (hub _ ⟨habR, le_rfl⟩)).1
      have hva := hv0 _ ⟨le_rfl, habR⟩
      have hvb := hv0 _ ⟨habR, le_rfl⟩
      have h1 : v a * (u a - u b) ≤ 2 * B * v a := by nlinarith
      have h2 : B * (v a - v b) ≤ B * v a := by nlinarith
      nlinarith [mul_le_mul_of_nonneg_right (add_le_add h1 h2) hR]

noncomputable def wuPrimeRealWeight (f : ℝ → ℝ) (q x : ℝ) : ℝ :=
  f (log q / log x - 1) / ((x - 2) * (1 - log x / log q))

theorem wuPrime_continuous_argument_mem {q a b x : ℝ}
    (hq : 1 < q) (ha : 1 < a) (hx : x ∈ Set.Icc a b)
    (hb : b ≤ q ^ (1 / 2 : ℝ)) (haq : log q / log a - 1 ≤ 10) :
    log q / log x - 1 ∈ Set.Icc (1 : ℝ) 10 := by
  have hxa : 1 < x := ha.trans_le hx.1
  have hlogx : 0 < log x := log_pos hxa
  have hlog := log_le_log (by linarith : 0 < x) (hx.2.trans hb)
  rw [log_rpow (by linarith : 0 < q)] at hlog
  constructor
  · have h := (le_div_iff₀ hlogx).2 (by linarith : 2 * log x ≤ log q)
    linarith
  · apply le_trans _ haq
    exact sub_le_sub_right
      (div_le_div_of_nonneg_left (log_pos hq).le (log_pos ha)
        (log_le_log (by linarith) hx.1)) 1

theorem wuPrimeRealWeight_intervalIntegrable {f : ℝ → ℝ} {q a b : ℝ}
    (hf : MonotoneOn f (Set.Icc 1 10)) (hq : 1 < q)
    (ha : 4 ≤ a) (hab : a ≤ b) (hb : b ≤ q ^ (1 / 2 : ℝ))
    (haq : log q / log a - 1 ≤ 10) :
    IntervalIntegrable (fun x => wuPrimeRealWeight f q x / log x) volume a b := by
  have hdomain (x : ℝ) (hx : x ∈ Set.Icc a b) :=
    wuPrime_continuous_argument_mem hq (by linarith : 1 < a) hx hb haq
  have hu : AntitoneOn (fun x => f (log q / log x - 1)) (Set.Icc a b) := by
    intro x hx y hy hxy
    apply hf (hdomain y hy) (hdomain x hx)
    exact sub_le_sub_right
      (div_le_div_of_nonneg_left (log_pos hq).le
        (log_pos (by linarith [hx.1])) (log_le_log (by linarith [hx.1]) hxy)) 1
  have hlogc : ContinuousOn (fun x : ℝ => log x) (Set.Icc a b) :=
    continuousOn_id.log (fun x hx => by change x ≠ 0; linarith [hx.1])
  have hden (x : ℝ) (hx : x ∈ Set.Icc a b) :
      (x - 2) * (1 - log x / log q) ≠ 0 := by
    have hh := reboxing_log_ratio_half hq (by linarith [hx.1]) (hx.2.trans hb)
    exact (mul_pos (by linarith [hx.1]) (by linarith)).ne'
  have hkernel : ContinuousOn (fun x : ℝ => 1 / ((x - 2) * (1 - log x / log q)))
      (Set.Icc a b) :=
    continuousOn_const.div
      ((continuousOn_id.sub continuousOn_const).mul
        (continuousOn_const.sub (hlogc.div_const _))) hden
  have hrho : ContinuousOn (fun x : ℝ => 1 / log x) (Set.Icc a b) :=
    continuousOn_const.div hlogc (fun x hx => (log_pos (by linarith [hx.1])).ne')
  have hui : IntervalIntegrable (fun x => f (log q / log x - 1)) volume a b := by
    apply AntitoneOn.intervalIntegrable
    simpa only [Set.uIcc_of_le hab] using hu
  have hv : ContinuousOn (fun x : ℝ => 1 / ((x - 2) * (1 - log x / log q)))
      (uIcc a b) := by simpa only [Set.uIcc_of_le hab] using hkernel
  have hr : ContinuousOn (fun x : ℝ => 1 / log x) (uIcc a b) := by
    simpa only [Set.uIcc_of_le hab] using hrho
  convert (hui.mul_continuousOn hv).mul_continuousOn hr using 1
  ext x
  simp only [wuPrimeRealWeight]
  ring

theorem primeCoefficient_trueLi_to_continuous
    {f : ℝ → ℝ} {q B : ℝ} (hf : MonotoneOn f (Set.Icc 1 10))
    (hB : 0 ≤ B) (hfb : ∀ t ∈ Set.Icc (1 : ℝ) 10, |f t| ≤ B)
    {a b : ℕ} (ha : 4 ≤ a) (hab : a ≤ b) (hq : 1 < q) (hlq : 2 ≤ log q)
    (hb : (b : ℝ) ≤ q ^ (1 / 2 : ℝ))
    (haq : log q / log (a : ℝ) - 1 ≤ 10) :
    |(∑ n ∈ Finset.Ico a b,
        (logarithmicIntegral (n + 1) - logarithmicIntegral n) *
          wuPrimeCoefficientWeight f q (n + 1)) -
      ∫ x in (a : ℝ)..b, wuPrimeRealWeight f q x / log x| ≤
        12 * B / (a : ℝ) / log a := by
  let u : ℝ → ℝ := fun x => f (log q / log x - 1)
  let v : ℝ → ℝ := fun x => 1 / ((x - 2) * (1 - log x / log q))
  let ρ : ℝ → ℝ := fun x => 1 / log x
  have haR : (4 : ℝ) ≤ a := by exact_mod_cast ha
  have habR : (a : ℝ) ≤ b := by exact_mod_cast hab
  have hdomain (x : ℝ) (hx : x ∈ Set.Icc (a : ℝ) b) :=
    wuPrime_continuous_argument_mem hq (by linarith : 1 < (a : ℝ)) hx hb haq
  have hu : AntitoneOn u (Set.Icc (a : ℝ) b) := by
    intro x hx y hy hxy
    apply hf (hdomain y hy) (hdomain x hx)
    exact sub_le_sub_right
      (div_le_div_of_nonneg_left (log_pos hq).le
        (log_pos (by linarith [hx.1])) (log_le_log (by linarith [hx.1]) hxy)) 1
  have hv : AntitoneOn v (Set.Icc (a : ℝ) b) := by
    intro x hx y hy hxy
    exact (wuPrimeKernel_le hq hlq (haR.trans hx.1) hxy (hy.2.trans hb)).2
  have hv0 (x : ℝ) (hx : x ∈ Set.Icc (a : ℝ) b) : 0 ≤ v x :=
    (wuPrimeKernel_le hq hlq (haR.trans hx.1) le_rfl (hx.2.trans hb)).1
  have hlogc : ContinuousOn (fun x : ℝ => log x) (Set.Icc (a : ℝ) b) :=
    continuousOn_id.log (fun x hx => by change x ≠ 0; linarith [hx.1])
  have hden (x : ℝ) (hx : x ∈ Set.Icc (a : ℝ) b) :
      (x - 2) * (1 - log x / log q) ≠ 0 := by
    have hh := reboxing_log_ratio_half hq (by linarith [hx.1]) (hx.2.trans hb)
    exact (mul_pos (by linarith [hx.1]) (by linarith)).ne'
  have hvc : ContinuousOn v (Set.Icc (a : ℝ) b) :=
    continuousOn_const.div
      ((continuousOn_id.sub continuousOn_const).mul
        (continuousOn_const.sub (hlogc.div_const _))) hden
  have hρc : ContinuousOn ρ (Set.Icc (a : ℝ) b) :=
    continuousOn_const.div hlogc (fun x hx => (log_pos (by linarith [hx.1])).ne')
  have hρ (x : ℝ) (hx : x ∈ Set.Icc (a : ℝ) b) :
      0 ≤ ρ x ∧ ρ x ≤ 1 / log (a : ℝ) :=
    ⟨one_div_nonneg.mpr (log_pos (by linarith [hx.1])).le,
      one_div_le_one_div_of_le (log_pos (by linarith))
        (log_le_log (by linarith) hx.1)⟩
  have hquad := antitone_product_right_quadrature hab hu hv hvc hρc hB
    (one_div_nonneg.mpr (log_pos (by linarith : 1 < (a : ℝ))).le)
    (fun x hx => hfb _ (hdomain x hx)) hv0 hρ
  have hli (n : ℕ) (hn : n ∈ Finset.Ico a b) :
      logarithmicIntegral (n + 1) - logarithmicIntegral n =
        ∫ x in (n : ℝ)..(n + 1 : ℕ), ρ x := by
    have hn2 : (2 : ℝ) ≤ n := by
      exact_mod_cast (show 2 ≤ n by have := (mem_Ico.mp hn).1; omega)
    have hni := MathlibNt.SieveTheory.LiuWeight.liuLogarithmicIntegrand_intervalIntegrable hn2
    have hn1i := MathlibNt.SieveTheory.LiuWeight.liuLogarithmicIntegrand_intervalIntegrable
      (show (2 : ℝ) ≤ (n + 1 : ℕ) by push_cast; linarith)
    simp only [logarithmicIntegral,
      MathlibNt.SieveTheory.LiuWeight.liuLogarithmicIntegral, zero_add]
    convert intervalIntegral.integral_interval_sub_left hn1i hni using 1
    push_cast
    rfl
  have hsum :
      (∑ n ∈ Finset.Ico a b, (logarithmicIntegral (n + 1) - logarithmicIntegral n) *
          wuPrimeCoefficientWeight f q (n + 1)) =
      ∑ n ∈ Finset.Ico a b,
        (∫ x in (n : ℝ)..(n + 1 : ℕ), ρ x) * (u (n + 1) * v (n + 1)) := by
    apply Finset.sum_congr rfl
    intro n hn
    rw [hli n hn]
    simp only [wuPrimeCoefficientWeight, u, v, Nat.cast_add, Nat.cast_one]
    ring
  have hint : (fun x => wuPrimeRealWeight f q x / log x) =
      (fun x => u x * v x * ρ x) := by
    funext x
    simp only [wuPrimeRealWeight, u, v, ρ]
    ring
  rw [hsum, hint]
  apply hquad.trans
  have hva := (reboxing_prime_weight_le_four_div hq haR (habR.trans hb)).2
  have h := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hva (show 0 ≤ 3 * B by positivity))
    (show 0 ≤ 1 / log (a : ℝ) by positivity)
  convert h using 1
  ring

end Wu2008DoubleSieve

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.PrimeCoefficientIntegralEndpoint

namespace Wu2008DoubleSieve

open Finset Set Filter Real

open scoped Classical Topology Interval

open AnalyticNumberTheory.LargeSieve.Bombieri1965Richert418

theorem primeCoefficient_last_cell_le {f : ℝ → ℝ} {q B : ℝ}
    (hB : 0 ≤ B) (hfb : ∀ t ∈ Set.Icc (1 : ℝ) 10, |f t| ≤ B)
    {a n : ℕ} (ha : 4 ≤ a) (han : a ≤ n) (hq : 1 < q)
    (hb : ((n + 1 : ℕ) : ℝ) ≤ q ^ (1 / 2 : ℝ))
    (haq : log q / log (a : ℝ) - 1 ≤ 10) :
    |primeCoefficientQuadratureError f q n (n + 1)| ≤
      (1 + 1 / log (a : ℝ)) * (4 * B / (a : ℝ)) := by
  have haR : (4 : ℝ) ≤ a := by exact_mod_cast ha
  have hanR : (a : ℝ) ≤ n := by exact_mod_cast han
  have hnR : (n : ℝ) ≤ (n + 1 : ℕ) := by exact_mod_cast Nat.le_succ n
  have hdom := wuPrime_continuous_argument_mem hq (by linarith : 1 < (a : ℝ))
    (show ((n + 1 : ℕ) : ℝ) ∈ Set.Icc (a : ℝ) (n + 1 : ℕ) from
      ⟨hanR.trans hnR, le_rfl⟩) hb haq
  have hk := reboxing_prime_weight_le_four_div hq (haR.trans (hanR.trans hnR)) hb
  have hw : |wuPrimeCoefficientWeight f q (n + 1)| ≤ 4 * B / (a : ℝ) := by
    unfold wuPrimeCoefficientWeight
    rw [div_eq_mul_inv, abs_mul,
      abs_of_nonneg (show 0 ≤ ((((n + 1 : ℕ) : ℝ) - 2) *
        (1 - log (n + 1 : ℕ) / log q))⁻¹ by simpa only [one_div] using hk.1)]
    rw [← one_div]
    calc
      _ ≤ B * (1 / ((((n + 1 : ℕ) : ℝ) - 2) * (1 - log (n + 1 : ℕ) / log q))) :=
        mul_le_mul_of_nonneg_right (hfb _ hdom) hk.1
      _ ≤ B * (4 / (n + 1 : ℕ)) := mul_le_mul_of_nonneg_left hk.2 hB
      _ ≤ B * (4 / (a : ℝ)) := mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_left (by norm_num) (by linarith) (hanR.trans hnR)) hB
      _ = _ := by ring
  have hli0 : 0 ≤ logarithmicIntegral (n + 1 : ℕ) - logarithmicIntegral n := by
    have h := box_trueLi_sub_lower (show (2 : ℝ) ≤ n by linarith) hnR
    exact (div_nonneg (sub_nonneg.mpr hnR) (log_pos (by linarith : 1 < ((n + 1 : ℕ) : ℝ))).le).trans h
  have hli1 : logarithmicIntegral (n + 1 : ℕ) - logarithmicIntegral n ≤ 1 / log (a : ℝ) := by
    apply (box_trueLi_sub_upper (show (2 : ℝ) ≤ n by linarith) hnR).trans
    push_cast
    rw [add_sub_cancel_left]
    exact one_div_le_one_div_of_le (log_pos (by linarith))
      (log_le_log (by linarith) hanR)
  have heq : primeCoefficientQuadratureError f q n (n + 1) =
      (if (n + 1).Prime then wuPrimeCoefficientWeight f q (n + 1) else 0) -
      (logarithmicIntegral (n + 1 : ℕ) - logarithmicIntegral n) *
        wuPrimeCoefficientWeight f q (n + 1) := by
    simp [primeCoefficientQuadratureError, Finset.sum_filter]
  rw [heq]
  apply (abs_sub _ _).trans
  have hprime : |if (n + 1).Prime then wuPrimeCoefficientWeight f q (n + 1) else 0| ≤
      4 * B / (a : ℝ) := by
    split_ifs
    · exact hw
    · simp only [abs_zero]
      positivity
  rw [abs_mul, abs_of_nonneg hli0]
  have hmul := mul_le_mul hli1 hw (abs_nonneg _) (by positivity : 0 ≤ 1 / log (a : ℝ))
  nlinarith only [hprime, hmul]

theorem primeCoefficient_global_trueLi_quadrature_endpoint :
    ∃ C : ℝ, 0 < C ∧ ∃ X0 : ℕ, ∀ (f : ℝ → ℝ) (B q : ℝ),
      MonotoneOn f (Set.Icc 1 10) → 0 ≤ B →
      (∀ t ∈ Set.Icc (1 : ℝ) 10, |f t| ≤ B) →
      ∀ a b : ℕ, X0 ≤ a → 4 ≤ a → a ≤ b →
        1 ≤ log (a : ℝ) → 1 < q → 2 ≤ log q →
        (b : ℝ) ≤ q ^ (1 / 2 : ℝ) →
        log q / log (a : ℝ) - 1 ≤ 10 →
        |primeCoefficientQuadratureError f q a b| ≤ C * B / log (a : ℝ) := by
  obtain ⟨C, hC, X0, hglobal⟩ := primeCoefficient_global_trueLi_quadrature
  refine ⟨C + 8, by linarith, X0, ?_⟩
  intro f B q hf hB hfb a b hXa ha hab hla hq hlq hqb haq
  by_cases he : a = b
  · subst b
    simp only [primeCoefficientQuadratureError, Finset.Ico_self, filter_empty,
      sum_empty, sub_self, abs_zero]
    positivity
  have hab' : a ≤ b - 1 := by omega
  have hb1 : b - 1 + 1 = b := by omega
  have haR : (4 : ℝ) ≤ a := by exact_mod_cast ha
  have harg : log q / log (a + 1 : ℕ) - 1 ≤ 10 := by
    apply le_trans _ haq
    exact sub_le_sub_right
      (div_le_div_of_nonneg_left (log_pos hq).le (by linarith)
        (log_le_log (by linarith) (by push_cast; linarith))) 1
  have hg := hglobal f B q hf hB hfb a (b - 1) hXa (by omega) hab' hq hlq
    (by simpa only [hb1] using hqb) harg
  have hl := primeCoefficient_last_cell_le hB hfb ha hab' hq
    (by simpa only [hb1] using hqb) haq
  rw [hb1] at hl
  have hinv : 1 / log (a : ℝ) ≤ 1 := (div_le_one (by linarith)).2 hla
  have hlogle : log (a : ℝ) ≤ a := by
    linarith [log_le_sub_one_of_pos (show (0 : ℝ) < a by linarith)]
  have hpay : (1 + 1 / log (a : ℝ)) * (4 * B / (a : ℝ)) ≤
      8 * B / log (a : ℝ) := by
    calc
      _ ≤ 2 * (4 * B / (a : ℝ)) :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = 8 * B / (a : ℝ) := by ring
      _ ≤ _ := div_le_div_of_nonneg_left (by positivity) (by linarith) hlogle
  rw [← primeCoefficientQuadratureError_add f q hab' (by omega : b - 1 ≤ b)]
  apply (abs_add_le _ _).trans
  calc
    _ ≤ C * B / log (a : ℝ) + 8 * B / log (a : ℝ) := add_le_add hg (hl.trans hpay)
    _ = _ := by ring

theorem primeCoefficient_global_continuous :
    ∃ C : ℝ, 0 < C ∧ ∃ X0 : ℕ, ∀ (f : ℝ → ℝ) (B q : ℝ),
      MonotoneOn f (Set.Icc 1 10) → 0 ≤ B →
      (∀ t ∈ Set.Icc (1 : ℝ) 10, |f t| ≤ B) →
      ∀ a b : ℕ, X0 ≤ a → 4 ≤ a → a ≤ b →
        1 ≤ log (a : ℝ) → 1 < q → 2 ≤ log q →
        (b : ℝ) ≤ q ^ (1 / 2 : ℝ) →
        log q / log (a : ℝ) - 1 ≤ 10 →
        |(∑ n ∈ (Finset.Ico a b).filter (fun n => (n + 1).Prime),
            wuPrimeCoefficientWeight f q (n + 1)) -
          ∫ x in (a : ℝ)..b, wuPrimeRealWeight f q x / log x| ≤
            C * B / log (a : ℝ) := by
  obtain ⟨C, hC, X0, hPNT⟩ := primeCoefficient_global_trueLi_quadrature_endpoint
  refine ⟨C + 12, by linarith, X0, ?_⟩
  intro f B q hf hB hfb a b hXa ha hab hla hq hlq hb haq
  have h1 := hPNT f B q hf hB hfb a b hXa ha hab hla hq hlq hb haq
  have h2 := primeCoefficient_trueLi_to_continuous hf hB hfb ha hab hq hlq hb haq
  have hsum := (abs_sub_le
    (∑ n ∈ (Finset.Ico a b).filter (fun n => (n + 1).Prime),
      wuPrimeCoefficientWeight f q (n + 1))
    (∑ n ∈ Finset.Ico a b, (logarithmicIntegral (n + 1) - logarithmicIntegral n) *
      wuPrimeCoefficientWeight f q (n + 1))
    (∫ x in (a : ℝ)..b, wuPrimeRealWeight f q x / log x)).trans (add_le_add h1 h2)
  apply hsum.trans
  have ha1 : (1 : ℝ) ≤ a := by exact_mod_cast (show 1 ≤ a by omega)
  have hsmall : 12 * B / (a : ℝ) ≤ 12 * B :=
    div_le_self (by positivity) ha1
  have hsmall' := div_le_div_of_nonneg_right hsmall (by linarith : 0 ≤ log (a : ℝ))
  calc
    _ ≤ C * B / log (a : ℝ) + 12 * B / log (a : ℝ) := add_le_add le_rfl hsmall'
    _ = _ := by ring

end Wu2008DoubleSieve

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.PrimeCoefficientHalfOpen

namespace Wu2008DoubleSieve

open Finset Set Filter Real MeasureTheory

open scoped Classical Topology Interval

theorem primeWindow_halfopen_sum_eq {Y Z : ℝ} {a b : ℕ}
    (haY : (a : ℝ) < Y) (hYa : Y ≤ (a + 1 : ℕ))
    (hbZ : (b : ℝ) < Z) (hZb : Z ≤ (b + 1 : ℕ)) (g : ℕ → ℝ) :
    (∑ p ∈ primeWindow 1 Y Z, g p) =
      ∑ n ∈ (Finset.Ico a b).filter (fun n => (n + 1).Prime), g (n + 1) := by
  symm
  apply Finset.sum_bij (fun n _ => n + 1)
  · intro n hn
    obtain ⟨hn, hprime⟩ := Finset.mem_filter.mp hn
    obtain ⟨han, hnb⟩ := Finset.mem_Ico.mp hn
    refine mem_primeWindow.mpr ⟨hprime, Nat.coprime_one_right _, ?_, ?_⟩
    · exact hYa.trans (by exact_mod_cast (show a + 1 ≤ n + 1 by omega))
    · exact (by exact_mod_cast (show n + 1 ≤ b by omega) :
        ((n + 1 : ℕ) : ℝ) ≤ b).trans_lt hbZ
  · intro n _ m _ h
    omega
  · intro p hp
    obtain ⟨hpp, _, hYp, hpZ⟩ := mem_primeWindow.mp hp
    have hap : a < p := by exact_mod_cast haY.trans_le hYp
    have hpb : p < b + 1 := by exact_mod_cast hpZ.trans_le hZb
    refine ⟨p - 1, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩, ?_⟩, ?_⟩
    · simpa only [Nat.sub_add_cancel (by omega : 1 ≤ p)] using hpp
    · omega
  · intro _ _
    rfl

theorem primeWindow_ceil_halfopen_sum_eq {Y Z : ℝ}
    (hY : 0 < Y) (hZ : 0 < Z) (g : ℕ → ℝ) :
    (∑ p ∈ primeWindow 1 Y Z, g p) =
      ∑ n ∈ (Finset.Ico (⌈Y⌉₊ - 1) (⌈Z⌉₊ - 1)).filter (fun n => (n + 1).Prime),
        g (n + 1) := by
  have hCY : 0 < ⌈Y⌉₊ := Nat.ceil_pos.mpr hY
  have hCZ : 0 < ⌈Z⌉₊ := Nat.ceil_pos.mpr hZ
  have h1 := (Nat.ceil_eq_iff hCY.ne').mp (rfl : ⌈Y⌉₊ = ⌈Y⌉₊)
  have h2 := (Nat.ceil_eq_iff hCZ.ne').mp (rfl : ⌈Z⌉₊ = ⌈Z⌉₊)
  exact primeWindow_halfopen_sum_eq h1.1
    (by simpa only [Nat.sub_add_cancel hCY] using h1.2) h2.1
    (by simpa only [Nat.sub_add_cancel hCZ] using h2.2) g

theorem wuPrimeRealWeight_div_log_abs_le {f : ℝ → ℝ} {q B a Z x : ℝ}
    (hB : 0 ≤ B) (hfb : ∀ t ∈ Set.Icc (1 : ℝ) 10, |f t| ≤ B)
    (hq : 1 < q) (ha : 4 ≤ a) (hx : x ∈ Set.Icc a Z)
    (hZ : Z ≤ q ^ (1 / 2 : ℝ)) (haq : log q / log a - 1 ≤ 10) :
    |wuPrimeRealWeight f q x / log x| ≤ 4 * B / a / log a := by
  have hdom := wuPrime_continuous_argument_mem hq (by linarith : 1 < a) hx hZ haq
  have hker := reboxing_prime_weight_le_four_div hq (ha.trans hx.1) (hx.2.trans hZ)
  have hla : 0 < log a := log_pos (by linarith)
  have hlx : 0 < log x := log_pos (by linarith [hx.1])
  have hw : |wuPrimeRealWeight f q x| ≤ 4 * B / a := by
    unfold wuPrimeRealWeight
    rw [div_eq_mul_inv, abs_mul,
      abs_of_nonneg (show 0 ≤ ((x - 2) * (1 - log x / log q))⁻¹ by
        simpa only [one_div] using hker.1), ← one_div]
    calc
      _ ≤ B * (1 / ((x - 2) * (1 - log x / log q))) :=
        mul_le_mul_of_nonneg_right (hfb _ hdom) hker.1
      _ ≤ B * (4 / x) := mul_le_mul_of_nonneg_left hker.2 hB
      _ ≤ B * (4 / a) := mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_left (by norm_num) (by linarith) hx.1) hB
      _ = _ := by ring
  rw [abs_div, abs_of_pos hlx]
  exact (div_le_div_of_nonneg_right hw hlx.le).trans
    (div_le_div_of_nonneg_left (by positivity) hla (log_le_log (by linarith) hx.1))

theorem primeCoefficient_continuous_endpoint_budget
    {f : ℝ → ℝ} {q B Y Z : ℝ} {a b : ℕ}
    (hf : MonotoneOn f (Set.Icc 1 10))
    (hB : 0 ≤ B) (hfb : ∀ t ∈ Set.Icc (1 : ℝ) 10, |f t| ≤ B)
    (ha : 4 ≤ a) (hab : a ≤ b) (hYZ : Y ≤ Z)
    (haY : (a : ℝ) ≤ Y) (hYa : Y ≤ (a : ℝ) + 1)
    (hbZ : (b : ℝ) ≤ Z) (hZb : Z ≤ (b : ℝ) + 1)
    (hq : 1 < q) (hZ : Z ≤ q ^ (1 / 2 : ℝ))
    (haq : log q / log (a : ℝ) - 1 ≤ 10) :
    |(∫ x in (a : ℝ)..b, wuPrimeRealWeight f q x / log x) -
      ∫ x in Y..Z, wuPrimeRealWeight f q x / log x| ≤
        8 * B / (a : ℝ) / log a := by
  have haR : (4 : ℝ) ≤ a := by exact_mod_cast ha
  have habR : (a : ℝ) ≤ b := by exact_mod_cast hab
  have hi := wuPrimeRealWeight_intervalIntegrable hf hq haR (haY.trans hYZ) hZ haq
  have hiab := hi.mono_set (show uIcc (a : ℝ) b ⊆ uIcc (a : ℝ) Z by
    rw [Set.uIcc_of_le habR, Set.uIcc_of_le (haY.trans hYZ)]
    exact Icc_subset_Icc le_rfl hbZ)
  have hiYZ := hi.mono_set (show uIcc Y Z ⊆ uIcc (a : ℝ) Z by
    rw [Set.uIcc_of_le hYZ, Set.uIcc_of_le (haY.trans hYZ)]
    exact Icc_subset_Icc haY le_rfl)
  have hiaY := hi.mono_set (show uIcc (a : ℝ) Y ⊆ uIcc (a : ℝ) Z by
    rw [Set.uIcc_of_le haY, Set.uIcc_of_le (haY.trans hYZ)]
    exact Icc_subset_Icc le_rfl hYZ)
  rw [intervalIntegral.integral_interval_sub_interval_comm hiab hiYZ hiaY]
  have hsmall {c d : ℝ} (hac : (a : ℝ) ≤ c) (hcd : c ≤ d)
      (hdZ : d ≤ Z) (hwidth : d - c ≤ 1) :
      |∫ x in c..d, wuPrimeRealWeight f q x / log x| ≤ 4 * B / (a : ℝ) / log a := by
    have h := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := c) (b := d) (C := 4 * B / (a : ℝ) / log a)
      (f := fun x => wuPrimeRealWeight f q x / log x) (by
        intro x hx
        rw [Set.uIoc_of_le hcd] at hx
        simpa only [Real.norm_eq_abs] using wuPrimeRealWeight_div_log_abs_le hB hfb
          hq haR ⟨hac.trans hx.1.le, hx.2.trans hdZ⟩ hZ haq)
    rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hcd)] at h
    exact h.trans (mul_le_of_le_one_right (by positivity) hwidth)
  have hleft := hsmall le_rfl haY hYZ (by linarith)
  have hright := hsmall habR hbZ le_rfl (by linarith)
  calc
    _ ≤ |∫ x in (a : ℝ)..Y, wuPrimeRealWeight f q x / log x| +
        |∫ x in (b : ℝ)..Z, wuPrimeRealWeight f q x / log x| := abs_sub _ _
    _ ≤ 4 * B / (a : ℝ) / log a + 4 * B / (a : ℝ) / log a := add_le_add hleft hright
    _ = _ := by ring

theorem primeCoefficient_halfopen_continuous :
    ∃ C : ℝ, 0 < C ∧ ∃ X0 : ℕ, ∀ (f : ℝ → ℝ) (B q Y Z : ℝ),
      MonotoneOn f (Set.Icc 1 10) → 0 ≤ B →
      (∀ t ∈ Set.Icc (1 : ℝ) 10, |f t| ≤ B) →
      0 < Y → Y ≤ Z →
      X0 ≤ ⌈Y⌉₊ - 1 → 4 ≤ ⌈Y⌉₊ - 1 → 1 ≤ log (⌈Y⌉₊ - 1 : ℕ) →
      1 < q → 2 ≤ log q → Z ≤ q ^ (1 / 2 : ℝ) →
      log q / log (⌈Y⌉₊ - 1 : ℕ) - 1 ≤ 10 →
      |(∑ p ∈ primeWindow 1 Y Z, wuPrimeCoefficientWeight f q p) -
        ∫ x in Y..Z, wuPrimeRealWeight f q x / log x| ≤
          C * B / log (⌈Y⌉₊ - 1 : ℕ) := by
  obtain ⟨C, hC, X0, hmain⟩ := primeCoefficient_global_continuous
  refine ⟨C + 8, by linarith, X0, ?_⟩
  intro f B q Y Z hf hB hfb hY hYZ hXa ha hla hq hlq hZ haq
  let a := ⌈Y⌉₊ - 1
  let b := ⌈Z⌉₊ - 1
  have hZ0 := hY.trans_le hYZ
  have hCY : 0 < ⌈Y⌉₊ := Nat.ceil_pos.mpr hY
  have hCZ : 0 < ⌈Z⌉₊ := Nat.ceil_pos.mpr hZ0
  have h1 := (Nat.ceil_eq_iff hCY.ne').mp (rfl : ⌈Y⌉₊ = ⌈Y⌉₊)
  have h2 := (Nat.ceil_eq_iff hCZ.ne').mp (rfl : ⌈Z⌉₊ = ⌈Z⌉₊)
  have hab : a ≤ b := Nat.sub_le_sub_right (Nat.ceil_mono hYZ) 1
  have hYa : Y ≤ (a : ℝ) + 1 := by
    have h := h1.2
    rw [← Nat.sub_add_cancel hCY] at h
    push_cast at h
    exact h
  have hZb : Z ≤ (b : ℝ) + 1 := by
    have h := h2.2
    rw [← Nat.sub_add_cancel hCZ] at h
    push_cast at h
    exact h
  have hprim := hmain f B q hf hB hfb a b hXa ha hab hla hq hlq
    (h2.1.le.trans hZ) haq
  have hend := primeCoefficient_continuous_endpoint_budget hf hB hfb ha hab hYZ
    h1.1.le hYa h2.1.le hZb hq hZ haq
  rw [primeWindow_ceil_halfopen_sum_eq hY hZ0]
  have h := (abs_sub_le
    (∑ n ∈ (Finset.Ico a b).filter (fun n => (n + 1).Prime),
      wuPrimeCoefficientWeight f q (n + 1))
    (∫ x in (a : ℝ)..b, wuPrimeRealWeight f q x / log x)
    (∫ x in Y..Z, wuPrimeRealWeight f q x / log x)).trans (add_le_add hprim hend)
  apply h.trans
  have ha1 : (1 : ℝ) ≤ a := by exact_mod_cast (show 1 ≤ a by omega)
  have hsmall := div_le_div_of_nonneg_right (div_le_self (show 0 ≤ 8 * B by positivity) ha1)
    (show 0 ≤ log (a : ℝ) by linarith)
  calc
    _ ≤ C * B / log (a : ℝ) + 8 * B / log (a : ℝ) := add_le_add le_rfl hsmall
    _ = _ := by ring

end Wu2008DoubleSieve

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.PrimeCoefficientSourceGeometry

namespace Wu2008DoubleSieve

open Finset Set Filter Real

open scoped Classical Topology

theorem primeCoefficient_source_geometry (X0 : ℕ) :
    ∃ Q0 : ℝ, 1 < Q0 ∧ ∀ q : ℝ, Q0 ≤ q → ∀ s t : ℝ,
      2 ≤ s → s ≤ t → t ≤ 10 →
      let Y := q ^ (1 / t)
      let Z := q ^ (1 / s)
      let a := ⌈Y⌉₊ - 1
      0 < Y ∧ Y ≤ Z ∧ X0 ≤ a ∧ 4 ≤ a ∧ 1 ≤ log (a : ℝ) ∧
        2 ≤ log q ∧ Z ≤ q ^ (1 / 2 : ℝ) ∧
        log q / 11 ≤ log (a : ℝ) ∧ log q / log (a : ℝ) - 1 ≤ 10 := by
  have hgrow : Tendsto (fun q : ℝ => q ^ (1 / 10 : ℝ)) atTop atTop :=
    tendsto_rpow_atTop (by norm_num)
  have hevent : ∀ᶠ q : ℝ in atTop,
      2 ≤ q ∧ 2 * ((X0 : ℝ) + 4 + exp 1) ≤ q ^ (1 / 10 : ℝ) ∧
        max 2 (110 * log 2) ≤ log q := by
    filter_upwards [eventually_ge_atTop (2 : ℝ),
      hgrow.eventually (eventually_ge_atTop (2 * ((X0 : ℝ) + 4 + exp 1))),
      tendsto_log_atTop.eventually (eventually_ge_atTop (max 2 (110 * log 2)))]
      with q hq hp hl
    exact ⟨hq, hp, hl⟩
  obtain ⟨Q, hQ⟩ := eventually_atTop.mp hevent
  refine ⟨max 2 Q, by linarith [le_max_left (2 : ℝ) Q], ?_⟩
  intro q hq s t hs hst ht
  obtain ⟨hq2, hp, hl⟩ := hQ q ((le_max_right _ _).trans hq)
  have hq1 : 1 < q := by linarith
  have ht0 : 0 < t := by linarith
  have hs0 : 0 < s := by linarith
  let Y := q ^ (1 / t)
  let Z := q ^ (1 / s)
  let a := ⌈Y⌉₊ - 1
  have hY0 : 0 < Y := rpow_pos_of_pos (by linarith) _
  have hYZ : Y ≤ Z := rpow_le_rpow_of_exponent_le hq1.le
    (one_div_le_one_div_of_le hs0 hst)
  have hlow : q ^ (1 / 10 : ℝ) ≤ Y := rpow_le_rpow_of_exponent_le hq1.le
    (one_div_le_one_div_of_le ht0 ht)
  have hCY : 0 < ⌈Y⌉₊ := Nat.ceil_pos.mpr hY0
  have hYa : Y ≤ (a : ℝ) + 1 := by
    have h := Nat.le_ceil Y
    rw [← Nat.sub_add_cancel hCY] at h
    push_cast at h
    exact h
  have hexp : 0 < exp (1 : ℝ) := exp_pos _
  have hX : (0 : ℝ) ≤ X0 := Nat.cast_nonneg _
  have hY2 : 2 ≤ Y := by linarith
  have haY : Y / 2 ≤ (a : ℝ) := by linarith
  have haX : (X0 : ℝ) ≤ a := by linarith
  have ha4 : (4 : ℝ) ≤ a := by linarith
  have hae : exp (1 : ℝ) ≤ a := by linarith
  have hla : 1 ≤ log (a : ℝ) := by
    have h := log_le_log hexp hae
    simpa only [log_exp] using h
  have hZ : Z ≤ q ^ (1 / 2 : ℝ) := rpow_le_rpow_of_exponent_le hq1.le
    (one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 2) hs)
  have hlogY : log Y = log q / t := by
    dsimp [Y]
    rw [log_rpow (by linarith : 0 < q)]
    ring
  have hloglower : log q / 10 - log 2 ≤ log (a : ℝ) := by
    have h1 := log_le_log (div_pos hY0 (by norm_num)) haY
    rw [log_div hY0.ne' (by norm_num : (2 : ℝ) ≠ 0), hlogY] at h1
    have h2 : log q / 10 ≤ log q / t :=
      div_le_div_of_nonneg_left (log_pos hq1).le ht0 ht
    linarith
  have hl110 : 110 * log 2 ≤ log q := (le_max_right _ _).trans hl
  have hl11 : log q / 11 ≤ log (a : ℝ) := by linarith
  refine ⟨hY0, hYZ, by exact_mod_cast haX, by exact_mod_cast ha4,
    hla, (le_max_left _ _).trans hl, hZ, hl11, ?_⟩
  have hdiv : log q / log (a : ℝ) ≤ 11 :=
    (div_le_iff₀ (by linarith : 0 < log (a : ℝ))).2 (by linarith)
  linarith

theorem primeCoefficient_source_continuous_uniform {B ε : ℝ}
    (hB : 0 ≤ B) (hε : 0 < ε) :
    ∃ Q0 : ℝ, 1 < Q0 ∧ ∀ q : ℝ, Q0 ≤ q → ∀ f : ℝ → ℝ,
      MonotoneOn f (Set.Icc 1 10) →
      (∀ u ∈ Set.Icc (1 : ℝ) 10, |f u| ≤ B) →
      ∀ s t : ℝ, 2 ≤ s → s ≤ t → t ≤ 10 →
      |(∑ p ∈ primeWindow 1 (q ^ (1 / t)) (q ^ (1 / s)),
          wuPrimeCoefficientWeight f q p) -
        ∫ x in (q ^ (1 / t))..(q ^ (1 / s)), wuPrimeRealWeight f q x / log x| ≤ ε := by
  obtain ⟨C, _, X0, hquad⟩ := primeCoefficient_halfopen_continuous
  obtain ⟨Q, hQ1, hgeom⟩ := primeCoefficient_source_geometry X0
  have hevent : ∀ᶠ q : ℝ in atTop, 11 * C * B / ε ≤ log q :=
    tendsto_log_atTop.eventually (eventually_ge_atTop _)
  obtain ⟨R, hR⟩ := eventually_atTop.mp hevent
  refine ⟨max Q R, hQ1.trans_le (le_max_left _ _), ?_⟩
  intro q hq f hf hfb s t hs hst ht
  have hQq := (le_max_left Q R).trans hq
  have hRq := (le_max_right Q R).trans hq
  obtain ⟨hY, hYZ, hXa, ha, hla, hlq, hZ, hl11, haq⟩ := hgeom q hQq s t hs hst ht
  have h := hquad f B q _ _ hf hB hfb hY hYZ hXa ha hla
    (hQ1.trans_le hQq) hlq hZ haq
  apply h.trans
  apply (div_le_iff₀ (by linarith : 0 < log (⌈q ^ (1 / t)⌉₊ - 1 : ℕ))).2
  have hp := (div_le_iff₀ hε).1 (hR q hRq)
  nlinarith [mul_le_mul_of_nonneg_left hl11 hε.le]

end Wu2008DoubleSieve

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.PrimeCoefficientLogSubstitution

namespace Wu2008DoubleSieve

open Set Real MeasureTheory

open scoped Interval

private theorem wu507_logCoordinate_data {q a b : ℝ}
    (hq : 1 < q) (ha : 1 < a) :
    ContinuousOn (fun x => log q / log x - 1) (Icc a b) ∧
      AntitoneOn (fun x => log q / log x - 1) (Icc a b) ∧
      ∀ x ∈ Icc a b, HasDerivWithinAt (fun y => log q / log y - 1)
        (-(log q / (x * (log x) ^ 2))) (Icc a b) x := by
  have hlog (x : ℝ) (hx : x ∈ Icc a b) : 0 < log x :=
    log_pos (ha.trans_le hx.1)
  refine ⟨?_, ?_, ?_⟩
  · exact (continuousOn_const.div
      (continuousOn_id.log (fun x hx => by change x ≠ 0; linarith [hx.1]))
      (fun x hx => (hlog x hx).ne')).sub continuousOn_const
  · intro x hx y hy hxy
    exact sub_le_sub_right (div_le_div_of_nonneg_left (log_pos hq).le
      (hlog x hx) (log_le_log (by linarith [hx.1]) hxy)) 1
  · intro x hx
    have hx0 : x ≠ 0 := by linarith [hx.1]
    have hd := ((hasDerivAt_const x (log q)).div (hasDerivAt_log hx0)
      (hlog x hx).ne').sub_const 1
    have heq : (0 * log x - log q * x⁻¹) / (log x) ^ 2 =
        -(log q / (x * (log x) ^ 2)) := by
      field_simp
      ring
    rw [heq] at hd
    exact hd.hasDerivWithinAt

private theorem wu507_logCoordinate_half {q a b x : ℝ}
    (hq : 1 < q) (ha : 1 < a) (hx : x ∈ Icc a b)
    (hb : b ≤ q ^ (1 / 2 : ℝ)) :
    0 < log x ∧ 1 ≤ log q / log x - 1 ∧ 0 < 1 - log x / log q := by
  have hlx : 0 < log x := log_pos (ha.trans_le hx.1)
  have hlq : 0 < log q := log_pos hq
  have hh := log_le_log (by linarith [hx.1] : 0 < x) (hx.2.trans hb)
  rw [log_rpow (by linarith : 0 < q)] at hh
  have h2 : 2 ≤ log q / log x := (le_div_iff₀ hlx).2 (by linarith)
  have hhalf : log x / log q ≤ 1 / 2 := (div_le_iff₀ hlq).2 (by linarith)
  exact ⟨hlx, by linarith, by linarith⟩

private theorem wu507_logCoordinate_jacobian {f : ℝ → ℝ} {q a b x : ℝ}
    (hq : 1 < q) (ha : 1 < a) (hx : x ∈ Icc a b)
    (hb : b ≤ q ^ (1 / 2 : ℝ)) :
    -(-(log q / (x * (log x) ^ 2))) •
        (f (log q / log x - 1) / (log q / log x - 1)) =
      f (log q / log x - 1) / (x * (1 - log x / log q) * log x) := by
  have hh := wu507_logCoordinate_half hq ha hx hb
  have hx0 : x ≠ 0 := by linarith [hx.1]
  have hu0 : log q - log x ≠ 0 := by
    have hlt : log x < log q := (div_lt_one (log_pos hq)).mp
      (show log x / log q < 1 by linarith [hh.2.2])
    linarith
  simp only [neg_neg, smul_eq_mul]
  field_simp [hx0, (log_pos hq).ne', hh.1.ne', hu0]

theorem wuPrime_log_substitution {f : ℝ → ℝ} {q a b : ℝ}
    (hq : 1 < q) (ha : 1 < a) (hab : a ≤ b)
    (hb : b ≤ q ^ (1 / 2 : ℝ)) :
    (∫ x in a..b,
      f (log q / log x - 1) / (x * (1 - log x / log q) * log x)) =
      ∫ u in (log q / log b - 1)..(log q / log a - 1), f u / u := by
  obtain ⟨hc, hm, hd⟩ := wu507_logCoordinate_data (b := b) hq ha
  have huv := hm (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab) hab
  have hchange := integral_image_eq_integral_deriv_smul_of_antitoneOn
    measurableSet_Icc hd hm (fun u => f u / u)
  rw [hc.image_Icc_of_antitoneOn hab hm] at hchange
  rw [intervalIntegral.integral_of_le hab,
    ← integral_Icc_eq_integral_Ioc, intervalIntegral.integral_of_le huv,
    ← integral_Icc_eq_integral_Ioc, hchange]
  exact (setIntegral_congr_fun measurableSet_Icc
    (fun x hx => wu507_logCoordinate_jacobian hq ha hx hb)).symm

theorem wuPrime_log_intervalIntegrable {f : ℝ → ℝ} {q a b : ℝ}
    (hf : MonotoneOn f (Icc 1 10)) (hq : 1 < q)
    (ha : 1 < a) (hab : a ≤ b) (hb : b ≤ q ^ (1 / 2 : ℝ))
    (haq : log q / log a - 1 ≤ 10) :
    IntervalIntegrable (fun u => f u / u) volume
        (log q / log b - 1) (log q / log a - 1) ∧
      IntervalIntegrable (fun x =>
        f (log q / log x - 1) / (x * (1 - log x / log q) * log x))
        volume a b := by
  obtain ⟨hc, hm, hd⟩ := wu507_logCoordinate_data (b := b) hq ha
  have huv := hm (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab) hab
  have hub := (wu507_logCoordinate_half hq ha (right_mem_Icc.mpr hab) hb).2.1
  have hs : uIcc (log q / log b - 1) (log q / log a - 1) ⊆ Icc (1 : ℝ) 10 := by
    rw [uIcc_of_le huv]
    exact Icc_subset_Icc hub haq
  have hfi := (hf.mono hs).intervalIntegrable (μ := volume)
  have hinv : ContinuousOn (fun u : ℝ => u⁻¹)
      (uIcc (log q / log b - 1) (log q / log a - 1)) :=
    continuousOn_id.inv₀ (fun u hu => by change u ≠ 0; linarith [(hs hu).1])
  have hi : IntervalIntegrable (fun u => f u / u) volume
      (log q / log b - 1) (log q / log a - 1) := by
    simpa only [div_eq_mul_inv] using hfi.mul_continuousOn hinv
  refine ⟨hi, ?_⟩
  have himage : IntegrableOn (fun u => f u / u)
      ((fun x => log q / log x - 1) '' Icc a b) := by
    rw [hc.image_Icc_of_antitoneOn hab hm]
    exact (intervalIntegrable_iff_integrableOn_Icc_of_le huv).mp hi
  have hj := (integrableOn_image_iff_integrableOn_deriv_smul_of_antitoneOn
    measurableSet_Icc hd hm (fun u => f u / u)).mp himage
  apply (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr
  exact hj.congr_fun (fun x hx => wu507_logCoordinate_jacobian hq ha hx hb) measurableSet_Icc

private theorem wu507_shiftedKernel_pointwise {f : ℝ → ℝ} {q a b B x : ℝ}
    (hq : 1 < q) (ha : 4 ≤ a) (hx : x ∈ Icc a b)
    (hb : b ≤ q ^ (1 / 2 : ℝ)) (hB : 0 ≤ B)
    (hfx : |f (log q / log x - 1)| ≤ B) :
    |f (log q / log x - 1) / ((x - 2) * (1 - log x / log q) * log x) -
      f (log q / log x - 1) / (x * (1 - log x / log q) * log x)| ≤
      (8 * B / log a) * (x ^ 2)⁻¹ := by
  have hx4 : 4 ≤ x := ha.trans hx.1
  have hx0 : 0 < x := by linarith
  have hxm : 0 < x - 2 := by linarith
  have hla : 0 < log a := log_pos (by linarith)
  have hlx : 0 < log x := log_pos (by linarith)
  have hlq : 0 < log q := log_pos hq
  have hlogs := log_le_log (by linarith : 0 < a) hx.1
  have hqbound := log_le_log hx0 (hx.2.trans hb)
  rw [log_rpow (by linarith : 0 < q)] at hqbound
  have hc : 1 / 2 ≤ 1 - log x / log q := by
    have hh : log x / log q ≤ 1 / 2 := (div_le_iff₀ hlq).2 (by linarith)
    linarith
  have hc0 : 0 < 1 - log x / log q := by linarith
  have heq :
      f (log q / log x - 1) / ((x - 2) * (1 - log x / log q) * log x) -
        f (log q / log x - 1) / (x * (1 - log x / log q) * log x) =
      2 * f (log q / log x - 1) /
        ((x - 2) * x * (1 - log x / log q) * log x) := by
    field_simp
    ring
  rw [heq, abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
    abs_of_pos (mul_pos (mul_pos (mul_pos hxm hx0) hc0) hlx)]
  have hden : (x / 2) * x * (1 / 2) * log a ≤
      (x - 2) * x * (1 - log x / log q) * log x := by
    gcongr
    linarith
  have hden0 : 0 < (x - 2) * x * (1 - log x / log q) * log x := by positivity
  calc
    _ ≤ 2 * B / ((x - 2) * x * (1 - log x / log q) * log x) := by
      gcongr
    _ ≤ (8 * B / log a) * (x ^ 2)⁻¹ := by
      rw [← div_eq_mul_inv, div_div]
      apply (div_le_div_iff₀ hden0 (mul_pos hla (sq_pos_of_pos hx0))).2
      nlinarith [mul_le_mul_of_nonneg_left hden hB]

private theorem wu507_integral_inv_sq {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    (∫ x in a..b, (x ^ 2)⁻¹) = a⁻¹ - b⁻¹ := by
  have hx0 (x : ℝ) (hx : x ∈ uIcc a b) : x ≠ 0 := by
    rw [uIcc_of_le hab] at hx
    linarith [hx.1]
  have hc : ContinuousOn (fun x : ℝ => (x ^ 2)⁻¹) (uIcc a b) :=
    (continuousOn_id.pow 2).inv₀ (fun x hx => pow_ne_zero 2 (hx0 x hx))
  have hd (x : ℝ) (hx : x ∈ uIcc a b) :
      HasDerivAt (fun y : ℝ => -y⁻¹) ((x ^ 2)⁻¹) x := by
    have hd0 : HasDerivAt (fun y : ℝ => y⁻¹) (-(x ^ 2)⁻¹) x :=
      hasDerivAt_inv (hx0 x hx)
    simpa only [neg_neg] using! hd0.neg
  simpa only [neg_sub_neg] using
    intervalIntegral.integral_eq_sub_of_hasDerivAt hd hc.intervalIntegrable

theorem wuPrime_log_kernel_error {f : ℝ → ℝ} {q a b B : ℝ}
    (hf : MonotoneOn f (Icc 1 10)) (hq : 1 < q)
    (ha : 4 ≤ a) (hab : a ≤ b) (hb : b ≤ q ^ (1 / 2 : ℝ))
    (haq : log q / log a - 1 ≤ 10) (hB : 0 ≤ B)
    (hfb : ∀ u ∈ Icc (1 : ℝ) 10, |f u| ≤ B) :
    |(∫ x in a..b,
        f (log q / log x - 1) / ((x - 2) * (1 - log x / log q) * log x)) -
      ∫ u in (log q / log b - 1)..(log q / log a - 1), f u / u| ≤
        8 * B / a / log a := by
  have ha1 : 1 < a := by linarith
  have ha0 : 0 < a := by linarith
  have hb0 : 0 < b := ha0.trans_le hab
  have hla : 0 < log a := log_pos ha1
  let F : ℝ → ℝ := fun x =>
    f (log q / log x - 1) / (x * (1 - log x / log q) * log x)
  let G : ℝ → ℝ := fun x =>
    f (log q / log x - 1) / ((x - 2) * (1 - log x / log q) * log x)
  have hFi : IntervalIntegrable F volume a b :=
    (wuPrime_log_intervalIntegrable hf hq ha1 hab hb haq).2
  have hGi : IntervalIntegrable G volume a b := by
    simpa only [G, wuPrimeRealWeight, div_div] using
      wuPrimeRealWeight_intervalIntegrable hf hq ha hab hb haq
  have hmajor : IntervalIntegrable (fun x : ℝ => (8 * B / log a) * (x ^ 2)⁻¹)
      volume a b := by
    apply IntervalIntegrable.const_mul
    apply ContinuousOn.intervalIntegrable
    apply (continuousOn_id.pow 2).inv₀
    intro x hx
    rw [uIcc_of_le hab] at hx
    exact pow_ne_zero 2 (by change x ≠ 0; linarith [hx.1])
  rw [← wuPrime_log_substitution (f := f) hq ha1 hab hb]
  change |(∫ x in a..b, G x) - ∫ x in a..b, F x| ≤ _
  rw [← intervalIntegral.integral_sub hGi hFi]
  calc
    _ ≤ ∫ x in a..b, |G x - F x| := intervalIntegral.abs_integral_le_integral_abs hab
    _ ≤ ∫ x in a..b, (8 * B / log a) * (x ^ 2)⁻¹ := by
      apply intervalIntegral.integral_mono_on hab (hGi.sub hFi).abs hmajor
      intro x hx
      apply wu507_shiftedKernel_pointwise hq ha hx hb hB
      apply hfb
      refine ⟨(wu507_logCoordinate_half hq ha1 hx hb).2.1, ?_⟩
      exact (wu507_logCoordinate_data (b := b) hq ha1).2.1
        (left_mem_Icc.mpr hab) hx hx.1 |>.trans haq
    _ = (8 * B / log a) * (a⁻¹ - b⁻¹) := by
      rw [intervalIntegral.integral_const_mul, wu507_integral_inv_sq ha0 hab]
    _ ≤ (8 * B / log a) * a⁻¹ :=
      mul_le_mul_of_nonneg_left (sub_le_self _ (inv_nonneg.mpr hb0.le)) (by positivity)
    _ = _ := by ring

theorem wuPrimeRealWeight_log_error {f : ℝ → ℝ} {q a b B : ℝ}
    (hf : MonotoneOn f (Icc 1 10)) (hq : 1 < q)
    (ha : 4 ≤ a) (hab : a ≤ b) (hb : b ≤ q ^ (1 / 2 : ℝ))
    (haq : log q / log a - 1 ≤ 10) (hB : 0 ≤ B)
    (hfb : ∀ u ∈ Icc (1 : ℝ) 10, |f u| ≤ B) :
    |(∫ x in a..b, wuPrimeRealWeight f q x / log x) -
      ∫ u in (log q / log b - 1)..(log q / log a - 1), f u / u| ≤
        8 * B / a / log a := by
  simpa only [wuPrimeRealWeight, div_div] using
    wuPrime_log_kernel_error hf hq ha hab hb haq hB hfb

open AnalyticNumberTheory.LargeSieve.Bombieri1965Richert418

end Wu2008DoubleSieve

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.PrimeCoefficientSourceIntegral

namespace Wu2008DoubleSieve

open Finset Set Filter Real

open scoped Classical Topology Interval

theorem wuPrime_source_cutoff_parameter {q u : ℝ} (hq : 1 < q) :
    log q / log (q ^ (1 / u)) - 1 = u - 1 := by
  rw [log_rpow (by linarith : 0 < q)]
  field_simp [(log_pos hq).ne']

theorem primeCoefficient_source_log_uniform {B ε : ℝ}
    (hB : 0 ≤ B) (hε : 0 < ε) :
    ∃ Q0 : ℝ, 1 < Q0 ∧ ∀ q : ℝ, Q0 ≤ q → ∀ f : ℝ → ℝ,
      MonotoneOn f (Set.Icc 1 10) →
      (∀ u ∈ Set.Icc (1 : ℝ) 10, |f u| ≤ B) →
      ∀ s t : ℝ, 2 ≤ s → s ≤ t → t ≤ 10 →
      |(∑ p ∈ primeWindow 1 (q ^ (1 / t)) (q ^ (1 / s)),
          wuPrimeCoefficientWeight f q p) -
        ∫ u in (s - 1)..(t - 1), f u / u| ≤ ε := by
  obtain ⟨Q1, hQ1, hcontinuous⟩ :=
    primeCoefficient_source_continuous_uniform hB (half_pos hε)
  obtain ⟨Q2, _, hgeometry⟩ := primeCoefficient_source_geometry 0
  have hevent : ∀ᶠ q : ℝ in atTop, 160 * B / ε ≤ log q :=
    tendsto_log_atTop.eventually (eventually_ge_atTop _)
  obtain ⟨Q3, hQ3⟩ := eventually_atTop.mp hevent
  refine ⟨max Q1 (max Q2 Q3), hQ1.trans_le (le_max_left _ _), ?_⟩
  intro q hq f hf hfb s t hs hst ht
  have h1 : Q1 ≤ q := (le_max_left _ _).trans hq
  have h2 : Q2 ≤ q := (le_max_left _ _).trans ((le_max_right _ _).trans hq)
  have h3 : Q3 ≤ q := (le_max_right _ _).trans ((le_max_right _ _).trans hq)
  have hq1 : 1 < q := hQ1.trans_le h1
  have hs0 : 0 < s := by linarith
  have ht0 : 0 < t := by linarith
  obtain ⟨hY0, hYZ, _, ha4, _, hlq, hZ, _, _⟩ := hgeometry q h2 s t hs hst ht
  have hCY : 0 < ⌈q ^ (1 / t)⌉₊ := Nat.ceil_pos.mpr hY0
  have hlow := (Nat.ceil_eq_iff hCY.ne').mp (rfl : ⌈q ^ (1 / t)⌉₊ = ⌈q ^ (1 / t)⌉₊)
  have hY4 : 4 ≤ q ^ (1 / t) :=
    (by exact_mod_cast ha4 : (4 : ℝ) ≤ (⌈q ^ (1 / t)⌉₊ - 1 : ℕ)).trans hlow.1.le
  have hkernel := wuPrimeRealWeight_log_error hf hq1 hY4 hYZ hZ
    (by rw [wuPrime_source_cutoff_parameter hq1]; linarith) hB hfb
  rw [wuPrime_source_cutoff_parameter hq1,
    wuPrime_source_cutoff_parameter hq1] at hkernel
  have hlogY : log (q ^ (1 / t)) = log q / t := by
    rw [log_rpow (by linarith : 0 < q)]
    ring
  have hlogY0 : 0 < log (q ^ (1 / t)) := log_pos (by linarith)
  have hloglower : log q / 10 ≤ log (q ^ (1 / t)) := by
    rw [hlogY]
    exact div_le_div_of_nonneg_left (log_pos hq1).le ht0 ht
  have hpay : 8 * B / (q ^ (1 / t)) / log (q ^ (1 / t)) ≤ ε / 2 := by
    apply (div_le_iff₀ hlogY0).2
    have hb : 8 * B / (q ^ (1 / t)) ≤ 8 * B :=
      div_le_self (by positivity) (by linarith)
    have hlarge := (div_le_iff₀ hε).1 (hQ3 q h3)
    have hmul := mul_le_mul_of_nonneg_left hloglower hε.le
    nlinarith
  have hmain := hcontinuous q h1 f hf hfb s t hs hst ht
  have htotal := (abs_sub_le
    (∑ p ∈ primeWindow 1 (q ^ (1 / t)) (q ^ (1 / s)), wuPrimeCoefficientWeight f q p)
    (∫ x in (q ^ (1 / t))..(q ^ (1 / s)), wuPrimeRealWeight f q x / log x)
    (∫ u in (s - 1)..(t - 1), f u / u)).trans (add_le_add hmain (hkernel.trans hpay))
  linarith

end Wu2008DoubleSieve

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.Omega2IntegralTransform

namespace Wu2008DoubleSieve

open Set Real MeasureTheory

open scoped Interval

theorem omega2_coordinate_monotone :
    MonotoneOn (fun x : ℝ => x / (x + 1)) (Ici 0) := by
  intro x hx y hy hxy
  change 0 ≤ x at hx
  change 0 ≤ y at hy
  apply (div_le_div_iff₀ (by linarith [hx] : 0 < x + 1)
    (by linarith [hy] : 0 < y + 1)).2
  nlinarith

theorem omega2_coordinate_mem {t x : ℝ} (ht : 3 ≤ t) (ht5 : t ≤ 5)
    (hx : x ∈ Icc (1 : ℝ) 10) :
    t * (x / (x + 1)) ∈ Icc (1 : ℝ) 10 := by
  have hx0 : 0 < x + 1 := by linarith [hx.1]
  have hlo : 1 / 2 ≤ x / (x + 1) := (le_div_iff₀ hx0).2 (by linarith [hx.1])
  have hhi : x / (x + 1) ≤ 1 := (div_le_one hx0).2 (by linarith)
  have ht0 : 0 ≤ t := by linarith
  constructor
  · nlinarith [mul_le_mul_of_nonneg_left hlo ht0]
  · nlinarith [mul_le_mul_of_nonneg_left hhi ht0]

theorem omega2_transformed_coefficient {f : ℝ → ℝ} {B t : ℝ}
    (hf : MonotoneOn f (Icc 1 10))
    (hB : ∀ x ∈ Icc (1 : ℝ) 10, |f x| ≤ B)
    (ht : 3 ≤ t) (ht5 : t ≤ 5) :
    MonotoneOn (fun x => f (t * (x / (x + 1)))) (Icc 1 10) ∧
      ∀ x ∈ Icc (1 : ℝ) 10, |f (t * (x / (x + 1)))| ≤ B := by
  refine ⟨?_, fun x hx => hB _ (omega2_coordinate_mem ht ht5 hx)⟩
  intro x hx y hy hxy
  apply hf (omega2_coordinate_mem ht ht5 hx) (omega2_coordinate_mem ht ht5 hy)
  exact mul_le_mul_of_nonneg_left
    (omega2_coordinate_monotone (show 0 ≤ x by linarith [hx.1])
      (show 0 ≤ y by linarith [hy.1]) hxy)
    (by linarith)

theorem omega2_prime_coordinate {q p : ℝ} (hq : 1 < q) (hp : 1 < p) :
    (log q / log p - 1) / ((log q / log p - 1) + 1) =
      1 - log p / log q := by
  field_simp [(log_pos hq).ne', (log_pos hp).ne']
  ring

theorem omega2_integral_substitution (f : ℝ → ℝ) {s t : ℝ}
    (hs : 2 ≤ s) (hst : s ≤ t) :
    (∫ x in (s - 1)..(t - 1), f (t * (x / (x + 1))) / x) =
      ∫ u in (1 - 1 / s)..(1 - 1 / t), f (t * u) / (u * (1 - u)) := by
  let F : ℝ → ℝ := fun x => x / (x + 1)
  have hab : s - 1 ≤ t - 1 := by linarith
  have hx0 (x : ℝ) (hx : x ∈ Icc (s - 1) (t - 1)) : 0 < x := by
    linarith [hx.1]
  have hc : ContinuousOn F (Icc (s - 1) (t - 1)) :=
    continuousOn_id.div (continuousOn_id.add continuousOn_const)
      (fun x hx => by change x + 1 ≠ 0; linarith [hx0 x hx])
  have hm : MonotoneOn F (Icc (s - 1) (t - 1)) :=
    omega2_coordinate_monotone.mono (fun x hx => (hx0 x hx).le)
  have hd : ∀ x ∈ Icc (s - 1) (t - 1),
      HasDerivWithinAt F (1 / (x + 1) ^ 2) (Icc (s - 1) (t - 1)) x := by
    intro x hx
    have h := (hasDerivAt_id x).div ((hasDerivAt_id x).add_const 1)
      (by linarith [hx0 x hx] : x + 1 ≠ 0)
    have h' : HasDerivAt F ((1 * (x + 1) - x * 1) / (x + 1) ^ 2) x := h
    have heq : (1 * (x + 1) - x * 1) / (x + 1) ^ 2 = 1 / (x + 1) ^ 2 := by ring
    rw [heq] at h'
    exact h'.hasDerivWithinAt
  have he (a : ℝ) (ha : 0 < a) : F (a - 1) = 1 - 1 / a := by
    dsimp [F]
    simp only [sub_add_cancel]
    field_simp [ha.ne']
  have huv := hm (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab) hab
  have hchange := integral_image_eq_integral_deriv_smul_of_monotoneOn
    measurableSet_Icc hd hm (fun u => f (t * u) / (u * (1 - u)))
  rw [hc.image_Icc_of_monotoneOn hab hm] at hchange
  rw [← he s (by linarith), ← he t (by linarith)]
  rw [intervalIntegral.integral_of_le hab, ← integral_Icc_eq_integral_Ioc,
    intervalIntegral.integral_of_le huv, ← integral_Icc_eq_integral_Ioc, hchange]
  apply (setIntegral_congr_fun measurableSet_Icc ?_).symm
  intro x hx
  dsimp [F]
  field_simp [(hx0 x hx).ne', (by linarith [hx0 x hx] : x + 1 ≠ 0)]
  ring

theorem omega2_source_prime_integral_uniform {B ε : ℝ}
    (hB : 0 ≤ B) (hε : 0 < ε) :
    ∃ Q0 : ℝ, 1 < Q0 ∧ ∀ q : ℝ, Q0 ≤ q → ∀ f : ℝ → ℝ,
      MonotoneOn f (Set.Icc 1 10) →
      (∀ u ∈ Set.Icc (1 : ℝ) 10, |f u| ≤ B) →
      ∀ s t : ℝ, 2 ≤ s → s ≤ t → 3 ≤ t → t ≤ 5 →
      |(∑ p ∈ primeWindow 1 (q ^ (1 / t)) (q ^ (1 / s)),
          f (t * (1 - log p / log q)) /
            (((p : ℝ) - 2) * (1 - log p / log q))) -
        ∫ u in (1 - 1 / s)..(1 - 1 / t), f (t * u) / (u * (1 - u))| ≤ ε := by
  obtain ⟨Q0, hQ0, hQ⟩ := primeCoefficient_source_log_uniform hB hε
  refine ⟨Q0, hQ0, ?_⟩
  intro q hq f hf hfb s t hs hst ht ht5
  obtain ⟨hm, hb⟩ := omega2_transformed_coefficient hf hfb ht ht5
  have h := hQ q hq _ hm hb s t hs hst (by linarith)
  rw [omega2_integral_substitution f hs hst] at h
  convert h using 2
  congr 1
  apply Finset.sum_congr rfl
  intro p hp
  dsimp [wuPrimeCoefficientWeight]
  rw [omega2_prime_coordinate (hQ0.trans_le hq)
    (by exact_mod_cast (mem_primeWindow.mp hp).1.one_lt)]

end Wu2008DoubleSieve

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.Gamma5ClassicalFinite

namespace Wu2008DoubleSieve

open Finset Real Filter

open scoped Classical Topology

open AnalyticNumberTheory.LargeSieve.Bombieri1965Richert418

abbrev Gamma5ClassicalLabel := ℕ × ℕ × ℕ

noncomputable def gamma5ClassicalS : ℝ := 103 / 25

noncomputable def gamma5ClassicalB : ℝ := 100 / 291

def gamma5ClassicalProduct (x : Gamma5ClassicalLabel) : ℕ :=
  x.1 * x.2.1 * x.2.2

noncomputable def gamma5ClassicalLabels {i : ℕ} (N : ℕ) (δ : ℝ)
    (W : Fin i → Finset ℕ) : Finset Gamma5ClassicalLabel :=
  ((boxConvolutionSupport W) ×ˢ (range (N + 1) ×ˢ range (N + 1))).filter
    (fun x => x.2.1.Prime ∧ x.2.2.Prime ∧
      x.2.1.Coprime N ∧ x.2.2.Coprime N ∧
      wuLocalCutoff N δ x.1 gamma5ClassicalS ≤ (x.2.1 : ℝ) ∧
      x.2.1 < x.2.2 ∧
      (x.2.2 : ℝ) < ((N : ℝ) ^ (1 / 2 - δ) / x.1) ^ gamma5ClassicalB)

noncomputable def gamma5ClassicalMainMass {i : ℕ} (N : ℕ) (δ : ℝ)
    (W : Fin i → Finset ℕ) (X : Finset Gamma5ClassicalLabel) : ℝ :=
  4 * logarithmicIntegral N *
    ∑ x ∈ X, (convolutionCoeff W x.1 : ℝ) *
      wuSingularSeries (gamma5ClassicalProduct x * N) /
        ((Nat.totient (gamma5ClassicalProduct x) : ℝ) *
          log ((N : ℝ) ^ (1 / 2 - δ) / gamma5ClassicalProduct x))

noncomputable def gamma5ClassicalRemainder {i : ℕ} (N : ℕ) (δ : ℝ)
    (W : Fin i → Finset ℕ) (X : Finset Gamma5ClassicalLabel)
    (z : Gamma5ClassicalLabel → ℝ) : ℝ :=
  ∑ x ∈ X, (convolutionCoeff W x.1 : ℝ) *
    ordinaryRosserRemainder true N (gamma5ClassicalProduct x)
      (wuVariableRosserLevel N δ (gamma5ClassicalProduct x)) (z x)

theorem gamma5Classical_sifted_mul_prime {A n p : ℕ} {z : ℝ}
    (hp : p.Prime) (hz : z ≤ (p : ℝ)) :
    Sifted A n z ↔ Sifted (A * p) n z := by
  constructor
  · intro h r hr hc hrz
    exact h r hr (Nat.coprime_mul_iff_right.mp hc).1 hrz
  · intro h r hr hc hrz
    have hrp : r ≠ p := by
      intro he
      subst r
      exact (not_lt_of_ge hz) hrz
    exact h r hr (Nat.coprime_mul_iff_right.mpr
      ⟨hc, (Nat.coprime_primes hr hp).mpr hrp⟩) hrz

theorem gamma5Classical_source_count_eq {N d p q : ℕ} {z : ℝ}
    (hp : p.Prime) (hq : q.Prime) (hzp : z ≤ (p : ℝ)) (hzq : z ≤ (q : ℝ)) :
    sourceSieveCount N (d * p * q) (d * N) z =
      sourceSieveCount N (d * p * q) ((d * p * q) * N) z := by
  unfold sourceSieveCount
  congr 2
  ext r
  simp only [sourceSieveCarrier, mem_filter]
  have h := gamma5Classical_sifted_mul_prime (A := d * N) (n := N - r) hp hzp
  have h' := gamma5Classical_sifted_mul_prime (A := d * N * p) (n := N - r) hq hzq
  have he : d * N * p * q = d * p * q * N := by ring
  rw [he] at h'
  exact and_congr_right fun _ => and_congr_right fun _ =>
    and_congr_right fun _ => h.trans h'

theorem gamma5Classical_source_count_antitone (N d A : ℕ) {z w : ℝ}
    (hzw : z ≤ w) :
    (sourceSieveCount N d A w : ℝ) ≤ (sourceSieveCount N d A z : ℝ) := by
  have hsub : sourceSieveCarrier N d A w ⊆ sourceSieveCarrier N d A z := by
    intro p hp
    obtain ⟨hp, hprime, hd, hs⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨hp, hprime, hd,
      fun r hr hc hz => hs r hr hc (hz.trans_le hzw)⟩
  unfold sourceSieveCount
  exact_mod_cast card_le_card hsub

theorem gamma5Classical_AP_expansion {i : ℕ} (N Q : ℕ)
    (W : Fin i → Finset ℕ) (P : Finset ℕ) :
    convolutionAPError N Q (Fin.cons P (Fin.cons P W)) =
      ∑ x ∈ boxConvolutionSupport W ×ˢ (P ×ˢ P),
        (convolutionCoeff W x.1 : ℝ) *
          ∑ r ∈ (Icc 1 (Q / gamma5ClassicalProduct x)).filter
              (fun r => r.Coprime (gamma5ClassicalProduct x * N)),
            |primeAPError N (gamma5ClassicalProduct x * r) N| := by
  rw [convolutionAPError_eq_support_sum]
  change (∑ m ∈ boxConvolutionSupport (Fin.cons P (Fin.cons P W)),
    (convolutionCoeff (Fin.cons P (Fin.cons P W)) m : ℝ) *
      ∑ r ∈ (Icc 1 (Q / m)).filter (fun r => r.Coprime (m * N)),
        |primeAPError N (m * r) N|) = _
  rw [boxConvolution_sum_cons, boxConvolution_sum_cons]
  simp only [sum_product, mul_sum, gamma5ClassicalProduct]
  rfl

theorem gamma5Classical_masked_remainder_le {i : ℕ} (N : ℕ) (δ : ℝ)
    (W : Fin i → Finset ℕ) (P : Finset ℕ)
    (X : Finset Gamma5ClassicalLabel)
    (hX : X ⊆ boxConvolutionSupport W ×ˢ (P ×ˢ P))
    (z : Gamma5ClassicalLabel → ℝ) :
    |gamma5ClassicalRemainder N δ W X z| ≤
      convolutionAPError N (convolutionModulusCutoff N δ) (Fin.cons P (Fin.cons P W)) := by
  rw [gamma5Classical_AP_expansion]
  unfold gamma5ClassicalRemainder
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ x ∈ X, (convolutionCoeff W x.1 : ℝ) *
        ∑ r ∈ (Icc 1 (convolutionModulusCutoff N δ / gamma5ClassicalProduct x)).filter
            (fun r => r.Coprime (gamma5ClassicalProduct x * N)),
          |primeAPError N (gamma5ClassicalProduct x * r) N| := by
      apply sum_le_sum
      intro x _
      rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      exact ordinaryRosserRemainder_le_AP (z x)
        (wuVariableRosserLevel_eq_combined N (gamma5ClassicalProduct x) δ).le
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg hX (fun x _ _ =>
      mul_nonneg (Nat.cast_nonneg _) (sum_nonneg (fun r _ => abs_nonneg _)))

end Wu2008DoubleSieve

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.Gamma5ClassicalGeometry

namespace Wu2008DoubleSieve

open Finset Real Filter

open scoped Classical Topology

noncomputable def gamma5ClassicalAlpha (k : ℕ) (δ : ℝ) : ℝ :=
  wuLocalExponent k δ / (2 * gamma5ClassicalS)

noncomputable def gamma5ClassicalLevel (N : ℕ) (δ : ℝ)
    (x : Gamma5ClassicalLabel) : ℝ :=
  (N : ℝ) ^ (1 / 2 - δ) / gamma5ClassicalProduct x

end Wu2008DoubleSieve

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.Gamma5ClassicalBV

namespace Wu2008DoubleSieve

open Finset Real Filter

open scoped Classical Topology

noncomputable def gamma5ClassicalLargePrimes (N : ℕ) (α : ℝ) : Finset ℕ :=
  (range (N + 1)).filter (fun p => p.Prime ∧ p.Coprime N ∧ (N : ℝ) ^ α ≤ (p : ℝ))

end Wu2008DoubleSieve

end
