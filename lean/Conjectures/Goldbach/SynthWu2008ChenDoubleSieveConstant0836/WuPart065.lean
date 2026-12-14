import Mathlib
import Conjectures.Goldbach.SynthWu2008ChenDoubleSieveConstant0836.WuPart061
import Conjectures.Goldbach.SynthWu2008ChenDoubleSieveConstant0836.WuPart062
import Conjectures.Goldbach.SynthWu2008ChenDoubleSieveConstant0836.WuPart063

-- Adapted from subfish-zhou/goldbach-lean, Apache-2.0.

section

-- Source: MathlibNt.Wu2008DoubleSieve.ReboxingBoundaryR2ReverseRaw

namespace Wu2008DoubleSieve

open Finset Real

open scoped Classical

theorem reboxingGeometricRaw_le_raw_add_left_R1 {i k N r : ℕ} {δ Δ s t : ℝ}
    {V : Fin i → ℝ} (hN : 4 ≤ N)
    (hb : wuSourceBox k δ N i Δ V) (hs : 0 < s)
    (hr : reboxingAlpha ((N : ℝ) ^ (1 / 2 - δ) / (∏ l, V l)) Δ t r ≤
      ((N : ℝ) ^ (1 / 2 - δ) / (∏ l, V l)) ^ (1 / s)) :
    reboxingGeometricRaw N δ Δ V t r ≤
      reboxingRawPrimeSum false N δ s t (convolutionWuWindows N Δ V) +
        reboxingR1 N δ Δ V t t 0 := by
  let W := convolutionWuWindows N Δ V
  let Q := (N : ℝ) ^ (1 / 2 - δ)
  let q := Q / (∏ l, V l)
  have hNreal : (1 : ℝ) < N := by exact_mod_cast (show 1 < N by omega)
  have hΔ : 1 < Δ := by
    have hL := log_pos hNreal
    have hpow := rpow_pos_of_pos hL (-4 : ℝ)
    linarith [hb.2.1]
  have hV : ∀ j, 0 < V j := fun j =>
    (rpow_pos_of_pos (by linarith : (0 : ℝ) < N) _).trans_le (hb.2.2.2.2.1 j)
  have hQ : 0 < Q := rpow_pos_of_pos (by linarith) _
  have hq : 0 < q := div_pos hQ (prod_pos (fun j _ => hV j))
  have hpart := reboxingAlpha_convolution_sum_partition (t := t) hq hΔ N r W
    (fun d p => (sourceSieveCount N (d * p) ((d * p) * N) p : ℝ))
  change _ = reboxingGeometricRaw N δ Δ V t r at hpart
  rw [← hpart]
  unfold reboxingRawPrimeSum reboxingR1 reboxingBoundaryCount
  simp only [Bool.false_eq_true, ite_false, W, Nat.cast_zero, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro d hd
  rw [← mul_add]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  let A := primeWindow N (reboxingAlpha q Δ t 0) (reboxingAlpha q Δ t r)
  let B := primeWindow N (reboxingAlpha q Δ t 0) (wuLocalCutoff N δ d t)
  let S := primeWindow N (wuLocalCutoff N δ d t) (wuLocalCutoff N δ d s)
  let F : ℕ → ℝ := fun p => sourceSieveCount N (d * p) ((d * p) * N) p
  have hupper := (reboxing_support_cutoff_bounds hQ.le (by linarith : 0 < Δ) hV hs hd).1
  have hsub : A ⊆ S ∪ B := by
    intro p hp
    obtain ⟨hpp, hpc, hpl, hpu⟩ := mem_primeWindow.mp hp
    by_cases hc : (p : ℝ) < wuLocalCutoff N δ d t
    · exact mem_union_right _ (mem_primeWindow.mpr ⟨hpp, hpc, hpl, hc⟩)
    · exact mem_union_left _ (mem_primeWindow.mpr
        ⟨hpp, hpc, le_of_not_gt hc, hpu.trans_le (hr.trans hupper)⟩)
  have hdis : Disjoint S B := by
    apply Finset.disjoint_left.mpr
    intro p hp hp'
    have h1 := (mem_primeWindow.mp hp).2.2.1
    have h2 := (mem_primeWindow.mp hp').2.2.2
    linarith
  have hsum : (∑ p ∈ A, F p) ≤ (∑ p ∈ S, F p) + ∑ p ∈ B, F p := by
    rw [← Finset.sum_union hdis]
    apply Finset.sum_le_sum_of_subset_of_nonneg hsub
    intro p _ _
    dsimp [F]
    simp only [sourceSieveCount, Int.cast_natCast]
    positivity
  have hBsum : (∑ p ∈ B, F p) =
      ∑ p ∈ B, (sourceSieveCount N (d * p) (d * N) p : ℝ) := by
    apply Finset.sum_congr rfl
    intro p hp
    change (sourceSieveCount N (d * p) ((d * p) * N) p : ℝ) = _
    rw [reboxing_source_count_prime_modulus_eq N d (mem_primeWindow.mp hp).1]
  rw [hBsum] at hsum
  exact hsum

theorem reboxingRawPrimeSum_lower_geometric (k : ℕ) {δ ε : ℝ}
    (hδ : 0 < δ) (hδhi : δ ≤ 1 / 10) (hε : 0 < ε) :
    ∃ T : ℕ, 4 ≤ T ∧ ∀ N0 : ℕ, T ≤ N0 → ∀ N : ℕ, N0 ≤ N → Even N →
      ∀ (i : ℕ) (Δ : ℝ) (V : Fin i → ℝ), wuSourceBox k δ N i Δ V →
      ∀ s t : ℝ, 2 ≤ s → s ≤ t → t ≤ 10 →
      let q := (N : ℝ) ^ (1 / 2 - δ) / (∏ l, V l)
      ∃ r : ℕ, reboxingAlpha q Δ t r ≤ q ^ (1 / s) ∧
        q ^ (1 / s) < reboxingAlpha q Δ t (r + 1) ∧
        reboxingGeometricMain false k N0 N δ Δ V t r
            (fun j => reboxingS2 q Δ t i (j + 1)) -
          ε * boxTheta N ((N : ℝ) ^ (1 / 2 - δ)) (convolutionWuWindows N Δ V) ≤
        reboxingRawPrimeSum true N δ s t (convolutionWuWindows N Δ V) := by
  have hε3 : 0 < ε / 3 := by positivity
  obtain ⟨T1, hT14, hlower⟩ := reboxingGeometricRaw_lower_s2 k hδ hδhi hε3
  obtain ⟨T2, hR1⟩ := reboxingR1_relative k hδ hδhi hε3
  obtain ⟨T3, hraw⟩ := wu_raw_prime_transport_relative k hδ
    (by linarith : δ < 1 / 2) hε3
  refine ⟨max T1 (max T2 T3), hT14.trans (le_max_left _ _), ?_⟩
  intro N0 hN0 N hN he i Δ V hb s t hs hst ht
  have h1 : T1 ≤ N0 := (le_max_left _ _).trans hN0
  have h2 : T2 ≤ N :=
    (le_max_left _ _).trans ((le_max_right _ _).trans (hN0.trans hN))
  have h3 : T3 ≤ N :=
    (le_max_right _ _).trans ((le_max_right _ _).trans (hN0.trans hN))
  have hN4 : 4 ≤ N := hT14.trans (h1.trans hN)
  let q := (N : ℝ) ^ (1 / 2 - δ) / (∏ l, V l)
  obtain ⟨r, hrlo, hrhi, hmain⟩ := hlower N0 h1 N hN he i Δ V hb s t hs hst ht
  refine ⟨r, hrlo, hrhi, ?_⟩
  have hfinite := reboxingGeometricRaw_le_raw_add_left_R1 hN4 hb
    (show 0 < s by linarith) hrlo
  have hNreal : (1 : ℝ) < N := by exact_mod_cast (show 1 < N by omega)
  have hΔ : 1 < Δ := by
    have hpow := rpow_pos_of_pos (log_pos hNreal) (-4 : ℝ)
    linarith [hb.2.1]
  have hV : ∀ j, 0 < V j := fun j =>
    (rpow_pos_of_pos (by linarith : (0 : ℝ) < N) _).trans_le (hb.2.2.2.2.1 j)
  have hq : 0 < q := div_pos (rpow_pos_of_pos (by linarith : (0 : ℝ) < N) _)
    (prod_pos (fun j _ => hV j))
  have hzero : reboxingAlpha q Δ t (0 : ℕ) ≤ q ^ (1 / t) ∧
      q ^ (1 / t) < reboxingAlpha q Δ t ((0 : ℕ) + 1) := by
    constructor
    · simp [reboxingAlpha]
    · simpa [reboxingAlpha] using
        mul_lt_mul_of_pos_left hΔ (rpow_pos_of_pos hq (1 / t))
  have hleft := (hR1 N h2 he i Δ V hb t t (hs.trans hst) le_rfl ht 0 hzero).2
  have hrepeat := (hraw N h3 he i Δ V hb s t hs hst ht).2
  linarith

end Wu2008DoubleSieve

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.ReboxingLowerNormalizationBoundary

namespace Wu2008DoubleSieve

open Finset Filter Real

open scoped Classical Topology

open AnalyticNumberTheory.LargeSieve.Bombieri1965Richert418

theorem reboxingLowerNormalization_parameter_mem {q D Δ s t p : ℝ} {i : ℕ}
    (hq : 1 < q) (hΔ : 1 < Δ) (hs : 2 ≤ s) (hst : s ≤ t) (ht10 : t ≤ 10)
    (hDlo : q ≤ D) (hDhi : D ≤ q * Δ ^ i)
    (hmesh : 10 * (i : ℝ) * log Δ ≤ log q)
    (hp : q ^ (1 / t) ≤ p) (hp' : p < D ^ (1 / s)) :
    1 ≤ log D / log p - 1 ∧ log D / log p - 1 ≤ 10 := by
  have hq0 : 0 < q := by linarith
  have hD0 : 0 < D := hq0.trans_le hDlo
  have hΔ0 : 0 < Δ := by linarith
  have hs0 : 0 < s := by linarith
  have ht0 : 0 < t := by linarith
  have hp1 : 1 < p := (one_lt_rpow hq (by positivity : 0 < 1 / t)).trans_le hp
  have hLp : 0 < log p := log_pos hp1
  have hlow : log q / t ≤ log p := by
    have hh := log_le_log (rpow_pos_of_pos hq0 _) hp
    rw [log_rpow hq0] at hh
    convert hh using 1
    ring
  have hhigh : log p ≤ log D / s := by
    have hh := log_le_log (by linarith : 0 < p) hp'.le
    rw [log_rpow hD0] at hh
    convert hh using 1
    ring
  have hLD : log D ≤ log q + (i : ℝ) * log Δ := by
    have hh := log_le_log hD0 hDhi
    simpa [log_mul hq0.ne' (pow_pos hΔ0 i).ne', log_pow] using hh
  constructor
  · have hh := (le_div_iff₀ hs0).1 hhigh
    have hratio : 2 ≤ log D / log p := (le_div_iff₀ hLp).2 (by nlinarith)
    linarith
  · have hLq : 0 < log q := log_pos hq
    have hten : log q / 10 ≤ log p :=
      (div_le_div_of_nonneg_left hLq.le ht0 ht10).trans hlow
    have hratio : log D / log p ≤ 11 := (div_le_iff₀ hLp).2 (by nlinarith)
    linarith

noncomputable def reboxingLowerTerminalAbsolute {i : ℕ} (k N0 N : ℕ)
    (δ Δ : ℝ) (V : Fin i → ℝ) (s t : ℝ) (r : ℕ) : ℝ :=
  4 * logarithmicIntegral N *
    ∑ d ∈ boxConvolutionSupport (convolutionWuWindows N Δ V),
      ((convolutionCoeff (convolutionWuWindows N Δ V) d : ℝ) *
        wuSingularSeries (d * N) /
        ((Nat.totient d : ℝ) * log ((N : ℝ) ^ (1 / 2 - δ) / d))) *
      ∑ p ∈ primeWindow N
          (reboxingAlpha ((N : ℝ) ^ (1 / 2 - δ) / (∏ j, V j)) Δ t r)
          (((N : ℝ) ^ (1 / 2 - δ) / d) ^ (1 / s)),
        |wuEffectiveCoefficient false (k + 1) δ N0
          (log ((N : ℝ) ^ (1 / 2 - δ) / d) / log p - 1) /
          (((p : ℝ) - 2) *
            (1 - log (p : ℝ) / log ((N : ℝ) ^ (1 / 2 - δ) / d)))|

theorem reboxingLowerTerminalAbsolute_relative (k : ℕ) {δ ε : ℝ}
    (hδ : 0 < δ) (hδhi : δ ≤ 1 / 10) (hε : 0 < ε) :
    ∃ T : ℕ, 4 ≤ T ∧ ∀ N0 : ℕ, T ≤ N0 → ∀ N : ℕ, N0 ≤ N →
      ∀ (i : ℕ) (Δ : ℝ) (V : Fin i → ℝ), wuSourceBox k δ N i Δ V →
      ∀ s t : ℝ, 2 ≤ s → s ≤ t → t ≤ 10 → ∀ r : ℕ,
      (reboxingAlpha ((N : ℝ) ^ (1 / 2 - δ) / (∏ j, V j)) Δ t r ≤
          ((N : ℝ) ^ (1 / 2 - δ) / (∏ j, V j)) ^ (1 / s) ∧
        ((N : ℝ) ^ (1 / 2 - δ) / (∏ j, V j)) ^ (1 / s) <
          reboxingAlpha ((N : ℝ) ^ (1 / 2 - δ) / (∏ j, V j)) Δ t (r + 1)) →
      0 ≤ reboxingLowerTerminalAbsolute k N0 N δ Δ V s t r ∧
        reboxingLowerTerminalAbsolute k N0 N δ Δ V s t r ≤
          ε * boxTheta N ((N : ℝ) ^ (1 / 2 - δ)) (convolutionWuWindows N Δ V) := by
  let α := δ ^ (k + 2)
  let K := 2 * ((k : ℝ) + 1)
  let B := 2 * K / α + 2
  have hα : 0 < α := pow_pos hδ _
  have hK : 0 < K := by dsimp [K]; positivity
  obtain ⟨T1, hT1⟩ := reboxing_short_prime_mass hα hK
  obtain ⟨T2, _, hT2⟩ := reboxing_parameter_mesh_eventually k hδ hδhi
  obtain ⟨T3, hT3⟩ := eventually_atTop.mp
    (wuEffectiveCoefficient_uniform_abs_le_eleven false (k + 1) (by omega)
      hδ (by linarith : δ < 1 / 2))
  have hlogt : Tendsto (fun N : ℕ => log (N : ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  obtain ⟨T4, hT4⟩ := eventually_atTop.mp
    (((tendsto_rpow_atTop hα).comp tendsto_natCast_atTop_atTop).eventually
      (eventually_ge_atTop (4 : ℝ)))
  obtain ⟨T5, hT5⟩ := eventually_atTop.mp
    (((tendsto_pow_atTop (by decide : 5 ≠ 0)).comp hlogt).eventually
      (eventually_ge_atTop (44 * B / ε)))
  refine ⟨max 4 (max T1 (max T2 (max T3 (max T4 T5)))), le_max_left _ _, ?_⟩
  intro N0 hN0 N hN i Δ V hb s t hs hst ht r hr
  have hN4 : 4 ≤ N := (le_max_left _ _).trans (hN0.trans hN)
  have hN01 : T1 ≤ N0 := by omega
  have hN02 : T2 ≤ N0 := by omega
  have hN03 : T3 ≤ N0 := by omega
  have hN04 : T4 ≤ N0 := by omega
  have hN05 : T5 ≤ N0 := by omega
  let Q := (N : ℝ) ^ (1 / 2 - δ)
  let W := convolutionWuWindows N Δ V
  let q := Q / (∏ j, V j)
  let Y := reboxingAlpha q Δ t r
  let Z := fun d : ℕ => (Q / d) ^ (1 / s)
  let g := fun d p : ℕ => wuEffectiveCoefficient false (k + 1) δ N0
    (log (Q / d) / log p - 1)
  have hNreal : (1 : ℝ) < N := by exact_mod_cast (show 1 < N by omega)
  have hL : 0 < log (N : ℝ) := log_pos hNreal
  have hNpos : (0 : ℝ) < N := by linarith
  have hQpos : 0 < Q := rpow_pos_of_pos hNpos _
  have hVpos : ∀ j, 0 < V j :=
    fun j => (rpow_pos_of_pos hNpos _).trans_le (hb.2.2.2.2.1 j)
  obtain ⟨hΔ, hq, hmesh⟩ := hT2 N (hN02.trans hN) i Δ V hb
  have hΔpos : 0 < Δ := by linarith
  have hqpos : 0 < q := by dsimp [q, Q]; linarith
  have hsupport := fun d hd => reboxing_support_level_bounds hQpos.le hΔpos hVpos
    (N := N) (d := d) hd
  have hheight := hT4 N (hN04.trans hN)
  have hend : ∀ d ∈ boxConvolutionSupport W, (N : ℝ) ^ α ≤ Y ∧ Y ≤ Z d ∧
      log (Z d / Y) ≤ K / log (N : ℝ) ^ (4 : ℕ) := by
    intro d hd
    exact reboxingR1_endpoint_bounds hN4 hδ hδhi hb hs hst ht hr hd
  have hYlo : q ^ (1 / t) ≤ Y := by
    simpa only [reboxingAlpha_zero] using
      (reboxingAlpha_strictMono (t := t) hqpos hΔ).monotone
        (show (0 : ℝ) ≤ r by positivity)
  have hprime : ∀ d ∈ boxConvolutionSupport W,
      (∑ p ∈ primeWindow N Y (Z d),
        |g d p / (((p : ℝ) - 2) * (1 - log (p : ℝ) / log (Q / d)))|) ≤
          44 * B / log (N : ℝ) ^ (5 : ℕ) := by
    intro d hd
    have hD : 1 < Q / d := hq.trans_le (hsupport d hd).1
    have hmass := hT1 N (hN01.trans hN) Y (Z d) (hend d hd).1
      (hend d hd).2.1 (hend d hd).2.2
    have hZupper : Z d ≤ (Q / d) ^ (1 / 2 : ℝ) :=
      rpow_le_rpow_of_exponent_le hD.le
        (one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 2) hs)
    calc
      _ ≤ 4 * 11 * ∑ p ∈ primeWindow N Y (Z d), (1 : ℝ) / p := by
        apply reboxing_prime_absolute_term_sum_le (g d) hD
          (hheight.trans (hend d hd).1) hZupper (by norm_num)
        intro p hp
        obtain ⟨_, _, hpY, hpZ⟩ := mem_primeWindow.mp hp
        have hu := reboxingLowerNormalization_parameter_mem hq hΔ hs hst ht
          (hsupport d hd).1 (hsupport d hd).2 hmesh (hYlo.trans hpY) hpZ
        exact hT3 N0 hN03 _ hu
      _ ≤ 4 * 11 * (B / log (N : ℝ) ^ (5 : ℕ)) :=
        mul_le_mul_of_nonneg_left hmass (by norm_num)
      _ = _ := by ring
  have hli0 : 0 ≤ logarithmicIntegral N :=
    (by positivity : (0 : ℝ) ≤ N / (2 * log N)).trans (box_trueLi_lower hN4)
  have hw : ∀ d ∈ boxConvolutionSupport W,
      0 ≤ (convolutionCoeff W d : ℝ) * wuSingularSeries (d * N) /
        ((Nat.totient d : ℝ) * log (Q / d)) := by
    intro d hd
    have hd0 := (reboxing_support_product_bounds hΔpos (fun j => (hVpos j).le) hd).1
    have hD : 1 < Q / d := hq.trans_le (hsupport d hd).1
    exact div_nonneg (mul_nonneg (Nat.cast_nonneg _)
      (wuSingularSeries_pos _ (Nat.mul_pos hd0 (by omega))).le)
      (mul_nonneg (Nat.cast_nonneg _) (log_pos hD).le)
  have hθ : 0 ≤ boxTheta N Q W := by
    unfold boxTheta
    exact mul_nonneg (mul_nonneg (by norm_num) hli0) (sum_nonneg hw)
  have hfinite : reboxingLowerTerminalAbsolute k N0 N δ Δ V s t r ≤
      (44 * B / log (N : ℝ) ^ (5 : ℕ)) * boxTheta N Q W := by
    unfold reboxingLowerTerminalAbsolute boxTheta
    rw [mul_left_comm (44 * B / log (N : ℝ) ^ (5 : ℕ))]
    apply mul_le_mul_of_nonneg_left _ (mul_nonneg (by norm_num) hli0)
    calc
      _ ≤ ∑ d ∈ boxConvolutionSupport W,
          ((convolutionCoeff W d : ℝ) * wuSingularSeries (d * N) /
            ((Nat.totient d : ℝ) * log (Q / d))) * (44 * B / log (N : ℝ) ^ (5 : ℕ)) := by
        apply sum_le_sum
        intro d hd
        exact mul_le_mul_of_nonneg_left (hprime d hd) (hw d hd)
      _ = _ := by rw [← sum_mul, mul_comm]
  have hpay : 44 * B / log (N : ℝ) ^ (5 : ℕ) ≤ ε := by
    apply (div_le_iff₀ (by positivity)).2
    have hh := (div_le_iff₀ hε).1 (hT5 N (hN05.trans hN))
    dsimp only [Function.comp_apply] at hh
    nlinarith
  refine ⟨?_, hfinite.trans (mul_le_mul_of_nonneg_right hpay hθ)⟩
  unfold reboxingLowerTerminalAbsolute
  apply mul_nonneg (mul_nonneg (by norm_num) hli0)
  exact sum_nonneg fun d hd => mul_nonneg (hw d hd) (sum_nonneg fun _ _ => abs_nonneg _)

end Wu2008DoubleSieve

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.ReboxingLowerNormalization

namespace Wu2008DoubleSieve

open Finset Filter Real

open scoped Classical Topology

open AnalyticNumberTheory.LargeSieve.Bombieri1965Richert418

theorem wu_inserted_theta_lower_coefficient {N d p : ℕ} {Q a b B : ℝ}
    (hN : 0 < N) (hd : 0 < d) (hp : p.Prime) (hp2 : 2 < p) (hpN : p.Coprime N)
    (hQ : 1 < Q / d) (hupper : (p : ℝ) ≤ (Q / d) ^ (1 / 2 : ℝ))
    (hab : a ≤ b) (haB : a ≤ B) (hB : 0 ≤ B) :
    (wuSingularSeries (d * N) / ((Nat.totient d : ℝ) * log (Q / d))) *
        (a / (((p : ℝ) - 2) * (1 - log (p : ℝ) / log (Q / d)))) ≤
      b * (wuSingularSeries ((d * p) * N) /
        ((Nat.totient (d * p) : ℝ) * log (Q / (d * p)))) +
      B * (wuSingularSeries (d * N) / ((Nat.totient d : ℝ) * log (Q / d))) *
        (if p ∣ d then 1 / (((p : ℝ) - 2) * (1 - log (p : ℝ) / log (Q / d))) else 0) := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hp2r : (2 : ℝ) < p := by exact_mod_cast hp2
  have hratio := reboxing_log_ratio_half hQ hp0 hupper
  have hh : 0 < 1 - log (p : ℝ) / log (Q / d) := by linarith
  let w := wuSingularSeries (d * N) / ((Nat.totient d : ℝ) * log (Q / d))
  have hw : 0 ≤ w := div_nonneg (wuSingularSeries_pos _ (Nat.mul_pos hd hN)).le
    (mul_nonneg (Nat.cast_nonneg _) (log_pos hQ).le)
  rw [wu_inserted_theta_weight hN hd hp hp2 hpN hQ]
  by_cases hpd : p ∣ d
  · rw [ite_eq_left hpd]
    let E := (1 / (p : ℝ)) / (1 - log (p : ℝ) / log (Q / d))
    let F := 1 / (((p : ℝ) - 2) * (1 - log (p : ℝ) / log (Q / d)))
    have hE : 0 ≤ E := by dsimp [E]; positivity
    have hEF : E ≤ F := by
      dsimp [E, F]
      rw [div_div]
      exact one_div_le_one_div_of_le (mul_pos (by linarith) hh)
        (mul_le_mul_of_nonneg_right (by linarith) hh.le)
    have h1 := mul_le_mul_of_nonneg_right hab hE
    have h2 := mul_le_mul_of_nonneg_right haB (sub_nonneg.mpr hEF)
    have h3 := mul_nonneg hB hE
    have hscalar : a * F ≤ b * E + B * F := by nlinarith
    have hm := mul_le_mul_of_nonneg_left hscalar hw
    convert hm using 1
    · dsimp [w, F]
      ring
    · simp only [w, E, F, ite_eq_left hpd]
      ring
  · rw [ite_eq_right hpd]
    have hscalar := mul_le_mul_of_nonneg_right hab
      (show 0 ≤ (1 / ((p : ℝ) - 2)) / (1 - log (p : ℝ) / log (Q / d)) by positivity)
    have hm := mul_le_mul_of_nonneg_left hscalar hw
    convert hm using 1
    · dsimp [w]
      rw [div_div]
      ring
    · simp only [w, ite_eq_right hpd]
      ring

noncomputable def reboxingLowerGeometricPrime {i : ℕ} (k N0 N : ℕ)
    (δ Δ : ℝ) (V : Fin i → ℝ) (t : ℝ) (r : ℕ) : ℝ :=
  4 * logarithmicIntegral N *
    ∑ d ∈ boxConvolutionSupport (convolutionWuWindows N Δ V),
      ((convolutionCoeff (convolutionWuWindows N Δ V) d : ℝ) *
        wuSingularSeries (d * N) /
        ((Nat.totient d : ℝ) * log ((N : ℝ) ^ (1 / 2 - δ) / d))) *
      ∑ p ∈ primeWindow N
          (reboxingAlpha ((N : ℝ) ^ (1 / 2 - δ) / (∏ l, V l)) Δ t 0)
          (reboxingAlpha ((N : ℝ) ^ (1 / 2 - δ) / (∏ l, V l)) Δ t r),
        wuEffectiveCoefficient false (k + 1) δ N0
          (log ((N : ℝ) ^ (1 / 2 - δ) / d) / log p - 1) /
          (((p : ℝ) - 2) * (1 - log (p : ℝ) / log ((N : ℝ) ^ (1 / 2 - δ) / d)))

theorem reboxingLowerGeometricPrime_le_main_add_repeated (k : ℕ) {δ : ℝ}
    (hδ : 0 < δ) (hδhi : δ ≤ 1 / 10) :
    ∃ T : ℕ, 4 ≤ T ∧ ∀ N0 : ℕ, T ≤ N0 → ∀ N : ℕ, N0 ≤ N →
      ∀ (i : ℕ) (Δ : ℝ) (V : Fin i → ℝ), wuSourceBox k δ N i Δ V →
      ∀ s t : ℝ, 2 ≤ s → s ≤ t → t ≤ 10 → ∀ r : ℕ,
      let q := (N : ℝ) ^ (1 / 2 - δ) / (∏ l, V l)
      (reboxingAlpha q Δ t r ≤ q ^ (1 / s) ∧
        q ^ (1 / s) < reboxingAlpha q Δ t (r + 1)) →
      reboxingLowerGeometricPrime k N0 N δ Δ V t r ≤
        reboxingGeometricMain false k N0 N δ Δ V t r
          (fun j => reboxingS2 q Δ t i (j + 1)) +
        11 * reboxingRepeatedTheta N ((N : ℝ) ^ (1 / 2 - δ)) (δ ^ (k + 2))
          (convolutionWuWindows N Δ V) := by
  obtain ⟨T1, hT14, hparameters⟩ := reboxing_source_parameters k hδ hδhi
  obtain ⟨T2, hT2⟩ := eventually_atTop.mp
    (wu_effective_threshold_uniform_monotone false (k + 1) (by omega)
      hδ (by linarith : δ < 1 / 2))
  obtain ⟨T3, hT3⟩ := eventually_atTop.mp
    (wuEffectiveCoefficient_uniform_abs_le_eleven false (k + 1) (by omega)
      hδ (by linarith : δ < 1 / 2))
  obtain ⟨T4, hT4⟩ := eventually_atTop.mp
    (((tendsto_rpow_atTop (pow_pos hδ (k + 2))).comp tendsto_natCast_atTop_atTop).eventually
      (eventually_ge_atTop (4 : ℝ)))
  refine ⟨max T1 (max T2 (max T3 T4)), hT14.trans (le_max_left _ _), ?_⟩
  intro N0 hN0 N hN i Δ V hb s t hs hst ht r
  dsimp only
  intro hr
  have h1 : T1 ≤ N := (le_max_left _ _).trans (hN0.trans hN)
  have h2 : T2 ≤ N0 := by omega
  have h3 : T3 ≤ N0 := by omega
  have h4 : T4 ≤ N := by omega
  have hN4 : 4 ≤ N := hT14.trans h1
  let Q := (N : ℝ) ^ (1 / 2 - δ)
  let q := Q / (∏ l, V l)
  let W := convolutionWuWindows N Δ V
  let f := wuEffectiveCoefficient false (k + 1) δ N0
  let u := fun d p : ℕ => log (Q / d) / log p - 1
  let w := fun d : ℕ => wuSingularSeries (d * N) / ((Nat.totient d : ℝ) * log (Q / d))
  let K := fun d p : ℕ => 1 / (((p : ℝ) - 2) * (1 - log (p : ℝ) / log (Q / d)))
  let P := primeWindow N (reboxingAlpha q Δ t 0) (reboxingAlpha q Δ t r)
  let Pj := fun j : ℕ => primeWindow N (reboxingAlpha q Δ t j) (reboxingAlpha q Δ t (j + 1))
  let I := fun d p : ℕ => wuSingularSeries ((d * p) * N) /
    ((Nat.totient (d * p) : ℝ) * log (Q / ((d : ℝ) * p)))
  let E := 4 * logarithmicIntegral N *
    ∑ d ∈ boxConvolutionSupport W, (convolutionCoeff W d : ℝ) * w d *
      ∑ p ∈ P, if p ∣ d then K d p else 0
  have hNreal : (1 : ℝ) < N := by exact_mod_cast (show 1 < N by omega)
  have hQpos : 0 < Q := rpow_pos_of_pos (by linarith) _
  have hV : ∀ l, 0 < V l := fun l =>
    (rpow_pos_of_pos (by linarith : (0 : ℝ) < N) _).trans_le (hb.2.2.2.2.1 l)
  have hΔ : 1 < Δ := by
    have hh := rpow_pos_of_pos (log_pos hNreal) (-4 : ℝ)
    linarith [hb.2.1]
  have hΔ0 : 0 < Δ := by linarith
  have hq : 1 < q := (one_lt_rpow hNreal (pow_pos hδ _)).trans_le
    (reboxing_box_level_ge_lower (by omega) hδ hδhi hb)
  have hq0 : 0 < q := by linarith
  have hD := fun d hd => reboxing_support_level_bounds hQpos.le hΔ0 hV (N := N) (d := d) hd
  have hsupport := fun d hd => wu_buchstab_prime_window_bounds (show 2 ≤ N by omega)
    hδ (by linarith : δ < 1 / 2) hb hs hst ht (d := d) hd
  have hw (d : ℕ) (hd : d ∈ boxConvolutionSupport W) : 0 ≤ w d :=
    div_nonneg (wuSingularSeries_pos _ (Nat.mul_pos (hsupport d hd).1 (by omega))).le
      (mul_nonneg (Nat.cast_nonneg _) (log_pos (hsupport d hd).2.2.1).le)
  have hli : 0 ≤ 4 * logarithmicIntegral N :=
    mul_nonneg (by norm_num) ((by positivity : (0 : ℝ) ≤ N / (2 * log N)).trans
      (box_trueLi_lower hN4))
  have hmono : MonotoneOn f (Set.Icc 1 10) := hT2 N0 h2
  obtain ⟨r0, hr0lo, hr0hi, hpdata⟩ := hparameters N h1 i Δ V hb s t hs hst ht
  have heqr : r = r0 := reboxingAlpha_terminal_unique hq0 hΔ hr ⟨hr0lo, hr0hi⟩
  subst r0
  have hgeom (d : ℕ) (hd : d ∈ boxConvolutionSupport W) (p : ℕ) (hp : p ∈ P) :
      (N : ℝ) ^ (δ ^ (k + 2)) ≤ p ∧
        (p : ℝ) < (Q / d) ^ (1 / 2 : ℝ) := by
    obtain ⟨_, _, hlo, hhi⟩ := mem_primeWindow.mp hp
    have hheight := reboxing_endpoint_lower (show 2 ≤ N by omega) hδ hδhi hb
      (show 0 < t by linarith) ht (le_refl (q ^ (1 / t)))
    have hupper := (reboxing_support_cutoff_bounds hQpos.le hΔ0 hV
      (show 0 < s by linarith) hd).1
    refine ⟨hheight.trans (by simpa only [reboxingAlpha_zero] using hlo), ?_⟩
    exact (hhi.trans_le (hr.1.trans hupper)).trans_le (hsupport d hd).2.2.2.2
  have hpoint (j : ℕ) (hj : j ∈ range r) (d : ℕ) (hd : d ∈ boxConvolutionSupport W)
      (p : ℕ) (hp : p ∈ Pj j) :
      w d * (f (u d p) * K d p) ≤
        f (reboxingS2 q Δ t i (j + 1)) * I d p +
          11 * w d * (if p ∣ d then K d p else 0) := by
    have hpj := hpdata (j + 1) (by omega) (by have := mem_range.mp hj; omega)
    simp only [Nat.cast_add, Nat.cast_one, add_sub_cancel_right] at hpj
    have hu := hpj.2.2.2.2.2.2.2 d hd p hp
    have hmem : p ∈ P := by
      have hh := mem_primeWindow.mp hp
      have hm := (reboxingAlpha_strictMono (t := t) hq0 hΔ).monotone
      exact mem_primeWindow.mpr ⟨hh.1, hh.2.1,
        (hm (by positivity : (0 : ℝ) ≤ j)).trans hh.2.2.1,
        hh.2.2.2.trans_le (hm (by exact_mod_cast mem_range.mp hj))⟩
    have hp4 : (4 : ℝ) ≤ p := (hT4 N h4).trans (hgeom d hd p hmem).1
    have hp2 : 2 < p := by exact_mod_cast (show (2 : ℝ) < p by linarith)
    have hm := hmono ⟨hu.2.2.1, hu.2.2.2.1⟩
      ⟨hpj.2.2.2.2.2.1, hpj.2.2.2.2.2.2.1⟩ hu.2.1
    have hbnd := (le_abs_self (f (u d p))).trans (hT3 N0 h3 _ ⟨hu.2.2.1, hu.2.2.2.1⟩)
    have hh := wu_inserted_theta_lower_coefficient (show 0 < N by omega) (hsupport d hd).1
      (mem_primeWindow.mp hp).1 hp2 (mem_primeWindow.mp hp).2.1
      (hsupport d hd).2.2.1 (hgeom d hd p hmem).2.le hm hbnd (by norm_num : (0 : ℝ) ≤ 11)
    simpa only [w, u, f, K, I, q, Q, div_eq_mul_inv, one_mul] using hh
  have hfinite : reboxingLowerGeometricPrime k N0 N δ Δ V t r ≤
      reboxingGeometricMain false k N0 N δ Δ V t r
        (fun j => reboxingS2 q Δ t i (j + 1)) + 11 * E := by
    have hp := reboxingAlpha_convolution_sum_partition (t := t) hq0 hΔ N r W
      (fun d p => w d * (f (u d p) * K d p))
    have he := reboxingAlpha_convolution_sum_partition (t := t) hq0 hΔ N r W
      (fun d p => w d * (if p ∣ d then K d p else 0))
    have hsum : (∑ j ∈ range r, ∑ d ∈ boxConvolutionSupport W,
        (convolutionCoeff W d : ℝ) * ∑ p ∈ Pj j, w d * (f (u d p) * K d p)) ≤
      ∑ j ∈ range r, ∑ d ∈ boxConvolutionSupport W,
        (convolutionCoeff W d : ℝ) * ∑ p ∈ Pj j,
          (f (reboxingS2 q Δ t i (j + 1)) * I d p +
            11 * w d * (if p ∣ d then K d p else 0)) := by
      apply sum_le_sum
      intro j hj
      apply sum_le_sum
      intro d hd
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      exact sum_le_sum (fun p hp => hpoint j hj d hd p hp)
    have hh := mul_le_mul_of_nonneg_left hsum hli
    rw [← hp] at hh
    have he' : E = 4 * logarithmicIntegral N *
        ∑ j ∈ range r, ∑ d ∈ boxConvolutionSupport W,
          (convolutionCoeff W d : ℝ) * ∑ p ∈ Pj j,
            w d * (if p ∣ d then K d p else 0) := by
      rw [← he]
      dsimp [E, P]
      simp only [mul_sum, mul_assoc]
    rw [he']
    unfold reboxingGeometricMain
    simp only [boxTheta_cons]
    convert hh using 1
    · simp only [reboxingLowerGeometricPrime, w, f, u, K, W, q, Q,
        mul_sum, div_eq_mul_inv, mul_inv_rev, one_mul]
      apply sum_congr rfl
      intro d hd
      apply sum_congr rfl
      intro p hp
      ring
    · simp only [Pj, w, f, K, I, W, q, Q,
        mul_sum, sum_add_distrib, mul_add, div_eq_mul_inv, mul_inv_rev, one_mul]
      congr 1 <;>
        (apply sum_congr rfl
         intro j hj
         apply sum_congr rfl
         intro d hd
         apply sum_congr rfl
         intro p hp
         ring)
  have hE : E ≤ reboxingRepeatedTheta N Q (δ ^ (k + 2)) W := by
    unfold reboxingRepeatedTheta
    dsimp only [E]
    apply mul_le_mul_of_nonneg_left _ hli
    apply sum_le_sum
    intro d hd
    have hcoef : 0 ≤ (convolutionCoeff W d : ℝ) * w d :=
      mul_nonneg (Nat.cast_nonneg _) (hw d hd)
    have hsub : P.filter (fun p => p ∣ d) ⊆
        (primeWindow N ((N : ℝ) ^ (δ ^ (k + 2))) ((Q / d) ^ (1 / 2 : ℝ))).filter
          (fun p => p ∣ d) := by
      intro p hp
      obtain ⟨hp, hpd⟩ := mem_filter.mp hp
      have hp' := mem_primeWindow.mp hp
      exact mem_filter.mpr ⟨mem_primeWindow.mpr
        ⟨hp'.1, hp'.2.1, (hgeom d hd p hp).1, (hgeom d hd p hp).2⟩, hpd⟩
    have hsump : (∑ p ∈ P, if p ∣ d then K d p else 0) ≤
        ∑ p ∈ (primeWindow N ((N : ℝ) ^ (δ ^ (k + 2)))
          ((Q / d) ^ (1 / 2 : ℝ))).filter (fun p => p ∣ d), K d p := by
      rw [← sum_filter]
      apply sum_le_sum_of_subset_of_nonneg hsub
      intro p hp _
      have hp' := mem_primeWindow.mp (mem_filter.mp hp).1
      exact (reboxing_prime_weight_le_four_div (hsupport d hd).2.2.1
        ((hT4 N h4).trans hp'.2.2.1) hp'.2.2.2.le).1
    convert mul_le_mul_of_nonneg_left hsump hcoef using 1
    dsimp [w, K]
    ring
  exact hfinite.trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left hE (show (0 : ℝ) ≤ 11 by norm_num)))

end Wu2008DoubleSieve

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.ReboxingLowerNormalizationTotal

namespace Wu2008DoubleSieve

open Finset Real

open scoped Classical

open AnalyticNumberTheory.LargeSieve.Bombieri1965Richert418

private theorem wu499_real_prime_window_split (N : ℕ) {a b c : ℝ}
    (hab : a ≤ b) (hbc : b ≤ c) (f : ℕ → ℝ) :
    (∑ p ∈ primeWindow N a c, f p) =
      (∑ p ∈ primeWindow N a b, f p) + ∑ p ∈ primeWindow N b c, f p := by
  have he : primeWindow N a c = primeWindow N a b ∪ primeWindow N b c := by
    ext p
    simp only [mem_union, mem_primeWindow]
    constructor
    · rintro ⟨hp, hcop, hlo, hhi⟩
      by_cases h : (p : ℝ) < b
      · exact Or.inl ⟨hp, hcop, hlo, h⟩
      · exact Or.inr ⟨hp, hcop, le_of_not_gt h, hhi⟩
    · rintro (⟨hp, hcop, hlo, hhi⟩ | ⟨hp, hcop, hlo, hhi⟩)
      · exact ⟨hp, hcop, hlo, hhi.trans_le hbc⟩
      · exact ⟨hp, hcop, hab.trans hlo, hhi⟩
  rw [he, sum_union]
  exact disjoint_left.mpr (fun p hp hq =>
    (not_lt_of_ge (mem_primeWindow.mp hq).2.2.1) (mem_primeWindow.mp hp).2.2.2)

theorem reboxingLowerPrime_le_geometric_add_boundaries {i k N0 N r : ℕ}
    {δ Δ s t : ℝ} {V : Fin i → ℝ}
    (hN : 4 ≤ N) (hδ : 0 < δ) (hδhi : δ ≤ 1 / 10)
    (hb : wuSourceBox k δ N i Δ V) (hs : 2 ≤ s) (hst : s ≤ t) (ht : t ≤ 10)
    (hr : reboxingAlpha ((N : ℝ) ^ (1 / 2 - δ) / (∏ l, V l)) Δ t r ≤
      ((N : ℝ) ^ (1 / 2 - δ) / (∏ l, V l)) ^ (1 / s)) :
    reboxingPrimeSum false N δ s t (convolutionWuWindows N Δ V)
        (fun d p => wuEffectiveCoefficient false (k + 1) δ N0
          (log ((N : ℝ) ^ (1 / 2 - δ) / d) / log p - 1)) ≤
      reboxingLowerGeometricPrime k N0 N δ Δ V t r +
        reboxingR3Absolute false k N0 N δ Δ V t +
        reboxingLowerTerminalAbsolute k N0 N δ Δ V s t r := by
  let Q := (N : ℝ) ^ (1 / 2 - δ)
  let q := Q / (∏ l, V l)
  let W := convolutionWuWindows N Δ V
  let f := wuEffectiveCoefficient false (k + 1) δ N0
  let F := fun d p : ℕ => f (log (Q / d) / log p - 1) /
    (((p : ℝ) - 2) * (1 - log (p : ℝ) / log (Q / d)))
  let w := fun d : ℕ => (convolutionCoeff W d : ℝ) * wuSingularSeries (d * N) /
    ((Nat.totient d : ℝ) * log (Q / d))
  have hNreal : (1 : ℝ) < N := by exact_mod_cast (show 1 < N by omega)
  have hQpos : 0 < Q := rpow_pos_of_pos (by linarith) _
  have hV : ∀ l, 0 < V l := fun l =>
    (rpow_pos_of_pos (by linarith : (0 : ℝ) < N) _).trans_le (hb.2.2.2.2.1 l)
  have hΔ : 1 < Δ := by
    have hh := rpow_pos_of_pos (log_pos hNreal) (-4 : ℝ)
    linarith [hb.2.1]
  have hΔ0 : 0 < Δ := by linarith
  have hq0 : 0 < q := div_pos hQpos (prod_pos (fun l _ => hV l))
  have hsupport := fun d hd => wu_buchstab_prime_window_bounds (show 2 ≤ N by omega)
    hδ (by linarith : δ < 1 / 2) hb hs hst ht (d := d) hd
  have hw (d : ℕ) (hd : d ∈ boxConvolutionSupport W) : 0 ≤ w d :=
    div_nonneg (mul_nonneg (Nat.cast_nonneg _)
      (wuSingularSeries_pos _ (Nat.mul_pos (hsupport d hd).1 (by omega))).le)
      (mul_nonneg (Nat.cast_nonneg _) (log_pos (hsupport d hd).2.2.1).le)
  have hli : 0 ≤ 4 * logarithmicIntegral N :=
    mul_nonneg (by norm_num) ((by positivity : (0 : ℝ) ≤ N / (2 * log N)).trans
      (box_trueLi_lower hN))
  have hfibre (d : ℕ) (hd : d ∈ boxConvolutionSupport W) :
      (∑ p ∈ primeWindow N (wuLocalCutoff N δ d t) (wuLocalCutoff N δ d s), F d p) ≤
        (∑ p ∈ primeWindow N (reboxingAlpha q Δ t 0) (reboxingAlpha q Δ t r), F d p) +
        (∑ p ∈ primeWindow N (q ^ (1 / t)) (wuLocalCutoff N δ d t), |F d p|) +
        (∑ p ∈ primeWindow N (reboxingAlpha q Δ t r) (wuLocalCutoff N δ d s), |F d p|) := by
    have hA : reboxingAlpha q Δ t 0 ≤ reboxingAlpha q Δ t r :=
      (reboxingAlpha_strictMono (t := t) hq0 hΔ).monotone (by positivity)
    have hBD : reboxingAlpha q Δ t r ≤ wuLocalCutoff N δ d s :=
      hr.trans ((reboxing_support_cutoff_bounds hQpos.le hΔ0 hV
        (show 0 < s by linarith) hd).1)
    have hAC : reboxingAlpha q Δ t 0 ≤ wuLocalCutoff N δ d t := by
      rw [reboxingAlpha_zero]
      exact (reboxing_support_cutoff_bounds hQpos.le hΔ0 hV
        (show 0 < t by linarith) hd).1
    have hCD : wuLocalCutoff N δ d t ≤ wuLocalCutoff N δ d s :=
      rpow_le_rpow_of_exponent_le (hsupport d hd).2.2.1.le
        (one_div_le_one_div_of_le (by linarith : 0 < s) hst)
    have hsplit1 := wu499_real_prime_window_split N hA hBD (F d)
    have hsplit2 := wu499_real_prime_window_split N hAC hCD (F d)
    have hleft := (neg_le_abs
      (∑ p ∈ primeWindow N (reboxingAlpha q Δ t 0) (wuLocalCutoff N δ d t), F d p)).trans
      (abs_sum_le_sum_abs _ _)
    have hright : (∑ p ∈ primeWindow N (reboxingAlpha q Δ t r) (wuLocalCutoff N δ d s),
        F d p) ≤ ∑ p ∈ primeWindow N (reboxingAlpha q Δ t r) (wuLocalCutoff N δ d s),
        |F d p| := sum_le_sum (fun p _ => le_abs_self _)
    simp only [reboxingAlpha_zero] at hsplit1 hsplit2 hleft ⊢
    linarith
  unfold reboxingPrimeSum reboxingLowerGeometricPrime reboxingR3Absolute reboxingLowerTerminalAbsolute
  simp only [Bool.false_eq_true, ite_false]
  rw [← mul_add, ← mul_add]
  apply mul_le_mul_of_nonneg_left _ hli
  simp only [← sum_add_distrib]
  apply sum_le_sum
  intro d hd
  simpa only [w, F, f, W, q, Q, mul_add, wuLocalCutoff] using
    mul_le_mul_of_nonneg_left (hfibre d hd) (hw d hd)

theorem reboxingRawPrimeSum_lower_prime (k : ℕ) {δ ε : ℝ}
    (hδ : 0 < δ) (hδhi : δ ≤ 1 / 10) (hε : 0 < ε) :
    ∃ T : ℕ, 4 ≤ T ∧ ∀ N0 : ℕ, T ≤ N0 → ∀ N : ℕ, N0 ≤ N → Even N →
      ∀ (i : ℕ) (Δ : ℝ) (V : Fin i → ℝ), wuSourceBox k δ N i Δ V →
      ∀ s t : ℝ, 2 ≤ s → s ≤ t → t ≤ 10 →
      reboxingPrimeSum false N δ s t (convolutionWuWindows N Δ V)
          (fun d p => wuEffectiveCoefficient false (k + 1) δ N0
            (log ((N : ℝ) ^ (1 / 2 - δ) / d) / log p - 1)) -
        ε * boxTheta N ((N : ℝ) ^ (1 / 2 - δ)) (convolutionWuWindows N Δ V) ≤
      reboxingRawPrimeSum true N δ s t (convolutionWuWindows N Δ V) := by
  have hε4 : 0 < ε / 4 := by positivity
  obtain ⟨T1, hT14, hraw⟩ := reboxingRawPrimeSum_lower_geometric k hδ hδhi hε4
  obtain ⟨T2, _, hnorm⟩ := reboxingLowerGeometricPrime_le_main_add_repeated k hδ hδhi
  obtain ⟨T3, hrepeat⟩ := wu_reboxing_repeated_theta_relative k hδ
    (by linarith : δ < 1 / 2) (pow_pos hδ (k + 2))
    (show 0 < ε / 44 by positivity)
  obtain ⟨T4, _, hleft⟩ := reboxingR3Absolute_relative k hδ hδhi hε4
  obtain ⟨T5, _, hright⟩ := reboxingLowerTerminalAbsolute_relative k hδ hδhi hε4
  refine ⟨max T1 (max T2 (max T3 (max T4 T5))), hT14.trans (le_max_left _ _), ?_⟩
  intro N0 hN0 N hN he i Δ V hb s t hs hst ht
  have h1 : T1 ≤ N0 := by omega
  have h2 : T2 ≤ N0 := by omega
  have h3 : T3 ≤ N := by omega
  have h4 : T4 ≤ N0 := by omega
  have h5 : T5 ≤ N0 := by omega
  have hN4 : 4 ≤ N := hT14.trans (h1.trans hN)
  obtain ⟨r, hrlo, hrhi, hrawmain⟩ := hraw N0 h1 N hN he i Δ V hb s t hs hst ht
  have hnormal := hnorm N0 h2 N hN i Δ V hb s t hs hst ht r ⟨hrlo, hrhi⟩
  have hrep := hrepeat N h3 i Δ V hb
  have hl := (hleft N0 h4 N hN i Δ V hb t (hs.trans hst) ht false).2
  have hr := (hright N0 h5 N hN i Δ V hb s t hs hst ht r ⟨hrlo, hrhi⟩).2
  have hwindow := reboxingLowerPrime_le_geometric_add_boundaries (N0 := N0)
    hN4 hδ hδhi hb hs hst ht hrlo
  linarith

end Wu2008DoubleSieve

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.Omega2RawBlocks

namespace Wu2008DoubleSieve

open Finset Real

open scoped Classical

noncomputable def omega2GeometricRaw {i : ℕ} (N : ℕ) (δ Δ : ℝ)
    (V : Fin i → ℝ) (t : ℝ) (r : ℕ) : ℝ :=
  ∑ j ∈ range r, ∑ d ∈ boxConvolutionSupport (convolutionWuWindows N Δ V),
    (convolutionCoeff (convolutionWuWindows N Δ V) d : ℝ) *
    ∑ p ∈ primeWindow N
      (reboxingAlpha ((N : ℝ) ^ (1 / 2 - δ) / (∏ l, V l)) Δ t j)
      (reboxingAlpha ((N : ℝ) ^ (1 / 2 - δ) / (∏ l, V l)) Δ t (j + 1)),
      (sourceSieveCount N (d * p) ((d * p) * N) (wuLocalCutoff N δ d t) : ℝ)

theorem omega2GeometricRaw_eq_cutoff_sub_error {i : ℕ} (N : ℕ) (δ Δ : ℝ)
    (V : Fin i → ℝ) (t : ℝ) (r : ℕ) :
    omega2GeometricRaw N δ Δ V t r =
      reboxingGeometricCutoff N δ Δ V t r
        (fun j => omega2ParameterTransform t
          (reboxingS2 ((N : ℝ) ^ (1 / 2 - δ) / (∏ l, V l)) Δ t i (j + 1))) -
      omega2CutoffError N δ Δ V t r := by
  unfold omega2GeometricRaw reboxingGeometricCutoff omega2CutoffError
  simp only [Finset.sum_sub_distrib, mul_sub]
  ring

theorem omega2GeometricRaw_lower (k : ℕ) {δ ε : ℝ}
    (hδ : 0 < δ) (hδhi : δ ≤ 1 / 10) (hε : 0 < ε) :
    ∃ T : ℕ, 4 ≤ T ∧ ∀ N0 : ℕ, T ≤ N0 → ∀ N : ℕ, N0 ≤ N → Even N →
      ∀ (i : ℕ) (Δ : ℝ) (V : Fin i → ℝ), wuSourceBox k δ N i Δ V →
      ∀ s t : ℝ, 2 ≤ s → s ≤ t → 3 ≤ t → t ≤ 5 →
      let q := (N : ℝ) ^ (1 / 2 - δ) / (∏ l, V l)
      ∃ r : ℕ, reboxingAlpha q Δ t r ≤ q ^ (1 / s) ∧
        q ^ (1 / s) < reboxingAlpha q Δ t (r + 1) ∧
        reboxingGeometricMain false k N0 N δ Δ V t r
            (fun j => omega2ParameterTransform t (reboxingS2 q Δ t i (j + 1))) -
          ε * boxTheta N ((N : ℝ) ^ (1 / 2 - δ)) (convolutionWuWindows N Δ V) ≤
        omega2GeometricRaw N δ Δ V t r := by
  obtain ⟨T1, hT14, hblocks⟩ := wu_reboxed_block_upper_lower k hδ hδhi
  obtain ⟨T2, _, hparameters⟩ := reboxing_source_parameters k hδ hδhi
  obtain ⟨T3, herror⟩ := omega2CutoffError_relative k hδ hδhi hε
  refine ⟨max T1 (max T2 T3), hT14.trans (le_max_left _ _), ?_⟩
  intro N0 hN0 N hN he i Δ V hb s t hs hst ht3 ht5
  have h1 : T1 ≤ N0 := by omega
  have h2 : T2 ≤ N := by omega
  have h3 : T3 ≤ N := by omega
  let q := (N : ℝ) ^ (1 / 2 - δ) / (∏ l, V l)
  have ht10 : t ≤ 10 := by linarith
  obtain ⟨r, hrlo, hrhi, hp⟩ := hparameters N h2 i Δ V hb s t hs hst ht10
  refine ⟨r, hrlo, hrhi, ?_⟩
  have hcut :
      reboxingGeometricMain false k N0 N δ Δ V t r
          (fun j => omega2ParameterTransform t (reboxingS2 q Δ t i (j + 1))) ≤
        reboxingGeometricCutoff N δ Δ V t r
          (fun j => omega2ParameterTransform t (reboxingS2 q Δ t i (j + 1))) := by
    unfold reboxingGeometricCutoff reboxingGeometricMain
    apply Finset.sum_le_sum
    intro j hj
    have hpj := hp (j + 1) (by omega) (by have := mem_range.mp hj; omega)
    simp only [Nat.cast_add, Nat.cast_one, add_sub_cancel_right] at hpj
    have hdom := omega2ParameterTransform_domain ht3 ht5 hpj.2.2.2.2.2.1
    have hcmp := hblocks N0 h1 N hN he i Δ V hb s t
      (reboxingAlpha q Δ t (j + 1)) hs (by linarith) ht10 hpj.1 hpj.2.1
      (omega2ParameterTransform t (reboxingS2 q Δ t i (j + 1))) hdom.1 hdom.2
    have hprev := hpj.2.2.1
    simpa only [q, hprev, wuEffectiveCoefficient, Bool.false_eq_true, ↓reduceIte,
      Nat.cast_add, Nat.cast_one] using hcmp.1
  have herr := (herror N h3 he i Δ V hb s t hs hst ht3 ht5 r hrlo).2
  rw [omega2GeometricRaw_eq_cutoff_sub_error]
  exact sub_le_sub hcut herr

theorem omega2_source_count_prime_modulus_eq (N d : ℕ) {p : ℕ} {z : ℝ}
    (hp : p.Prime) (hz : z ≤ p) :
    sourceSieveCount N (d * p) ((d * p) * N) z =
      sourceSieveCount N (d * p) (d * N) z := by
  have hprod : ordinarySievePrimeProduct ((d * p) * N) z =
      ordinarySievePrimeProduct (d * N) z := by
    unfold ordinarySievePrimeProduct
    rw [show (d * p) * N = p * (d * N) by ring,
      primeWindow_mul_of_prime_above (d * N) hp hz]
  have hc : sourceSieveCarrier N (d * p) ((d * p) * N) z =
      sourceSieveCarrier N (d * p) (d * N) z := by
    ext n
    simp only [sourceSieveCarrier, mem_filter, sifted_iff_product_coprime, hprod]
  exact congrArg (fun S : Finset ℕ => (S.card : ℤ)) hc

theorem omega2GeometricRaw_le_actual_add_left {i k N r : ℕ} {δ Δ s t : ℝ}
    {V : Fin i → ℝ} (hN : 4 ≤ N)
    (hb : wuSourceBox k δ N i Δ V) (hs : 0 < s)
    (hr : reboxingAlpha ((N : ℝ) ^ (1 / 2 - δ) / (∏ l, V l)) Δ t r ≤
      ((N : ℝ) ^ (1 / 2 - δ) / (∏ l, V l)) ^ (1 / s)) :
    omega2GeometricRaw N δ Δ V t r ≤
      wuOmega2Sum N δ s t (convolutionWuWindows N Δ V) +
        reboxingR1 N δ Δ V t t 0 := by
  let W := convolutionWuWindows N Δ V
  let Q := (N : ℝ) ^ (1 / 2 - δ)
  let q := Q / (∏ l, V l)
  have hNreal : (1 : ℝ) < N := by exact_mod_cast (show 1 < N by omega)
  have hΔ : 1 < Δ := by
    have hh := rpow_pos_of_pos (log_pos hNreal) (-4 : ℝ)
    linarith [hb.2.1]
  have hV : ∀ j, 0 < V j := fun j =>
    (rpow_pos_of_pos (by linarith : (0 : ℝ) < N) _).trans_le (hb.2.2.2.2.1 j)
  have hQ : 0 < Q := rpow_pos_of_pos (by linarith) _
  have hq : 0 < q := div_pos hQ (prod_pos (fun j _ => hV j))
  have hpart := reboxingAlpha_convolution_sum_partition (t := t) hq hΔ N r W
    (fun d p => (sourceSieveCount N (d * p) ((d * p) * N) (wuLocalCutoff N δ d t) : ℝ))
  change _ = omega2GeometricRaw N δ Δ V t r at hpart
  rw [← hpart]
  unfold wuOmega2Sum wuOmega2 reboxingR1 reboxingBoundaryCount
  simp only [W, Nat.cast_zero, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro d hd
  rw [← mul_add]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  let A := primeWindow N (reboxingAlpha q Δ t 0) (reboxingAlpha q Δ t r)
  let B := primeWindow N (reboxingAlpha q Δ t 0) (wuLocalCutoff N δ d t)
  let S := primeWindow N (wuLocalCutoff N δ d t) (wuLocalCutoff N δ d s)
  let F : ℕ → ℝ := fun p => sourceSieveCount N (d * p) ((d * p) * N) (wuLocalCutoff N δ d t)
  have hupper := (reboxing_support_cutoff_bounds hQ.le (by linarith : 0 < Δ) hV hs hd).1
  have hsub : A ⊆ S ∪ B := by
    intro p hp
    obtain ⟨hpp, hpc, hpl, hpu⟩ := mem_primeWindow.mp hp
    by_cases hc : (p : ℝ) < wuLocalCutoff N δ d t
    · exact mem_union_right _ (mem_primeWindow.mpr ⟨hpp, hpc, hpl, hc⟩)
    · exact mem_union_left _ (mem_primeWindow.mpr
        ⟨hpp, hpc, le_of_not_gt hc, hpu.trans_le (hr.trans hupper)⟩)
  have hdis : Disjoint S B := by
    apply Finset.disjoint_left.mpr
    intro p hp hp'
    exact (not_lt_of_ge (mem_primeWindow.mp hp).2.2.1) (mem_primeWindow.mp hp').2.2.2
  have hsum : (∑ p ∈ A, F p) ≤ (∑ p ∈ S, F p) + ∑ p ∈ B, F p := by
    rw [← Finset.sum_union hdis]
    apply Finset.sum_le_sum_of_subset_of_nonneg hsub
    intro p _ _
    dsimp [F]
    simp only [sourceSieveCount, Int.cast_natCast]
    positivity
  have hSsum : (∑ p ∈ S, F p) =
      ∑ p ∈ S, (sourceSieveCount N (d * p) (d * N) (wuLocalCutoff N δ d t) : ℝ) := by
    apply sum_congr rfl
    intro p hp
    dsimp [F]
    rw [omega2_source_count_prime_modulus_eq N d (mem_primeWindow.mp hp).1
      (mem_primeWindow.mp hp).2.2.1]
  have hBsum : (∑ p ∈ B, F p) ≤
      ∑ p ∈ B, (sourceSieveCount N (d * p) (d * N) p : ℝ) := by
    apply sum_le_sum
    intro p hp
    have hwin := mem_primeWindow.mp hp
    rw [← reboxing_source_count_prime_modulus_eq N d hwin.1]
    have hsub' : sourceSieveCarrier N (d * p) ((d * p) * N) (wuLocalCutoff N δ d t) ⊆
        sourceSieveCarrier N (d * p) ((d * p) * N) p := by
      intro n hn
      obtain ⟨hnN, hnP, hnd, hnz⟩ := mem_filter.mp hn
      exact mem_filter.mpr ⟨hnN, hnP, hnd, fun q hq hc hz => hnz q hq hc (hz.trans hwin.2.2.2)⟩
    simpa only [F, sourceSieveCount, Int.cast_natCast] using
      (show ((sourceSieveCarrier N (d * p) ((d * p) * N) (wuLocalCutoff N δ d t)).card : ℝ) ≤
        (sourceSieveCarrier N (d * p) ((d * p) * N) p).card by exact_mod_cast card_le_card hsub')
  rw [hSsum] at hsum
  exact hsum.trans (add_le_add le_rfl hBsum)

theorem omega2Raw_lower_geometric (k : ℕ) {δ ε : ℝ}
    (hδ : 0 < δ) (hδhi : δ ≤ 1 / 10) (hε : 0 < ε) :
    ∃ T : ℕ, 4 ≤ T ∧ ∀ N0 : ℕ, T ≤ N0 → ∀ N : ℕ, N0 ≤ N → Even N →
      ∀ (i : ℕ) (Δ : ℝ) (V : Fin i → ℝ), wuSourceBox k δ N i Δ V →
      ∀ s t : ℝ, 2 ≤ s → s ≤ t → 3 ≤ t → t ≤ 5 →
      let q := (N : ℝ) ^ (1 / 2 - δ) / (∏ l, V l)
      ∃ r : ℕ, reboxingAlpha q Δ t r ≤ q ^ (1 / s) ∧
        q ^ (1 / s) < reboxingAlpha q Δ t (r + 1) ∧
        reboxingGeometricMain false k N0 N δ Δ V t r
            (fun j => omega2ParameterTransform t (reboxingS2 q Δ t i (j + 1))) -
          ε * boxTheta N ((N : ℝ) ^ (1 / 2 - δ)) (convolutionWuWindows N Δ V) ≤
        wuOmega2Sum N δ s t (convolutionWuWindows N Δ V) := by
  obtain ⟨T1, hT14, hraw⟩ := omega2GeometricRaw_lower k hδ hδhi (half_pos hε)
  obtain ⟨T2, hR1⟩ := reboxingR1_relative k hδ hδhi (half_pos hε)
  refine ⟨max T1 T2, hT14.trans (le_max_left _ _), ?_⟩
  intro N0 hN0 N hN he i Δ V hb s t hs hst ht3 ht5
  have h1 : T1 ≤ N0 := by omega
  have h2 : T2 ≤ N := by omega
  have hN4 : 4 ≤ N := by omega
  obtain ⟨r, hrlo, hrhi, hmain⟩ := hraw N0 h1 N hN he i Δ V hb s t hs hst ht3 ht5
  refine ⟨r, hrlo, hrhi, ?_⟩
  have hfinite := omega2GeometricRaw_le_actual_add_left hN4 hb (by linarith : 0 < s) hrlo
  have hNreal : (1 : ℝ) < N := by exact_mod_cast (show 1 < N by omega)
  have hΔ : 1 < Δ := by
    have hh := rpow_pos_of_pos (log_pos hNreal) (-4 : ℝ)
    linarith [hb.2.1]
  have hV : ∀ j, 0 < V j := fun j =>
    (rpow_pos_of_pos (by linarith : (0 : ℝ) < N) _).trans_le (hb.2.2.2.2.1 j)
  let q := (N : ℝ) ^ (1 / 2 - δ) / (∏ j, V j)
  have hq : 0 < q := div_pos (rpow_pos_of_pos (by linarith : (0 : ℝ) < N) _)
    (prod_pos (fun j _ => hV j))
  have hzero : reboxingAlpha q Δ t (0 : ℕ) ≤ q ^ (1 / t) ∧
      q ^ (1 / t) < reboxingAlpha q Δ t ((0 : ℕ) + 1) := by
    constructor
    · simp [reboxingAlpha]
    · simpa [reboxingAlpha] using mul_lt_mul_of_pos_left hΔ (rpow_pos_of_pos hq (1 / t))
  have hleft := (hR1 N h2 he i Δ V hb t t (by linarith) le_rfl
    (by linarith) 0 hzero).2
  linarith

end Wu2008DoubleSieve

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.Omega2ReboxingNormalization

namespace Wu2008DoubleSieve

open Finset Filter Real

open scoped Classical Topology

open AnalyticNumberTheory.LargeSieve.Bombieri1965Richert418

noncomputable def omega2GeometricPrime {i : ℕ} (k N0 N : ℕ)
    (δ Δ : ℝ) (V : Fin i → ℝ) (t : ℝ) (r : ℕ) : ℝ :=
  4 * logarithmicIntegral N *
    ∑ d ∈ boxConvolutionSupport (convolutionWuWindows N Δ V),
      ((convolutionCoeff (convolutionWuWindows N Δ V) d : ℝ) *
        wuSingularSeries (d * N) /
        ((Nat.totient d : ℝ) * log ((N : ℝ) ^ (1 / 2 - δ) / d))) *
      ∑ p ∈ primeWindow N
          (reboxingAlpha ((N : ℝ) ^ (1 / 2 - δ) / (∏ l, V l)) Δ t 0)
          (reboxingAlpha ((N : ℝ) ^ (1 / 2 - δ) / (∏ l, V l)) Δ t r),
        wuEffectiveCoefficient false (k + 1) δ N0
          (omega2ParameterTransform t (log ((N : ℝ) ^ (1 / 2 - δ) / d) / log p - 1)) /
          (((p : ℝ) - 2) * (1 - log (p : ℝ) / log ((N : ℝ) ^ (1 / 2 - δ) / d)))

theorem omega2GeometricPrime_le_main_add_repeated (k : ℕ) {δ : ℝ}
    (hδ : 0 < δ) (hδhi : δ ≤ 1 / 10) :
    ∃ T : ℕ, 4 ≤ T ∧ ∀ N0 : ℕ, T ≤ N0 → ∀ N : ℕ, N0 ≤ N →
      ∀ (i : ℕ) (Δ : ℝ) (V : Fin i → ℝ), wuSourceBox k δ N i Δ V →
      ∀ s t : ℝ, 2 ≤ s → s ≤ t → 3 ≤ t → t ≤ 5 → ∀ r : ℕ,
      let q := (N : ℝ) ^ (1 / 2 - δ) / (∏ l, V l)
      (reboxingAlpha q Δ t r ≤ q ^ (1 / s) ∧
        q ^ (1 / s) < reboxingAlpha q Δ t (r + 1)) →
      omega2GeometricPrime k N0 N δ Δ V t r ≤
        reboxingGeometricMain false k N0 N δ Δ V t r
          (fun j => omega2ParameterTransform t (reboxingS2 q Δ t i (j + 1))) +
        11 * reboxingRepeatedTheta N ((N : ℝ) ^ (1 / 2 - δ)) (δ ^ (k + 2))
          (convolutionWuWindows N Δ V) := by
  obtain ⟨T1, hT14, hparameters⟩ := reboxing_source_parameters k hδ hδhi
  obtain ⟨T2, hT2⟩ := eventually_atTop.mp
    (wu_effective_threshold_uniform_monotone false (k + 1) (by omega)
      hδ (by linarith : δ < 1 / 2))
  obtain ⟨T3, hT3⟩ := eventually_atTop.mp
    (wuEffectiveCoefficient_uniform_abs_le_eleven false (k + 1) (by omega)
      hδ (by linarith : δ < 1 / 2))
  obtain ⟨T4, hT4⟩ := eventually_atTop.mp
    (((tendsto_rpow_atTop (pow_pos hδ (k + 2))).comp tendsto_natCast_atTop_atTop).eventually
      (eventually_ge_atTop (4 : ℝ)))
  refine ⟨max T1 (max T2 (max T3 T4)), hT14.trans (le_max_left _ _), ?_⟩
  intro N0 hN0 N hN i Δ V hb s t hs hst ht3 ht5 r
  dsimp only
  intro hr
  have h1 : T1 ≤ N := by omega
  have h2 : T2 ≤ N0 := by omega
  have h3 : T3 ≤ N0 := by omega
  have h4 : T4 ≤ N := by omega
  have hN4 : 4 ≤ N := hT14.trans h1
  have ht : t ≤ 10 := by linarith
  let Q := (N : ℝ) ^ (1 / 2 - δ)
  let q := Q / (∏ l, V l)
  let W := convolutionWuWindows N Δ V
  let f := fun x => wuEffectiveCoefficient false (k + 1) δ N0 (omega2ParameterTransform t x)
  let u := fun d p : ℕ => log (Q / d) / log p - 1
  let w := fun d : ℕ => wuSingularSeries (d * N) / ((Nat.totient d : ℝ) * log (Q / d))
  let K := fun d p : ℕ => 1 / (((p : ℝ) - 2) * (1 - log (p : ℝ) / log (Q / d)))
  let P := primeWindow N (reboxingAlpha q Δ t 0) (reboxingAlpha q Δ t r)
  let Pj := fun j : ℕ => primeWindow N (reboxingAlpha q Δ t j) (reboxingAlpha q Δ t (j + 1))
  let I := fun d p : ℕ => wuSingularSeries ((d * p) * N) /
    ((Nat.totient (d * p) : ℝ) * log (Q / ((d : ℝ) * p)))
  let E := 4 * logarithmicIntegral N *
    ∑ d ∈ boxConvolutionSupport W, (convolutionCoeff W d : ℝ) * w d *
      ∑ p ∈ P, if p ∣ d then K d p else 0
  have hNreal : (1 : ℝ) < N := by exact_mod_cast (show 1 < N by omega)
  have hQpos : 0 < Q := rpow_pos_of_pos (by linarith) _
  have hV : ∀ l, 0 < V l := fun l =>
    (rpow_pos_of_pos (by linarith : (0 : ℝ) < N) _).trans_le (hb.2.2.2.2.1 l)
  have hΔ : 1 < Δ := by
    have hh := rpow_pos_of_pos (log_pos hNreal) (-4 : ℝ)
    linarith [hb.2.1]
  have hΔ0 : 0 < Δ := by linarith
  have hq : 1 < q := (one_lt_rpow hNreal (pow_pos hδ _)).trans_le
    (reboxing_box_level_ge_lower (by omega) hδ hδhi hb)
  have hq0 : 0 < q := by linarith
  have hsupport := fun d hd => wu_buchstab_prime_window_bounds (show 2 ≤ N by omega)
    hδ (by linarith : δ < 1 / 2) hb hs hst ht (d := d) hd
  have hw (d : ℕ) (hd : d ∈ boxConvolutionSupport W) : 0 ≤ w d :=
    div_nonneg (wuSingularSeries_pos _ (Nat.mul_pos (hsupport d hd).1 (by omega))).le
      (mul_nonneg (Nat.cast_nonneg _) (log_pos (hsupport d hd).2.2.1).le)
  have hli : 0 ≤ 4 * logarithmicIntegral N :=
    mul_nonneg (by norm_num) ((by positivity : (0 : ℝ) ≤ N / (2 * log N)).trans
      (box_trueLi_lower hN4))
  have hmono : MonotoneOn f (Set.Icc 1 10) := by
    intro a ha b hb hab
    exact hT2 N0 h2 (omega2ParameterTransform_domain ht3 ht5 ha.1)
      (omega2ParameterTransform_domain ht3 ht5 hb.1)
      (omega2ParameterTransform_mono (by linarith) ha.1 hab)
  have hfbound (x : ℝ) (hx : x ∈ Set.Icc 1 10) : |f x| ≤ 11 :=
    hT3 N0 h3 _ (omega2ParameterTransform_domain ht3 ht5 hx.1)
  obtain ⟨r0, hr0lo, hr0hi, hpdata⟩ := hparameters N h1 i Δ V hb s t hs hst ht
  have heqr : r = r0 := reboxingAlpha_terminal_unique hq0 hΔ hr ⟨hr0lo, hr0hi⟩
  subst r0
  have hgeom (d : ℕ) (hd : d ∈ boxConvolutionSupport W) (p : ℕ) (hp : p ∈ P) :
      (N : ℝ) ^ (δ ^ (k + 2)) ≤ p ∧ (p : ℝ) < (Q / d) ^ (1 / 2 : ℝ) := by
    obtain ⟨_, _, hlo, hhi⟩ := mem_primeWindow.mp hp
    have hheight := reboxing_endpoint_lower (show 2 ≤ N by omega) hδ hδhi hb
      (show 0 < t by linarith) ht (le_refl (q ^ (1 / t)))
    have hupper := (reboxing_support_cutoff_bounds hQpos.le hΔ0 hV
      (show 0 < s by linarith) hd).1
    refine ⟨hheight.trans (by simpa only [reboxingAlpha_zero] using hlo), ?_⟩
    exact (hhi.trans_le (hr.1.trans hupper)).trans_le (hsupport d hd).2.2.2.2
  have hpoint (j : ℕ) (hj : j ∈ range r) (d : ℕ) (hd : d ∈ boxConvolutionSupport W)
      (p : ℕ) (hp : p ∈ Pj j) :
      w d * (f (u d p) * K d p) ≤
        f (reboxingS2 q Δ t i (j + 1)) * I d p +
          11 * w d * (if p ∣ d then K d p else 0) := by
    have hpj := hpdata (j + 1) (by omega) (by have := mem_range.mp hj; omega)
    simp only [Nat.cast_add, Nat.cast_one, add_sub_cancel_right] at hpj
    have hu := hpj.2.2.2.2.2.2.2 d hd p hp
    have hmem : p ∈ P := by
      have hh := mem_primeWindow.mp hp
      have hm := (reboxingAlpha_strictMono (t := t) hq0 hΔ).monotone
      exact mem_primeWindow.mpr ⟨hh.1, hh.2.1,
        (hm (by positivity : (0 : ℝ) ≤ j)).trans hh.2.2.1,
        hh.2.2.2.trans_le (hm (by exact_mod_cast mem_range.mp hj))⟩
    have hp4 : (4 : ℝ) ≤ p := (hT4 N h4).trans (hgeom d hd p hmem).1
    have hp2 : 2 < p := by exact_mod_cast (show (2 : ℝ) < p by linarith)
    have hm := hmono ⟨hu.2.2.1, hu.2.2.2.1⟩
      ⟨hpj.2.2.2.2.2.1, hpj.2.2.2.2.2.2.1⟩ hu.2.1
    have hbnd := (le_abs_self (f (u d p))).trans (hfbound _ ⟨hu.2.2.1, hu.2.2.2.1⟩)
    have hh := wu_inserted_theta_lower_coefficient (show 0 < N by omega) (hsupport d hd).1
      (mem_primeWindow.mp hp).1 hp2 (mem_primeWindow.mp hp).2.1
      (hsupport d hd).2.2.1 (hgeom d hd p hmem).2.le hm hbnd (by norm_num : (0 : ℝ) ≤ 11)
    simpa only [w, u, f, K, I, q, Q, div_eq_mul_inv, one_mul] using hh
  have hfinite : omega2GeometricPrime k N0 N δ Δ V t r ≤
      reboxingGeometricMain false k N0 N δ Δ V t r
        (fun j => omega2ParameterTransform t (reboxingS2 q Δ t i (j + 1))) + 11 * E := by
    have hp := reboxingAlpha_convolution_sum_partition (t := t) hq0 hΔ N r W
      (fun d p => w d * (f (u d p) * K d p))
    have he := reboxingAlpha_convolution_sum_partition (t := t) hq0 hΔ N r W
      (fun d p => w d * (if p ∣ d then K d p else 0))
    have hsum : (∑ j ∈ range r, ∑ d ∈ boxConvolutionSupport W,
        (convolutionCoeff W d : ℝ) * ∑ p ∈ Pj j, w d * (f (u d p) * K d p)) ≤
      ∑ j ∈ range r, ∑ d ∈ boxConvolutionSupport W,
        (convolutionCoeff W d : ℝ) * ∑ p ∈ Pj j,
          (f (reboxingS2 q Δ t i (j + 1)) * I d p +
            11 * w d * (if p ∣ d then K d p else 0)) := by
      apply sum_le_sum
      intro j hj
      apply sum_le_sum
      intro d hd
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      exact sum_le_sum (fun p hp => hpoint j hj d hd p hp)
    have hh := mul_le_mul_of_nonneg_left hsum hli
    rw [← hp] at hh
    have he' : E = 4 * logarithmicIntegral N *
        ∑ j ∈ range r, ∑ d ∈ boxConvolutionSupport W,
          (convolutionCoeff W d : ℝ) * ∑ p ∈ Pj j,
            w d * (if p ∣ d then K d p else 0) := by
      rw [← he]
      dsimp [E, P]
      simp only [mul_sum, mul_assoc]
    rw [he']
    unfold reboxingGeometricMain
    simp only [boxTheta_cons]
    convert hh using 1
    · simp only [omega2GeometricPrime, w, f, u, K, W, q, Q,
        mul_sum, div_eq_mul_inv, mul_inv_rev, one_mul]
      apply sum_congr rfl
      intro d hd
      apply sum_congr rfl
      intro p hp
      ring
    · simp only [Pj, w, f, K, I, W, q, Q,
        mul_sum, sum_add_distrib, mul_add, div_eq_mul_inv, mul_inv_rev, one_mul]
      congr 1 <;>
        (apply sum_congr rfl
         intro j hj
         apply sum_congr rfl
         intro d hd
         apply sum_congr rfl
         intro p hp
         ring)
  have hE : E ≤ reboxingRepeatedTheta N Q (δ ^ (k + 2)) W := by
    unfold reboxingRepeatedTheta
    dsimp only [E]
    apply mul_le_mul_of_nonneg_left _ hli
    apply sum_le_sum
    intro d hd
    have hcoef : 0 ≤ (convolutionCoeff W d : ℝ) * w d :=
      mul_nonneg (Nat.cast_nonneg _) (hw d hd)
    have hsub : P.filter (fun p => p ∣ d) ⊆
        (primeWindow N ((N : ℝ) ^ (δ ^ (k + 2))) ((Q / d) ^ (1 / 2 : ℝ))).filter
          (fun p => p ∣ d) := by
      intro p hp
      obtain ⟨hp, hpd⟩ := mem_filter.mp hp
      have hp' := mem_primeWindow.mp hp
      exact mem_filter.mpr ⟨mem_primeWindow.mpr
        ⟨hp'.1, hp'.2.1, (hgeom d hd p hp).1, (hgeom d hd p hp).2⟩, hpd⟩
    have hsump : (∑ p ∈ P, if p ∣ d then K d p else 0) ≤
        ∑ p ∈ (primeWindow N ((N : ℝ) ^ (δ ^ (k + 2)))
          ((Q / d) ^ (1 / 2 : ℝ))).filter (fun p => p ∣ d), K d p := by
      rw [← sum_filter]
      apply sum_le_sum_of_subset_of_nonneg hsub
      intro p hp _
      have hp' := mem_primeWindow.mp (mem_filter.mp hp).1
      exact (reboxing_prime_weight_le_four_div (hsupport d hd).2.2.1
        ((hT4 N h4).trans hp'.2.2.1) hp'.2.2.2.le).1
    convert mul_le_mul_of_nonneg_left hsump hcoef using 1
    dsimp [w, K]
    ring
  exact hfinite.trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left hE (show (0 : ℝ) ≤ 11 by norm_num)))

end Wu2008DoubleSieve

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.Omega2ReboxingBoundary

namespace Wu2008DoubleSieve

open Finset Filter Real

open scoped Classical Topology

open AnalyticNumberTheory.LargeSieve.Bombieri1965Richert418

noncomputable def omega2BoundaryAbsolute {i : ℕ} (k N0 N : ℕ)
    (δ Δ : ℝ) (V : Fin i → ℝ) (s t : ℝ) (r : ℕ) : ℝ :=
  4 * logarithmicIntegral N *
    ∑ d ∈ boxConvolutionSupport (convolutionWuWindows N Δ V),
      ((convolutionCoeff (convolutionWuWindows N Δ V) d : ℝ) *
        wuSingularSeries (d * N) /
        ((Nat.totient d : ℝ) * log ((N : ℝ) ^ (1 / 2 - δ) / d))) *
      ∑ p ∈ primeWindow N
          (reboxingAlpha ((N : ℝ) ^ (1 / 2 - δ) / (∏ j, V j)) Δ t r)
          (((N : ℝ) ^ (1 / 2 - δ) / d) ^ (1 / s)),
        |wuEffectiveCoefficient false (k + 1) δ N0
          (omega2ParameterTransform t (log ((N : ℝ) ^ (1 / 2 - δ) / d) / log p - 1)) /
          (((p : ℝ) - 2) *
            (1 - log (p : ℝ) / log ((N : ℝ) ^ (1 / 2 - δ) / d)))|

theorem omega2BoundaryAbsolute_relative (k : ℕ) {δ ε : ℝ}
    (hδ : 0 < δ) (hδhi : δ ≤ 1 / 10) (hε : 0 < ε) :
    ∃ T : ℕ, 4 ≤ T ∧ ∀ N0 : ℕ, T ≤ N0 → ∀ N : ℕ, N0 ≤ N →
      ∀ (i : ℕ) (Δ : ℝ) (V : Fin i → ℝ), wuSourceBox k δ N i Δ V →
      ∀ s t : ℝ, 2 ≤ s → s ≤ t → 3 ≤ t → t ≤ 5 → ∀ r : ℕ,
      (reboxingAlpha ((N : ℝ) ^ (1 / 2 - δ) / (∏ j, V j)) Δ t r ≤
          ((N : ℝ) ^ (1 / 2 - δ) / (∏ j, V j)) ^ (1 / s) ∧
        ((N : ℝ) ^ (1 / 2 - δ) / (∏ j, V j)) ^ (1 / s) <
          reboxingAlpha ((N : ℝ) ^ (1 / 2 - δ) / (∏ j, V j)) Δ t (r + 1)) →
      0 ≤ omega2BoundaryAbsolute k N0 N δ Δ V s t r ∧
        omega2BoundaryAbsolute k N0 N δ Δ V s t r ≤
          ε * boxTheta N ((N : ℝ) ^ (1 / 2 - δ)) (convolutionWuWindows N Δ V) := by
  let α := δ ^ (k + 2)
  let K := 2 * ((k : ℝ) + 1)
  let B := 2 * K / α + 2
  have hα : 0 < α := pow_pos hδ _
  have hK : 0 < K := by dsimp [K]; positivity
  obtain ⟨T1, hT1⟩ := reboxing_short_prime_mass hα hK
  obtain ⟨T2, _, hT2⟩ := reboxing_parameter_mesh_eventually k hδ hδhi
  obtain ⟨T3, hT3⟩ := eventually_atTop.mp
    (wuEffectiveCoefficient_uniform_abs_le_eleven false (k + 1) (by omega)
      hδ (by linarith : δ < 1 / 2))
  have hlogt : Tendsto (fun N : ℕ => log (N : ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  obtain ⟨T4, hT4⟩ := eventually_atTop.mp
    (((tendsto_rpow_atTop hα).comp tendsto_natCast_atTop_atTop).eventually
      (eventually_ge_atTop (4 : ℝ)))
  obtain ⟨T5, hT5⟩ := eventually_atTop.mp
    (((tendsto_pow_atTop (by decide : 5 ≠ 0)).comp hlogt).eventually
      (eventually_ge_atTop (44 * B / ε)))
  refine ⟨max 4 (max T1 (max T2 (max T3 (max T4 T5)))), le_max_left _ _, ?_⟩
  intro N0 hN0 N hN i Δ V hb s t hs hst ht3 ht5 r hr
  have hN4 : 4 ≤ N := by omega
  have hN01 : T1 ≤ N0 := by omega
  have hN02 : T2 ≤ N0 := by omega
  have hN03 : T3 ≤ N0 := by omega
  have hN04 : T4 ≤ N0 := by omega
  have hN05 : T5 ≤ N0 := by omega
  have ht : t ≤ 10 := by linarith
  let Q := (N : ℝ) ^ (1 / 2 - δ)
  let W := convolutionWuWindows N Δ V
  let q := Q / (∏ j, V j)
  let Y := reboxingAlpha q Δ t r
  let Z := fun d : ℕ => (Q / d) ^ (1 / s)
  let g := fun d p : ℕ => wuEffectiveCoefficient false (k + 1) δ N0
    (omega2ParameterTransform t (log (Q / d) / log p - 1))
  have hNreal : (1 : ℝ) < N := by exact_mod_cast (show 1 < N by omega)
  have hL : 0 < log (N : ℝ) := log_pos hNreal
  have hNpos : (0 : ℝ) < N := by linarith
  have hQpos : 0 < Q := rpow_pos_of_pos hNpos _
  have hVpos : ∀ j, 0 < V j :=
    fun j => (rpow_pos_of_pos hNpos _).trans_le (hb.2.2.2.2.1 j)
  obtain ⟨hΔ, hq, hmesh⟩ := hT2 N (hN02.trans hN) i Δ V hb
  have hΔpos : 0 < Δ := by linarith
  have hqpos : 0 < q := by dsimp [q, Q]; linarith
  have hsupport := fun d hd => reboxing_support_level_bounds hQpos.le hΔpos hVpos
    (N := N) (d := d) hd
  have hheight := hT4 N (hN04.trans hN)
  have hend : ∀ d ∈ boxConvolutionSupport W, (N : ℝ) ^ α ≤ Y ∧ Y ≤ Z d ∧
      log (Z d / Y) ≤ K / log (N : ℝ) ^ (4 : ℕ) := by
    intro d hd
    exact reboxingR1_endpoint_bounds hN4 hδ hδhi hb hs hst ht hr hd
  have hYlo : q ^ (1 / t) ≤ Y := by
    simpa only [reboxingAlpha_zero] using
      (reboxingAlpha_strictMono (t := t) hqpos hΔ).monotone
        (show (0 : ℝ) ≤ r by positivity)
  have hprime : ∀ d ∈ boxConvolutionSupport W,
      (∑ p ∈ primeWindow N Y (Z d),
        |g d p / (((p : ℝ) - 2) * (1 - log (p : ℝ) / log (Q / d)))|) ≤
          44 * B / log (N : ℝ) ^ (5 : ℕ) := by
    intro d hd
    have hD : 1 < Q / d := hq.trans_le (hsupport d hd).1
    have hmass := hT1 N (hN01.trans hN) Y (Z d) (hend d hd).1
      (hend d hd).2.1 (hend d hd).2.2
    have hZupper : Z d ≤ (Q / d) ^ (1 / 2 : ℝ) :=
      rpow_le_rpow_of_exponent_le hD.le
        (one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 2) hs)
    calc
      _ ≤ 4 * 11 * ∑ p ∈ primeWindow N Y (Z d), (1 : ℝ) / p := by
        apply reboxing_prime_absolute_term_sum_le (g d) hD
          (hheight.trans (hend d hd).1) hZupper (by norm_num)
        intro p hp
        obtain ⟨_, _, hpY, hpZ⟩ := mem_primeWindow.mp hp
        have hu := reboxingLowerNormalization_parameter_mem hq hΔ hs hst ht
          (hsupport d hd).1 (hsupport d hd).2 hmesh (hYlo.trans hpY) hpZ
        exact hT3 N0 hN03 _ (omega2ParameterTransform_domain ht3 ht5 hu.1)
      _ ≤ 4 * 11 * (B / log (N : ℝ) ^ (5 : ℕ)) :=
        mul_le_mul_of_nonneg_left hmass (by norm_num)
      _ = _ := by ring
  have hli0 : 0 ≤ logarithmicIntegral N :=
    (by positivity : (0 : ℝ) ≤ N / (2 * log N)).trans (box_trueLi_lower hN4)
  have hw : ∀ d ∈ boxConvolutionSupport W,
      0 ≤ (convolutionCoeff W d : ℝ) * wuSingularSeries (d * N) /
        ((Nat.totient d : ℝ) * log (Q / d)) := by
    intro d hd
    have hd0 := (reboxing_support_product_bounds hΔpos (fun j => (hVpos j).le) hd).1
    have hD : 1 < Q / d := hq.trans_le (hsupport d hd).1
    exact div_nonneg (mul_nonneg (Nat.cast_nonneg _)
      (wuSingularSeries_pos _ (Nat.mul_pos hd0 (by omega))).le)
      (mul_nonneg (Nat.cast_nonneg _) (log_pos hD).le)
  have hθ : 0 ≤ boxTheta N Q W := by
    unfold boxTheta
    exact mul_nonneg (mul_nonneg (by norm_num) hli0) (sum_nonneg hw)
  have hfinite : omega2BoundaryAbsolute k N0 N δ Δ V s t r ≤
      (44 * B / log (N : ℝ) ^ (5 : ℕ)) * boxTheta N Q W := by
    unfold omega2BoundaryAbsolute boxTheta
    rw [mul_left_comm (44 * B / log (N : ℝ) ^ (5 : ℕ))]
    apply mul_le_mul_of_nonneg_left _ (mul_nonneg (by norm_num) hli0)
    calc
      _ ≤ ∑ d ∈ boxConvolutionSupport W,
          ((convolutionCoeff W d : ℝ) * wuSingularSeries (d * N) /
            ((Nat.totient d : ℝ) * log (Q / d))) * (44 * B / log (N : ℝ) ^ (5 : ℕ)) := by
        apply sum_le_sum
        intro d hd
        exact mul_le_mul_of_nonneg_left (hprime d hd) (hw d hd)
      _ = _ := by rw [← sum_mul, mul_comm]
  have hpay : 44 * B / log (N : ℝ) ^ (5 : ℕ) ≤ ε := by
    apply (div_le_iff₀ (by positivity)).2
    have hh := (div_le_iff₀ hε).1 (hT5 N (hN05.trans hN))
    dsimp only [Function.comp_apply] at hh
    nlinarith
  refine ⟨?_, hfinite.trans (mul_le_mul_of_nonneg_right hpay hθ)⟩
  unfold omega2BoundaryAbsolute
  apply mul_nonneg (mul_nonneg (by norm_num) hli0)
  exact sum_nonneg fun d hd => mul_nonneg (hw d hd) (sum_nonneg fun _ _ => abs_nonneg _)

end Wu2008DoubleSieve

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.Omega2RawNormalized

namespace Wu2008DoubleSieve

open Finset Real Filter

open scoped Classical Topology

open AnalyticNumberTheory.LargeSieve.Bombieri1965Richert418

private theorem wu703_omega2_prime_window_split (N : ℕ) {a b c : ℝ}
    (hab : a ≤ b) (hbc : b ≤ c) (f : ℕ → ℝ) :
    (∑ p ∈ primeWindow N a c, f p) =
      (∑ p ∈ primeWindow N a b, f p) + ∑ p ∈ primeWindow N b c, f p := by
  have he : primeWindow N a c = primeWindow N a b ∪ primeWindow N b c := by
    ext p
    simp only [mem_union, mem_primeWindow]
    constructor
    · rintro ⟨hp, hcop, hlo, hhi⟩
      by_cases h : (p : ℝ) < b
      · exact Or.inl ⟨hp, hcop, hlo, h⟩
      · exact Or.inr ⟨hp, hcop, le_of_not_gt h, hhi⟩
    · rintro (⟨hp, hcop, hlo, hhi⟩ | ⟨hp, hcop, hlo, hhi⟩)
      · exact ⟨hp, hcop, hlo, hhi.trans_le hbc⟩
      · exact ⟨hp, hcop, hab.trans hlo, hhi⟩
  rw [he, sum_union]
  exact disjoint_left.mpr (fun p hp hq =>
    (not_lt_of_ge (mem_primeWindow.mp hq).2.2.1) (mem_primeWindow.mp hp).2.2.2)

theorem omega2Prime_le_geometric_add_boundaries {i k N0 N r : ℕ}
    {δ Δ s t : ℝ} {V : Fin i → ℝ}
    (hN : 4 ≤ N) (hδ : 0 < δ) (hδhi : δ ≤ 1 / 10)
    (hb : wuSourceBox k δ N i Δ V) (hs : 2 ≤ s) (hst : s ≤ t) (ht : t ≤ 10)
    (hr : reboxingAlpha ((N : ℝ) ^ (1 / 2 - δ) / (∏ l, V l)) Δ t r ≤
      ((N : ℝ) ^ (1 / 2 - δ) / (∏ l, V l)) ^ (1 / s)) :
    reboxingPrimeSum false N δ s t (convolutionWuWindows N Δ V)
        (fun d p => wuEffectiveCoefficient false (k + 1) δ N0
          (t * (1 - log p / log ((N : ℝ) ^ (1 / 2 - δ) / d)))) ≤
      omega2GeometricPrime k N0 N δ Δ V t r +
        omega2BoundaryAbsolute k N0 N δ Δ V t t 0 +
        omega2BoundaryAbsolute k N0 N δ Δ V s t r := by
  let Q := (N : ℝ) ^ (1 / 2 - δ)
  let q := Q / (∏ l, V l)
  let W := convolutionWuWindows N Δ V
  let f := fun x => wuEffectiveCoefficient false (k + 1) δ N0 (omega2ParameterTransform t x)
  let F := fun d p : ℕ => f (log (Q / d) / log p - 1) /
    (((p : ℝ) - 2) * (1 - log (p : ℝ) / log (Q / d)))
  let w := fun d : ℕ => (convolutionCoeff W d : ℝ) * wuSingularSeries (d * N) /
    ((Nat.totient d : ℝ) * log (Q / d))
  have hNreal : (1 : ℝ) < N := by exact_mod_cast (show 1 < N by omega)
  have hQpos : 0 < Q := rpow_pos_of_pos (by linarith) _
  have hV : ∀ l, 0 < V l := fun l =>
    (rpow_pos_of_pos (by linarith : (0 : ℝ) < N) _).trans_le (hb.2.2.2.2.1 l)
  have hΔ : 1 < Δ := by
    have hh := rpow_pos_of_pos (log_pos hNreal) (-4 : ℝ)
    linarith [hb.2.1]
  have hΔ0 : 0 < Δ := by linarith
  have hq0 : 0 < q := div_pos hQpos (prod_pos (fun l _ => hV l))
  have hsupport := fun d hd => wu_buchstab_prime_window_bounds (show 2 ≤ N by omega)
    hδ (by linarith : δ < 1 / 2) hb hs hst ht (d := d) hd
  have hw (d : ℕ) (hd : d ∈ boxConvolutionSupport W) : 0 ≤ w d :=
    div_nonneg (mul_nonneg (Nat.cast_nonneg _)
      (wuSingularSeries_pos _ (Nat.mul_pos (hsupport d hd).1 (by omega))).le)
      (mul_nonneg (Nat.cast_nonneg _) (log_pos (hsupport d hd).2.2.1).le)
  have hli : 0 ≤ 4 * logarithmicIntegral N :=
    mul_nonneg (by norm_num) ((by positivity : (0 : ℝ) ≤ N / (2 * log N)).trans
      (box_trueLi_lower hN))
  have hfibre (d : ℕ) (hd : d ∈ boxConvolutionSupport W) :
      (∑ p ∈ primeWindow N (wuLocalCutoff N δ d t) (wuLocalCutoff N δ d s), F d p) ≤
        (∑ p ∈ primeWindow N (reboxingAlpha q Δ t 0) (reboxingAlpha q Δ t r), F d p) +
        (∑ p ∈ primeWindow N (q ^ (1 / t)) (wuLocalCutoff N δ d t), |F d p|) +
        (∑ p ∈ primeWindow N (reboxingAlpha q Δ t r) (wuLocalCutoff N δ d s), |F d p|) := by
    have hA : reboxingAlpha q Δ t 0 ≤ reboxingAlpha q Δ t r :=
      (reboxingAlpha_strictMono (t := t) hq0 hΔ).monotone (by positivity)
    have hBD : reboxingAlpha q Δ t r ≤ wuLocalCutoff N δ d s :=
      hr.trans ((reboxing_support_cutoff_bounds hQpos.le hΔ0 hV
        (show 0 < s by linarith) hd).1)
    have hAC : reboxingAlpha q Δ t 0 ≤ wuLocalCutoff N δ d t := by
      rw [reboxingAlpha_zero]
      exact (reboxing_support_cutoff_bounds hQpos.le hΔ0 hV
        (show 0 < t by linarith) hd).1
    have hCD : wuLocalCutoff N δ d t ≤ wuLocalCutoff N δ d s :=
      rpow_le_rpow_of_exponent_le (hsupport d hd).2.2.1.le
        (one_div_le_one_div_of_le (by linarith : 0 < s) hst)
    have hsplit1 := wu703_omega2_prime_window_split N hA hBD (F d)
    have hsplit2 := wu703_omega2_prime_window_split N hAC hCD (F d)
    have hleft := (neg_le_abs
      (∑ p ∈ primeWindow N (reboxingAlpha q Δ t 0) (wuLocalCutoff N δ d t), F d p)).trans
      (abs_sum_le_sum_abs _ _)
    have hright : (∑ p ∈ primeWindow N (reboxingAlpha q Δ t r) (wuLocalCutoff N δ d s),
        F d p) ≤ ∑ p ∈ primeWindow N (reboxingAlpha q Δ t r) (wuLocalCutoff N δ d s),
        |F d p| := sum_le_sum (fun p _ => le_abs_self _)
    simp only [reboxingAlpha_zero] at hsplit1 hsplit2 hleft ⊢
    linarith
  unfold reboxingPrimeSum omega2GeometricPrime omega2BoundaryAbsolute
  simp only [Bool.false_eq_true, ite_false, Nat.cast_zero, reboxingAlpha_zero]
  rw [← mul_add, ← mul_add]
  apply mul_le_mul_of_nonneg_left _ hli
  simp only [← sum_add_distrib]
  apply sum_le_sum
  intro d hd
  simpa only [w, F, f, W, q, Q, mul_add, wuLocalCutoff,
    omega2ParameterTransform, sub_add_cancel, one_div_div, reboxingAlpha_zero] using
    mul_le_mul_of_nonneg_left (hfibre d hd) (hw d hd)

theorem omega2Raw_lower_prime_all (k : ℕ) {δ ε : ℝ}
    (hδ : 0 < δ) (hδhi : δ ≤ 1 / 10) (hε : 0 < ε) :
    ∃ T : ℕ, 4 ≤ T ∧ ∀ N0 : ℕ, T ≤ N0 → ∀ N : ℕ, N0 ≤ N → Even N →
      ∀ (i : ℕ) (Δ : ℝ) (V : Fin i → ℝ), wuSourceBox k δ N i Δ V →
      ∀ s t : ℝ, 2 ≤ s → s ≤ t → 3 ≤ t → t ≤ 5 →
      reboxingPrimeSum false N δ s t (convolutionWuWindows N Δ V)
          (fun d p => wuEffectiveCoefficient false (k + 1) δ N0
            (t * (1 - log p / log ((N : ℝ) ^ (1 / 2 - δ) / d)))) -
        ε * boxTheta N ((N : ℝ) ^ (1 / 2 - δ)) (convolutionWuWindows N Δ V) ≤
      wuOmega2Sum N δ s t (convolutionWuWindows N Δ V) := by
  have hε4 : 0 < ε / 4 := by positivity
  obtain ⟨T1, hT14, hraw⟩ := omega2Raw_lower_geometric k hδ hδhi hε4
  obtain ⟨T2, _, hnorm⟩ := omega2GeometricPrime_le_main_add_repeated k hδ hδhi
  obtain ⟨T3, hrepeat⟩ := wu_reboxing_repeated_theta_relative k hδ
    (by linarith : δ < 1 / 2) (pow_pos hδ (k + 2))
    (show 0 < ε / 44 by positivity)
  obtain ⟨T4, _, hboundary⟩ := omega2BoundaryAbsolute_relative k hδ hδhi hε4
  refine ⟨max T1 (max T2 (max T3 T4)), hT14.trans (le_max_left _ _), ?_⟩
  intro N0 hN0 N hN he i Δ V hb s t hs hst ht3 ht5
  have h1 : T1 ≤ N0 := by omega
  have h2 : T2 ≤ N0 := by omega
  have h3 : T3 ≤ N := by omega
  have h4 : T4 ≤ N0 := by omega
  have hN4 : 4 ≤ N := hT14.trans (h1.trans hN)
  obtain ⟨r, hrlo, hrhi, hrawmain⟩ := hraw N0 h1 N hN he i Δ V hb s t hs hst ht3 ht5
  have hnormal := hnorm N0 h2 N hN i Δ V hb s t hs hst ht3 ht5 r ⟨hrlo, hrhi⟩
  have hrep := hrepeat N h3 i Δ V hb
  have hr := (hboundary N0 h4 N hN i Δ V hb s t hs hst ht3 ht5 r ⟨hrlo, hrhi⟩).2
  have hwindow := omega2Prime_le_geometric_add_boundaries (N0 := N0)
    hN4 hδ hδhi hb hs hst (by linarith : t ≤ 10) hrlo
  have hNreal : (1 : ℝ) < N := by exact_mod_cast (show 1 < N by omega)
  have hΔ : 1 < Δ := by
    have hh := rpow_pos_of_pos (log_pos hNreal) (-4 : ℝ)
    linarith [hb.2.1]
  have hV : ∀ j, 0 < V j := fun j =>
    (rpow_pos_of_pos (by linarith : (0 : ℝ) < N) _).trans_le (hb.2.2.2.2.1 j)
  let q := (N : ℝ) ^ (1 / 2 - δ) / (∏ j, V j)
  have hq : 0 < q := div_pos (rpow_pos_of_pos (by linarith : (0 : ℝ) < N) _)
    (prod_pos (fun j _ => hV j))
  have hzero : reboxingAlpha q Δ t (0 : ℕ) ≤ q ^ (1 / t) ∧
      q ^ (1 / t) < reboxingAlpha q Δ t ((0 : ℕ) + 1) := by
    constructor
    · simp [reboxingAlpha]
    · simpa [reboxingAlpha] using mul_lt_mul_of_pos_left hΔ (rpow_pos_of_pos hq (1 / t))
  have hl := (hboundary N0 h4 N hN i Δ V hb t t (by linarith) le_rfl ht3 ht5 0 hzero).2
  linarith

theorem omega2_prime_transport_relative (k : ℕ) {δ ε : ℝ}
    (hδ : 0 < δ) (hδhi : δ < 1 / 2) (hε : 0 < ε) :
    ∃ T : ℕ, 4 ≤ T ∧ ∀ N0 : ℕ, T ≤ N0 → ∀ N : ℕ, N0 ≤ N →
      ∀ (i : ℕ) (Δ : ℝ) (V : Fin i → ℝ), wuSourceBox k δ N i Δ V →
      ∀ s t : ℝ, 2 ≤ s → s ≤ t → 3 ≤ t → t ≤ 5 →
        let W := convolutionWuWindows N Δ V
        let g := fun d p : ℕ => wuEffectiveCoefficient false (k + 1) δ N0
          (t * (1 - log p / log ((N : ℝ) ^ (1 / 2 - δ) / d)))
        |reboxingPrimeSum false N δ s t W g - reboxingPrimeSum true N δ s t W g| ≤
          ε * boxTheta N ((N : ℝ) ^ (1 / 2 - δ)) W := by
  exact omega2_effective_prime_transport_relative false k hδ hδhi hε

theorem wuOmega2Sum_lower_normalized_prime (k : ℕ) {δ ε : ℝ}
    (hδ : 0 < δ) (hδhi : δ ≤ 1 / 10) (hε : 0 < ε) :
    ∃ T : ℕ, 4 ≤ T ∧ ∀ N0 : ℕ, T ≤ N0 → ∀ N : ℕ, N0 ≤ N → Even N →
      ∀ (i : ℕ) (Δ : ℝ) (V : Fin i → ℝ), wuSourceBox k δ N i Δ V →
      ∀ s t : ℝ, 2 ≤ s → s ≤ t → 3 ≤ t → t ≤ 5 →
      reboxingPrimeSum true N δ s t (convolutionWuWindows N Δ V)
          (fun d p => wuEffectiveCoefficient false (k + 1) δ N0
            (t * (1 - log p / log ((N : ℝ) ^ (1 / 2 - δ) / d)))) -
        ε * boxTheta N ((N : ℝ) ^ (1 / 2 - δ)) (convolutionWuWindows N Δ V) ≤
      wuOmega2Sum N δ s t (convolutionWuWindows N Δ V) := by
  obtain ⟨T1, hT14, hraw⟩ := omega2Raw_lower_prime_all k hδ hδhi (half_pos hε)
  obtain ⟨T2, _, htransport⟩ := omega2_prime_transport_relative k hδ
    (by linarith : δ < 1 / 2) (half_pos hε)
  refine ⟨max T1 T2, hT14.trans (le_max_left _ _), ?_⟩
  intro N0 hN0 N hN he i Δ V hb s t hs hst ht3 ht5
  have h1 : T1 ≤ N0 := by omega
  have h2 : T2 ≤ N0 := by omega
  have hr := hraw N0 h1 N hN he i Δ V hb s t hs hst ht3 ht5
  have hp := htransport N0 h2 N hN i Δ V hb s t hs hst ht3 ht5
  have hh := (abs_le.mp hp).1
  linarith

end Wu2008DoubleSieve

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.Omega2Lower

namespace Wu2008DoubleSieve

open Real

open scoped Interval

theorem wu04_52 (k : ℕ) {δ ε : ℝ}
    (hδ : 0 < δ) (hδhi : δ ≤ 1 / 10) (hε : 0 < ε) :
    ∃ T : ℕ, 4 ≤ T ∧ ∀ N0 : ℕ, T ≤ N0 → ∀ N : ℕ, N0 ≤ N → Even N →
      ∀ (i : ℕ) (Δ : ℝ) (V : Fin i → ℝ), wuSourceBox k δ N i Δ V →
      ∀ s t : ℝ, 2 ≤ s → s ≤ t → 3 ≤ t → t ≤ 5 →
      ((∫ u in (1 - 1 / s)..(1 - 1 / t),
        (wuLowerCoefficient (t * u) + wuImprovementAt false (k + 1) δ (t * u) N0) /
          (u * (1 - u))) - ε) *
        boxTheta N ((N : ℝ) ^ (1 / 2 - δ)) (convolutionWuWindows N Δ V) ≤
      wuOmega2Sum N δ s t (convolutionWuWindows N Δ V) := by
  obtain ⟨T1, hT14, hT1⟩ := wuOmega2Sum_lower_normalized_prime k hδ hδhi (half_pos hε)
  obtain ⟨T2, _, hT2⟩ := omega2_effective_prime_integral_relative false k hδ
    (show δ < 1 / 2 by linarith) (half_pos hε)
  refine ⟨max T1 T2, hT14.trans (le_max_left _ _), ?_⟩
  intro N0 hN0 N hN he i Δ V hb s t hs hst ht ht5
  have hr := hT1 N0 ((le_max_left _ _).trans hN0) N hN he i Δ V hb s t hs hst ht ht5
  have hi := (abs_le.mp (hT2 N0 ((le_max_right _ _).trans hN0) N hN i Δ V hb
    s t hs hst ht ht5)).1
  simp only [wuEffectiveCoefficient, Bool.false_eq_true, ite_false] at hr hi
  nlinarith

end Wu2008DoubleSieve

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.FourthRowPhiOmega2

namespace Wu2008DoubleSieve

namespace FourthRowPhiOmega2

open Set Real MeasureTheory Filter

open scoped Interval Topology

noncomputable def J (δ s t : ℝ) : ℝ :=
  ∫ u in (1 - 1 / s)..(1 - 1 / t),
    (wuLowerCoefficient (t * u) + wuImprovementLimit false δ (t * u)) /
      (u * (1 - u))

theorem weight_pos {s t u : ℝ}
    (hs : 2 ≤ s) (hst : s ≤ t) (ht : 3 ≤ t) (ht5 : t ≤ 5)
    (hu : u ∈ uIcc (1 - 1 / s) (1 - 1 / t)) : 0 < u * (1 - u) := by
  have h := omega2_integral_domain hs hst ht ht5 hu
  exact mul_pos (by linarith [h.1]) (by linarith [h.2.1])

theorem limit_integral_le_fixedDepth (k : ℕ) {δ s t : ℝ}
    (hδ : 0 < δ) (hδhi : δ < 1 / 2)
    (hs : 2 ≤ s) (hst : s ≤ t) (ht : 3 ≤ t) (ht5 : t ≤ 5) :
    (∫ u in (1 - 1 / s)..(1 - 1 / t),
      wuImprovementLimit false δ (t * u) / (u * (1 - u))) ≤
    ∫ u in (1 - 1 / s)..(1 - 1 / t),
      wuImprovementAtInfinity false (k + 1) δ (t * u) / (u * (1 - u)) := by
  have hab : 1 - 1 / s ≤ 1 - 1 / t :=
    sub_le_sub_left (one_div_le_one_div_of_le (by linarith) hst) 1
  apply intervalIntegral.integral_mono_on hab
    (firstFunctionalGain_limit_intervalIntegrable hδ hδhi hs hst ht ht5)
    (firstFunctionalGain_fixedDepth_intervalIntegrable (k + 1) (by omega)
      hδ hδhi hs hst ht ht5)
  intro u hu
  have hu' : u ∈ uIcc (1 - 1 / s) (1 - 1 / t) := by
    rwa [uIcc_of_le hab]
  have hd := (omega2_integral_domain hs hst ht ht5 hu').2.2
  exact div_le_div_of_nonneg_right
    (wuImprovementLimit_le_fixed_depth false k hδ hδhi hd.1 hd.2)
    (weight_pos hs hst ht ht5 hu').le

theorem finite_integral_eventually_ge (k : ℕ) {δ s t ε : ℝ}
    (hδ : 0 < δ) (hδhi : δ < 1 / 2)
    (hs : 2 ≤ s) (hst : s ≤ t) (ht : 3 ≤ t) (ht5 : t ≤ 5) (hε : 0 < ε) :
    ∀ᶠ N0 : ℕ in atTop,
      J δ s t - ε ≤ ∫ u in (1 - 1 / s)..(1 - 1 / t),
        (wuLowerCoefficient (t * u) + wuImprovementAt false (k + 1) δ (t * u) N0) /
          (u * (1 - u)) := by
  have hconv := firstFunctionalGain_integral_threshold_limit (k + 1) (by omega)
    hδ hδhi hs hst ht ht5
  have hnear := hconv.eventually (lt_mem_nhds (sub_lt_self _ hε))
  filter_upwards [hnear, firstFunctionalGain_eventually_intervalIntegrable
    (k + 1) (by omega) hδ hδhi hs hst ht ht5] with N0 hN0 hi
  have hc := firstFunctionalGain_coefficient_intervalIntegrable hs hst ht ht5
  have hf := firstFunctionalGain_limit_intervalIntegrable hδ hδhi hs hst ht ht5
  have hle := limit_integral_le_fixedDepth k hδ hδhi hs hst ht ht5
  simp only [J, add_div, intervalIntegral.integral_add hc hi,
    intervalIntegral.integral_add hc hf]
  linarith

theorem omega2_actual_limit_lower (k : ℕ) (hk : 1 ≤ k) {δ s t ε : ℝ}
    (hδ : 0 < δ) (hδhi : δ ≤ 1 / 10)
    (hs : 2 ≤ s) (hst : s ≤ t) (ht : 3 ≤ t) (ht5 : t ≤ 5) (hε : 0 < ε) :
    ∃ T : ℕ, 4 ≤ T ∧ ∀ N : ℕ, T ≤ N → Even N →
      ∀ (i : ℕ) (Δ : ℝ) (V : Fin i → ℝ), wuSourceBox k δ N i Δ V →
        (J δ s t - ε) * boxTheta N ((N : ℝ) ^ (1 / 2 - δ))
          (convolutionWuWindows N Δ V) ≤
        wuOmega2Sum N δ s t (convolutionWuWindows N Δ V) := by
  have hδhalf : δ < 1 / 2 := by linarith
  obtain ⟨D, hD4, hD⟩ := wu04_52 k hδ hδhi (show 0 < ε / 2 by positivity)
  obtain ⟨M, hM⟩ := eventually_atTop.mp (finite_integral_eventually_ge k hδ hδhalf
    hs hst ht ht5 (show 0 < ε / 2 by positivity))
  obtain ⟨P, _, _, hP⟩ := wuImprovement_base_exists false k hk hδ hδhalf
    (show (1 : ℝ) ≤ 2 by norm_num) (show (2 : ℝ) ≤ 10 by norm_num)
  let T := max (max D M) P
  have hDT : D ≤ T := (le_max_left D M).trans (le_max_left _ _)
  have hMT : M ≤ T := (le_max_right D M).trans (le_max_left _ _)
  refine ⟨T, hD4.trans hDT, ?_⟩
  intro N hN he i Δ V hb
  have hmass := (hP N ((le_max_right _ _).trans hN) i Δ V hb).le
  have hc := hM T hMT
  have hcount := hD T hDT N hN he i Δ V hb s t hs hst ht ht5
  exact (mul_le_mul_of_nonneg_right (by linarith : J δ s t - ε ≤
    (∫ u in (1 - 1 / s)..(1 - 1 / t),
      (wuLowerCoefficient (t * u) + wuImprovementAt false (k + 1) δ (t * u) T) /
        (u * (1 - u))) - ε / 2) hmass).trans hcount

theorem phi_actual_limit_upper (k : ℕ) (hk : 1 ≤ k) {δ s ε : ℝ}
    (hδ : 0 < δ) (hδhi : δ < 1 / 2) (hs : 1 ≤ s) (hs10 : s ≤ 10) (hε : 0 < ε) :
    ∃ T : ℕ, 4 ≤ T ∧ ∀ N : ℕ, T ≤ N → Even N →
      ∀ (i : ℕ) (Δ : ℝ) (V : Fin i → ℝ), wuSourceBox k δ N i Δ V →
        wuBoxPhi N δ (convolutionWuWindows N Δ V) s ≤
          (wuUpperCoefficient s - wuImprovementLimit true δ s + ε) *
            boxTheta N ((N : ℝ) ^ (1 / 2 - δ)) (convolutionWuWindows N Δ V) := by
  have hm := wuImprovementLimit_sub_mem true (k - 1) hδ hδhi hs hs10 hε
  have hdepth : k - 1 + 1 = k := by omega
  rw [hdepth] at hm
  obtain ⟨M, hM⟩ := hm
  refine ⟨max 4 M, le_max_left _ _, ?_⟩
  intro N hN he i Δ V hb
  have hc := hM N ((le_max_right _ _).trans hN)
    ((le_max_left _ _).trans hN) he i Δ V hb
  simpa only [wuImprovementComparison, ite_true, sub_sub_eq_add_sub,
    sub_add_eq_add_sub] using hc

theorem J_eq_log {δ s t : ℝ}
    (hs : 2 ≤ s) (hst : s ≤ t) (ht5 : t ≤ 5) (hratio : 2 ≤ t - t / s) :
    J δ s t = ∫ u in (1 - 1 / s)..(1 - 1 / t),
      (log (t * u - 1) + wuImprovementLimit false δ (t * u)) / (u * (1 - u)) := by
  apply intervalIntegral.integral_congr
  intro u hu
  have h := omega2_canonical_parameter_mem hs hst ht5 hratio hu
  have ha : wuLowerCoefficient (t * u) = log (t * u - 1) :=
    jr1965f_normalized_firstInterval h.1 h.2
  simp only [ha]

end FourthRowPhiOmega2

end Wu2008DoubleSieve

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.OmegaRepeated

namespace Wu2008DoubleSieve

open Finset Real Filter

open scoped Classical Topology

open AnalyticNumberTheory.LargeSieve.Bombieri1965Richert418

open MathlibNt.SieveTheory.SingularSeries

theorem omega_repeated_fibre_le {N d M : ℕ} {η z w v : ℝ}
    (hN : 4 ≤ N) (he : Even N) (hd : 0 < d) (hdN : d ≤ N)
    (hη : 0 < η) (hz : (N : ℝ) ^ η ≤ z) :
    (∑ p ∈ (primeWindow N z w).filter (fun p => p ∣ d),
      (sourceSieveCount N (d * p) M v : ℝ)) ≤
        (N : ℝ) / ((d : ℝ) * (N : ℝ) ^ η) * (1 / η) := by
  let P := (primeWindow N z w).filter (fun p => p ∣ d)
  have hY : 0 < (N : ℝ) ^ η :=
    rpow_pos_of_pos (by exact_mod_cast (show 0 < N by omega)) _
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hsub : P ⊆ largePrimeDivisors d ((N : ℝ) ^ η) := by
    intro p hp
    obtain ⟨hp, hpd⟩ := mem_filter.mp hp
    have hwin := mem_primeWindow.mp hp
    exact mem_largePrimeDivisors.mpr
      ⟨hwin.1, hpd, hd.ne', hz.trans hwin.2.2.1⟩
  have hcard : (P.card : ℝ) ≤ 1 / η := by
    have hc : (P.card : ℝ) ≤ (largePrimeDivisors d ((N : ℝ) ^ η)).card := by
      exact_mod_cast card_le_card hsub
    exact hc.trans
      (largePrimeDivisors_card_le_inv (show 1 < N by omega) hd hdN hη)
  calc
    _ ≤ ∑ _p ∈ P, (N : ℝ) / ((d : ℝ) * (N : ℝ) ^ η) := by
      apply sum_le_sum
      intro p hp
      have hwin := mem_primeWindow.mp (mem_filter.mp hp).1
      have hc : (sourceSieveCount N (d * p) M v : ℝ) ≤ (N / (d * p) : ℕ) := by
        have hi := s3_source_count_le_positive_multiples hN he (d * p) M v
        unfold sourceSieveCount at hi ⊢
        push_cast
        exact_mod_cast hi
      refine hc.trans (Nat.cast_div_le.trans ?_)
      rw [Nat.cast_mul]
      exact div_le_div_of_nonneg_left (Nat.cast_nonneg N) (mul_pos hd0 hY)
        (mul_le_mul_of_nonneg_left (hz.trans hwin.2.2.1) hd0.le)
    _ = (P.card : ℝ) * ((N : ℝ) / ((d : ℝ) * (N : ℝ) ^ η)) := by simp
    _ ≤ _ := by
      simpa only [mul_comm] using mul_le_mul_of_nonneg_right hcard
        (by positivity : 0 ≤ (N : ℝ) / ((d : ℝ) * (N : ℝ) ^ η))

theorem wuOmegaRepeatedSum_le_mass {i k N : ℕ} {δ Δ s t : ℝ}
    {V : Fin i → ℝ} (hN : 4 ≤ N) (he : Even N)
    (hδ : 0 < δ) (hδhi : δ < 1 / 2) (hb : wuSourceBox k δ N i Δ V)
    (hs : 2 ≤ s) (hst : s ≤ t) (ht : t ≤ 10) :
    let W := convolutionWuWindows N Δ V
    let η := wuLocalExponent k δ / 10
    0 ≤ wuOmegaRepeatedSum N δ s t W ∧
      wuOmegaRepeatedSum N δ s t W ≤
        ((N : ℝ) / (η * (N : ℝ) ^ η)) * boxConvolutionReciprocalMass W := by
  dsimp only
  constructor
  · unfold wuOmegaRepeatedSum wuOmegaRepeated
    exact sum_nonneg (fun d _ => mul_nonneg (Nat.cast_nonneg _)
      (sum_nonneg (fun p _ => by unfold sourceSieveCount; positivity)))
  · unfold wuOmegaRepeatedSum boxConvolutionReciprocalMass
    rw [mul_sum]
    apply sum_le_sum
    intro d hd
    have hd' := wu_buchstab_prime_window_bounds (show 2 ≤ N by omega)
      hδ hδhi hb hs hst ht hd
    have hη : 0 < wuLocalExponent k δ / 10 :=
      div_pos (wuLocalExponent_pos k hδ hδhi) (by norm_num)
    have hf := omega_repeated_fibre_le (M := d * N)
      (v := wuLocalCutoff N δ d t) (w := wuLocalCutoff N δ d s)
      hN he hd'.1 hd'.2.1 hη hd'.2.2.2.1
    have hm := mul_le_mul_of_nonneg_left hf
      (Nat.cast_nonneg (convolutionCoeff (convolutionWuWindows N Δ V) d) : (0 : ℝ) ≤ _)
    unfold wuOmegaRepeated
    convert hm using 1
    ring

theorem wu_omega_repeated_relative (k : ℕ) {δ ε : ℝ}
    (hδ : 0 < δ) (hδhi : δ ≤ 1 / 10) (hε : 0 < ε) :
    ∃ T : ℕ, ∀ N : ℕ, T ≤ N → Even N →
      ∀ (i : ℕ) (Δ : ℝ) (V : Fin i → ℝ), wuSourceBox k δ N i Δ V →
      ∀ s t : ℝ, 2 ≤ s → s ≤ t → t ≤ 10 →
        let W := convolutionWuWindows N Δ V
        0 ≤ wuOmegaRepeatedSum N δ s t W ∧
          wuOmegaRepeatedSum N δ s t W ≤
            ε * boxTheta N ((N : ℝ) ^ (1 / 2 - δ)) W := by
  have hδhalf : δ < 1 / 2 := by linarith
  let η := wuLocalExponent k δ / 10
  have hη : 0 < η := div_pos (wuLocalExponent_pos k hδ hδhalf) (by norm_num)
  have hU := liuUniversalProduct_pos
  have hbudget := box_eventually_log_power_budget 2
    (show 0 < 1 / (2 * ε * liuUniversalProduct * η) by positivity) hη
  apply eventually_atTop.mp
  filter_upwards [eventually_ge_atTop (4 : ℕ), hbudget] with N hN hpay
  intro he i Δ V hb s t hs hst ht
  dsimp only
  let W := convolutionWuWindows N Δ V
  let Q := (N : ℝ) ^ (1 / 2 - δ)
  have hNr : (1 : ℝ) < N := by exact_mod_cast (show 1 < N by omega)
  have hlog : 0 < log (N : ℝ) := log_pos hNr
  have hQN : Q ≤ N := by
    simpa only [rpow_one] using rpow_le_rpow_of_exponent_le hNr.le
      (show 1 / 2 - δ ≤ 1 by linarith)
  have hsupport : ∀ d ∈ boxConvolutionSupport W, 0 < d ∧ 1 < Q / d ∧ Q / d ≤ N := by
    intro d hd
    have hd' := wu_buchstab_prime_window_bounds (show 2 ≤ N by omega)
      hδ hδhalf hb hs hst ht hd
    refine ⟨hd'.1, hd'.2.2.1, ?_⟩
    have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd'.1
    exact (div_le_self (rpow_nonneg (Nat.cast_nonneg N) _) hd1).trans hQN
  have hθ := boxTheta_lower_of_support W hN
    (fun d hd => (hsupport d hd).1) (fun d hd => (hsupport d hd).2)
  have hf := wuOmegaRepeatedSum_le_mass hN he hδ hδhalf hb hs hst ht
  refine ⟨hf.1, hf.2.trans ?_⟩
  have hmass : 0 ≤ boxConvolutionReciprocalMass W :=
    sum_nonneg (fun d _ => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg d))
  have hcoef : (N : ℝ) / (η * (N : ℝ) ^ η) ≤
      ε * (2 * liuUniversalProduct * (N : ℝ) / log N ^ 2) := by
    calc
      _ ≤ (N : ℝ) /
          (η * ((1 / (2 * ε * liuUniversalProduct * η)) * log (N : ℝ) ^ 2)) :=
        div_le_div_of_nonneg_left (Nat.cast_nonneg N) (by positivity)
          (mul_le_mul_of_nonneg_left hpay hη.le)
      _ = _ := by field_simp
  calc
    _ ≤ (ε * (2 * liuUniversalProduct * (N : ℝ) / log N ^ 2)) *
        boxConvolutionReciprocalMass W := mul_le_mul_of_nonneg_right hcoef hmass
    _ = ε * ((2 * liuUniversalProduct * (N : ℝ) / log N ^ 2) *
        boxConvolutionReciprocalMass W) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hθ hε.le

theorem wu_omega_weighted_source (k : ℕ) {δ ε : ℝ}
    (hδ : 0 < δ) (hδhi : δ ≤ 1 / 10) (hε : 0 < ε) :
    ∃ T : ℕ, ∀ N0 : ℕ, T ≤ N0 → ∀ N : ℕ, N0 ≤ N → Even N →
      ∀ (i : ℕ) (Δ : ℝ) (V : Fin i → ℝ), wuSourceBox k δ N i Δ V →
      ∀ s t : ℝ, 2 ≤ s → s ≤ t → t ≤ 10 →
        let W := convolutionWuWindows N Δ V
        2 * wuBoxPhi N δ W s ≤
          wuOmega1Sum N δ t W - wuOmega2Sum N δ s t W +
            wuOmega3Sum N δ s t W +
              ε * boxTheta N ((N : ℝ) ^ (1 / 2 - δ)) W := by
  obtain ⟨T, hT⟩ := wu_omega_repeated_relative k hδ hδhi hε
  refine ⟨max 4 T, ?_⟩
  intro N0 hN0 N hN he i Δ V hb s t hs hst ht
  dsimp only
  have hN4 : 4 ≤ N := (le_max_left _ _).trans (hN0.trans hN)
  have herr := (hT N ((le_max_right _ _).trans (hN0.trans hN)) he i Δ V hb s t hs hst ht).2
  have hw := wu_omega_weighted_box (convolutionWuWindows N Δ V) (s := s) (t := t)
    (δ := δ) (N := N) (by
      intro d hd
      have hd' := wu_buchstab_prime_window_bounds (show 2 ≤ N by omega)
        hδ (show δ < 1 / 2 by linarith) hb hs hst ht hd
      exact rpow_le_rpow_of_exponent_le hd'.2.2.1.le
        (one_div_le_one_div_of_le (by linarith : 0 < s) hst))
  exact hw.trans (add_le_add_right herr _)

end Wu2008DoubleSieve

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.OmegaCombined

namespace Wu2008DoubleSieve

open Real

open scoped Interval

theorem wu_omega_first_stage_upper (k : ℕ) (hk : 1 ≤ k) {δ ε : ℝ}
    (hδ : 0 < δ) (hδhi : δ ≤ 1 / 10) (hε : 0 < ε) :
    ∃ T : ℕ, 4 ≤ T ∧ ∀ N0 : ℕ, T ≤ N0 → ∀ N : ℕ, N0 ≤ N → Even N →
      ∀ (i : ℕ) (Δ : ℝ) (V : Fin i → ℝ), wuSourceBox k δ N i Δ V →
      ∀ s t : ℝ, 2 ≤ s → s ≤ t → t ≤ 10 →
        let W := convolutionWuWindows N Δ V
        2 * wuBoxPhi N δ W s ≤
          2 * (wuUpperCoefficient t - wuImprovementAt true k δ t N0) *
              boxTheta N ((N : ℝ) ^ (1 / 2 - δ)) W -
            wuOmega2Sum N δ s t W + wuOmega3Sum N δ s t W +
              ε * boxTheta N ((N : ℝ) ^ (1 / 2 - δ)) W := by
  obtain ⟨T1, hT14, hT1⟩ := wu04_51 k hk hδ (show δ < 1 / 2 by linarith)
  obtain ⟨T2, hT2⟩ := wu_omega_weighted_source k hδ hδhi hε
  refine ⟨max T1 T2, hT14.trans (le_max_left _ _), ?_⟩
  intro N0 hN0 N hN he i Δ V hb s t hs hst ht
  have h1 := hT1 N0 ((le_max_left _ _).trans hN0) N hN he i Δ V hb
    t (by linarith) ht
  have h2 := hT2 N0 ((le_max_right _ _).trans hN0) N hN he i Δ V hb s t hs hst ht
  dsimp only at h2 ⊢
  linarith

theorem wu_omega12_upper (k : ℕ) (hk : 1 ≤ k) {δ ε : ℝ}
    (hδ : 0 < δ) (hδhi : δ ≤ 1 / 10) (hε : 0 < ε) :
    ∃ T : ℕ, 4 ≤ T ∧ ∀ N0 : ℕ, T ≤ N0 → ∀ N : ℕ, N0 ≤ N → Even N →
      ∀ (i : ℕ) (Δ : ℝ) (V : Fin i → ℝ), wuSourceBox k δ N i Δ V →
      ∀ s t : ℝ, 2 ≤ s → s ≤ t → 3 ≤ t → t ≤ 5 →
        let W := convolutionWuWindows N Δ V
        2 * wuBoxPhi N δ W s ≤
          (2 * (wuUpperCoefficient t - wuImprovementAt true k δ t N0) -
            (∫ u in (1 - 1 / s)..(1 - 1 / t),
              (wuLowerCoefficient (t * u) + wuImprovementAt false (k + 1) δ (t * u) N0) /
                (u * (1 - u))) + ε) *
            boxTheta N ((N : ℝ) ^ (1 / 2 - δ)) W +
          wuOmega3Sum N δ s t W := by
  obtain ⟨T1, hT14, hT1⟩ := wu_omega_first_stage_upper k hk hδ hδhi (half_pos hε)
  obtain ⟨T2, _, hT2⟩ := wu04_52 k hδ hδhi (half_pos hε)
  refine ⟨max T1 T2, hT14.trans (le_max_left _ _), ?_⟩
  intro N0 hN0 N hN he i Δ V hb s t hs hst ht ht5
  have h1 := hT1 N0 ((le_max_left _ _).trans hN0) N hN he i Δ V hb
    s t hs hst (by linarith)
  have h2 := hT2 N0 ((le_max_right _ _).trans hN0) N hN he i Δ V hb
    s t hs hst ht ht5
  dsimp only at h1 ⊢
  nlinarith

theorem wu04_first_weighted_omega12 (k : ℕ) (hk : 1 ≤ k) {δ ε : ℝ}
    (hδ : 0 < δ) (hδhi : δ ≤ 1 / 10) (hε : 0 < ε) :
    ∃ T : ℕ, 4 ≤ T ∧ ∀ N0 : ℕ, T ≤ N0 → ∀ N : ℕ, N0 ≤ N → Even N →
      ∀ (i : ℕ) (Δ : ℝ) (V : Fin i → ℝ), wuSourceBox k δ N i Δ V →
      ∀ s t : ℝ, 2 ≤ s → s ≤ 3 → 3 ≤ t → t ≤ 5 → 2 ≤ t - t / s →
        let W := convolutionWuWindows N Δ V
        2 * wuBoxPhi N δ W s ≤
          (2 * (wuUpperCoefficient t - wuImprovementAt true k δ t N0) -
            (∫ u in (1 - 1 / s)..(1 - 1 / t),
              (log (t * u - 1) + wuImprovementAt false (k + 1) δ (t * u) N0) /
                (u * (1 - u))) + ε) *
            boxTheta N ((N : ℝ) ^ (1 / 2 - δ)) W +
          wuOmega3Sum N δ s t W := by
  obtain ⟨T, hT4, hT⟩ := wu_omega12_upper k hk hδ hδhi hε
  refine ⟨T, hT4, ?_⟩
  intro N0 hN0 N hN he i Δ V hb s t hs hs3 ht ht5 hratio
  have h := hT N0 hN0 N hN he i Δ V hb s t hs (by linarith) ht ht5
  have heq := omega2_effective_lower_integral_eq_log k N0 δ hs
    (show s ≤ t by linarith) ht5 hratio
  simp only [wuEffectiveCoefficient, Bool.false_eq_true, ite_false] at heq
  dsimp only at h ⊢
  rw [heq] at h
  exact h

end Wu2008DoubleSieve

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.OmegaSwitchedCombined

namespace Wu2008DoubleSieve

open Real

open scoped Interval

theorem wu04_first_weighted_switched (k : ℕ) (hk : 1 ≤ k) {δ ε : ℝ}
    (hδ : 0 < δ) (hδhi : δ ≤ 1 / 10) (hε : 0 < ε) :
    ∃ T : ℕ, 4 ≤ T ∧ ∀ N0 : ℕ, T ≤ N0 → ∀ N : ℕ, N0 ≤ N → Even N →
      ∀ (i : ℕ) (Δ : ℝ) (V : Fin i → ℝ), wuSourceBox k δ N i Δ V →
      ∀ s t : ℝ, 2 ≤ s → s ≤ 3 → 3 ≤ t → t ≤ 5 → 2 ≤ t - t / s →
        let W := convolutionWuWindows N Δ V
        2 * wuBoxPhi N δ W s ≤
          (2 * (wuUpperCoefficient t - wuImprovementAt true k δ t N0) -
            (∫ u in (1 - 1 / s)..(1 - 1 / t),
              (log (t * u - 1) + wuImprovementAt false (k + 1) δ (t * u) N0) /
                (u * (1 - u))) + ε) *
            boxTheta N ((N : ℝ) ^ (1 / 2 - δ)) W +
          omega3SwitchedSiftedCount N δ s t (sqrt ((N : ℝ) ^ (1 / 2 - δ))) W := by
  obtain ⟨T1, hT14, hT1⟩ := wu04_first_weighted_omega12 k hk hδ hδhi (half_pos hε)
  obtain ⟨T2, _, hT2⟩ := wu04_54 k hδ (show δ < 1 / 2 by linarith) (half_pos hε)
  refine ⟨max T1 T2, hT14.trans (le_max_left _ _), ?_⟩
  intro N0 hN0 N hN he i Δ V hb s t hs hs3 ht ht5 hratio
  have h1 := hT1 N0 ((le_max_left _ _).trans hN0) N hN he
    i Δ V hb s t hs hs3 ht ht5 hratio
  have h2 := hT2 N0 ((le_max_right _ _).trans hN0) N hN he
    i Δ V hb s t hs (by linarith) (by linarith)
  dsimp only at h1 ⊢
  nlinarith

end Wu2008DoubleSieve

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.OmegaSwitchedSieveCombined

namespace Wu2008DoubleSieve

open Real

open scoped Interval

theorem omega3_switched_upper_R2_paid (k : ℕ) {δ ρ ε : ℝ}
    (hδ : 0 < δ) (hδhi : δ < 1 / 2) (hρ : 0 < ρ) (hε : 0 < ε) :
    ∃ T : ℕ, 4 ≤ T ∧ ∀ N : ℕ, T ≤ N → Even N →
      ∀ (i : ℕ) (Δ : ℝ) (V : Fin i → ℝ), wuSourceBox k δ N i Δ V →
      ∀ s t : ℝ, 2 ≤ s → s ≤ t → t ≤ 10 →
        let W := convolutionWuWindows N Δ V
        let Q := (N : ℝ) ^ (1 / 2 - δ)
        let Z := sqrt Q
        omega3SwitchedSiftedCount N δ s t Z W ≤
          omega3SieveX N δ s t W *
            (((1 + ρ) * (1 + ρ * exp (-eulerMascheroniConstant)) *
              (8 / (1 - 2 * δ))) * wuSingularSeries N / log N) +
            omega3SieveR1 N (⌊Q⌋₊ + 1) δ s t Z W + ε * boxTheta N Q W := by
  obtain ⟨T1, hT14, hT1⟩ := omega3_switched_upper_source_density hδ hδhi hρ
  obtain ⟨T2, _, hT2⟩ := omega3_sieve_R2_relative k hδ hδhi hε
  refine ⟨max T1 T2, hT14.trans (le_max_left _ _), ?_⟩
  intro N hN he i Δ V hb s t hs hst ht
  have hN1 := (le_max_left T1 T2).trans hN
  have hN2 := (le_max_right T1 T2).trans hN
  have hd : ∀ d ∈ boxConvolutionSupport (convolutionWuWindows N Δ V), 0 < d := by
    intro d hd
    exact (omega3_source_support_le_Q (by omega) hδ hδhi hb hd).1
  have henlarge := omega3_switched_sifted_le_closed N δ s t (sqrt ((N : ℝ) ^ (1 / 2 - δ)))
    (convolutionWuWindows N Δ V) hd
  have hfinite := hT1 N hN1 he i s t (convolutionWuWindows N Δ V)
  have hR2 := hT2 N hN2 i Δ V hb s t hs hst ht
  dsimp only at hfinite hR2 ⊢
  linarith

theorem wu04_first_weighted_switched_sieve (k : ℕ) (hk : 1 ≤ k) {δ ρ ε : ℝ}
    (hδ : 0 < δ) (hδhi : δ ≤ 1 / 10) (hρ : 0 < ρ) (hε : 0 < ε) :
    ∃ T : ℕ, 4 ≤ T ∧ ∀ N0 : ℕ, T ≤ N0 → ∀ N : ℕ, N0 ≤ N → Even N →
      ∀ (i : ℕ) (Δ : ℝ) (V : Fin i → ℝ), wuSourceBox k δ N i Δ V →
      ∀ s t : ℝ, 2 ≤ s → s ≤ 3 → 3 ≤ t → t ≤ 5 → 2 ≤ t - t / s →
        let W := convolutionWuWindows N Δ V
        let Q := (N : ℝ) ^ (1 / 2 - δ)
        let Z := sqrt Q
        2 * wuBoxPhi N δ W s ≤
          (2 * (wuUpperCoefficient t - wuImprovementAt true k δ t N0) -
            (∫ u in (1 - 1 / s)..(1 - 1 / t),
              (log (t * u - 1) + wuImprovementAt false (k + 1) δ (t * u) N0) /
                (u * (1 - u))) + ε) * boxTheta N Q W +
          omega3SieveX N δ s t W *
            (((1 + ρ) * (1 + ρ * exp (-eulerMascheroniConstant)) *
              (8 / (1 - 2 * δ))) * wuSingularSeries N / log N) +
          omega3SieveR1 N (⌊Q⌋₊ + 1) δ s t Z W := by
  obtain ⟨T1, hT14, hT1⟩ := wu04_first_weighted_switched k hk hδ hδhi (half_pos hε)
  obtain ⟨T2, _, hT2⟩ := omega3_switched_upper_R2_paid k hδ
    (show δ < 1 / 2 by linarith) hρ (half_pos hε)
  refine ⟨max T1 T2, hT14.trans (le_max_left _ _), ?_⟩
  intro N0 hN0 N hN he i Δ V hb s t hs hs3 ht ht5 hratio
  have h1 := hT1 N0 ((le_max_left _ _).trans hN0) N hN he
    i Δ V hb s t hs hs3 ht ht5 hratio
  have h2 := hT2 N (((le_max_right _ _).trans hN0).trans hN) he
    i Δ V hb s t hs (by linarith) (by linarith)
  dsimp only at h1 h2 ⊢
  nlinarith

end Wu2008DoubleSieve

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.SecondFunctionalPhiOmega2

namespace Wu2008DoubleSieve

namespace SecondFunctionalPhiOmega2

open FourthRowPhiOmega2 SecondFunctionalParameters

theorem actual_limit_block (p : SecondFunctionalParameters) (hp : p.MotherAdmissible)
    (hs : 2 ≤ p.s) (hS : 3 ≤ p.S) (hS5 : p.S ≤ 5)
    (k : ℕ) (hk : 1 ≤ k) {δ ε : ℝ}
    (hδ : 0 < δ) (hδhi : δ ≤ 1 / 10) (hε : 0 < ε) :
    ∃ T : ℕ, 4 ≤ T ∧ ∀ N : ℕ, T ≤ N → Even N →
      ∀ (i : ℕ) (Δ : ℝ) (V : Fin i → ℝ), wuSourceBox k δ N i Δ V →
        4 * wuBoxPhi N δ (convolutionWuWindows N Δ V) p.S +
          wuBoxPhi N δ (convolutionWuWindows N Δ V) p.kappa1 -
          wuOmega2Sum N δ p.s p.S (convolutionWuWindows N Δ V) -
          wuOmega2Sum N δ p.kappa2 p.S (convolutionWuWindows N Δ V) -
          wuOmega2Sum N δ p.kappa3 p.S (convolutionWuWindows N Δ V) ≤
        (4 * wuUpperCoefficient p.S + wuUpperCoefficient p.kappa1 -
          4 * wuImprovementLimit true δ p.S - wuImprovementLimit true δ p.kappa1 -
          J δ p.s p.S - J δ p.kappa2 p.S - J δ p.kappa3 p.S + ε) *
          boxTheta N ((N : ℝ) ^ (1 / 2 - δ)) (convolutionWuWindows N Δ V) := by
  have hs3 := hp.s_le_kappa3
  have h32 := hp.kappa3_lt_kappa2.le
  have h21 := hp.kappa2_lt_kappa1.le
  have h1S := hp.kappa1_le_S
  have hδhalf : δ < 1 / 2 := by linarith
  have heps : 0 < ε / 8 := by positivity
  obtain ⟨P, hP4, hP⟩ := phi_actual_limit_upper k hk hδ hδhalf
    (show 1 ≤ p.S by linarith) hp.S_le_ten heps
  obtain ⟨Q, _, hQ⟩ := phi_actual_limit_upper k hk hδ hδhalf
    (show 1 ≤ p.kappa1 by linarith) (h1S.trans hp.S_le_ten) heps
  obtain ⟨R, _, hR⟩ := omega2_actual_limit_lower k hk hδ hδhi
    hs (hs3.trans (h32.trans (h21.trans h1S))) hS hS5 heps
  obtain ⟨U, _, hU⟩ := omega2_actual_limit_lower k hk hδ hδhi
    (hs.trans (hs3.trans h32)) (h21.trans h1S) hS hS5 heps
  obtain ⟨Z, _, hZ⟩ := omega2_actual_limit_lower k hk hδ hδhi
    (hs.trans hs3) (h32.trans (h21.trans h1S)) hS hS5 heps
  let T := max (max P Q) (max (max R U) Z)
  have hPT : P ≤ T := (le_max_left _ _).trans (le_max_left _ _)
  have hQT : Q ≤ T := (le_max_right _ _).trans (le_max_left _ _)
  have hRT : R ≤ T := (le_max_left _ _).trans ((le_max_left _ _).trans (le_max_right _ _))
  have hUT : U ≤ T := (le_max_right _ _).trans ((le_max_left _ _).trans (le_max_right _ _))
  have hZT : Z ≤ T := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨T, hP4.trans hPT, ?_⟩
  intro N hN he i Δ V hb
  have hpN := hP N (hPT.trans hN) he i Δ V hb
  have hqN := hQ N (hQT.trans hN) he i Δ V hb
  have hrN := hR N (hRT.trans hN) he i Δ V hb
  have huN := hU N (hUT.trans hN) he i Δ V hb
  have hzN := hZ N (hZT.trans hN) he i Δ V hb
  nlinarith only [hpN, hqN, hrN, huN, hzN]

end SecondFunctionalPhiOmega2

end Wu2008DoubleSieve

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.Gamma5GainGeometry

namespace Wu2008DoubleSieve

open Finset Set Real Filter

open scoped Classical Topology

noncomputable def gamma5GainScale {i : ℕ} (N : ℕ) (δ : ℝ) (V : Fin i → ℝ) : ℝ :=
  (N : ℝ) ^ (1 / 2 - δ) / ∏ j, V j

theorem gamma5Gain_mesh_eventually (k : ℕ) {δ ε : ℝ}
    (hδ : 0 < δ) (hδhi : δ ≤ 1 / 10) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ i : ℕ, ∀ Δ : ℝ, ∀ V : Fin i → ℝ,
      wuSourceBox k δ N i Δ V →
      1 < Δ ∧ 1 < gamma5GainScale N δ V ∧
        ((k : ℝ) + 1) * log Δ / log (gamma5GainScale N δ V) < ε := by
  have ha : 0 < δ ^ (k + 1) := pow_pos hδ _
  have hlog := tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hdecay : Tendsto (fun N : ℕ => (2 * ((k : ℝ) + 1) / δ ^ (k + 1)) / log N)
      atTop (𝓝 0) := tendsto_const_nhds.div_atTop hlog
  filter_upwards [eventually_ge_atTop (2 : ℕ), hlog.eventually (eventually_ge_atTop (1 : ℝ)),
    hdecay.eventually (gt_mem_nhds hε)] with N hN hL herr
  intro i Δ V hb
  have hN1 : (1 : ℝ) < N := by exact_mod_cast (show 1 < N by omega)
  have hLp : 0 < log (N : ℝ) := log_pos hN1
  have hΔ : 1 < Δ := by
    have := rpow_pos_of_pos hLp (-4 : ℝ)
    linarith [hb.2.1]
  have hneg : log (N : ℝ) ^ (-4 : ℝ) ≤ 1 :=
    rpow_le_one_of_one_le_of_nonpos hL (by norm_num)
  have hld : log Δ ≤ 2 := by
    have := log_le_sub_one_of_pos (by linarith : 0 < Δ)
    linarith [hb.2.2.1]
  have hR := reboxing_box_level_ge_lower hN hδ hδhi hb
  have hR1 : 1 < gamma5GainScale N δ V := (one_lt_rpow hN1 ha).trans_le hR
  have hlR : δ ^ (k + 1) * log (N : ℝ) ≤ log (gamma5GainScale N δ V) := by
    have h := log_le_log (rpow_pos_of_pos (by linarith : (0 : ℝ) < N) _) hR
    simpa only [gamma5GainScale, log_rpow (by linarith : (0 : ℝ) < N)] using h
  refine ⟨hΔ, hR1, lt_of_le_of_lt ?_ herr⟩
  calc
    _ ≤ (((k : ℝ) + 1) * 2) / (δ ^ (k + 1) * log N) := by
      apply div_le_div₀ (by positivity)
        (mul_le_mul_of_nonneg_left hld (by positivity)) (mul_pos ha hLp) hlR
    _ = _ := by ring

theorem gamma5Gain_coordinate_drift {i k N p : ℕ} {δ Δ : ℝ} {V : Fin i → ℝ}
    (hN : 2 ≤ N) (hδ : 0 < δ) (hδhi : δ ≤ 1 / 10)
    (hb : wuSourceBox k δ N i Δ V) {d : ℕ}
    (hd : d ∈ boxConvolutionSupport (convolutionWuWindows N Δ V))
    (hp : 1 ≤ p) (hpR : (p : ℝ) ≤ (N : ℝ) ^ (1 / 2 - δ) / d) :
    0 ≤ gamma5MassCoordinate (gamma5GainScale N δ V) p -
        gamma5MassCoordinate ((N : ℝ) ^ (1 / 2 - δ) / d) p ∧
      gamma5MassCoordinate (gamma5GainScale N δ V) p -
        gamma5MassCoordinate ((N : ℝ) ^ (1 / 2 - δ) / d) p ≤
        (i : ℝ) * log Δ / log (gamma5GainScale N δ V) := by
  have hN1 : (1 : ℝ) < N := by exact_mod_cast (show 1 < N by omega)
  have hΔ : 1 < Δ := by
    have := rpow_pos_of_pos (log_pos hN1) (-4 : ℝ)
    linarith [hb.2.1]
  have hV : ∀ j, 0 < V j := fun j =>
    (rpow_pos_of_pos (by linarith : (0 : ℝ) < N) _).trans_le (hb.2.2.2.2.1 j)
  have hR0 : 1 < gamma5GainScale N δ V :=
    (one_lt_rpow hN1 (pow_pos hδ _)).trans_le (reboxing_box_level_ge_lower hN hδ hδhi hb)
  have hr := reboxing_support_level_bounds (Q := (N : ℝ) ^ (1 / 2 - δ))
    (rpow_nonneg (Nat.cast_nonneg N) _)
    (by linarith : 0 < Δ) hV hd
  have hR : 1 < (N : ℝ) ^ (1 / 2 - δ) / d := hR0.trans_le hr.1
  have hlo := log_le_log (by linarith : 0 < gamma5GainScale N δ V) hr.1
  have hhi := log_le_log (by linarith : 0 < (N : ℝ) ^ (1 / 2 - δ) / d) hr.2
  change log ((N : ℝ) ^ (1 / 2 - δ) / d) ≤ log (gamma5GainScale N δ V * Δ ^ i) at hhi
  rw [log_mul (by linarith : gamma5GainScale N δ V ≠ 0)
    (pow_pos (by linarith : 0 < Δ) i).ne', log_pow] at hhi
  have hLp : 0 ≤ log (p : ℝ) := log_nonneg (by exact_mod_cast hp)
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (show 0 < p by omega)
  have hpL := log_le_log hp0 hpR
  have hL0 := log_pos hR0
  have hL := log_pos hR
  have ht : 0 ≤ log (p : ℝ) / log ((N : ℝ) ^ (1 / 2 - δ) / d) :=
    div_nonneg hLp hL.le
  have ht1 : log (p : ℝ) / log ((N : ℝ) ^ (1 / 2 - δ) / d) ≤ 1 :=
    (div_le_one hL).mpr hpL
  have he : gamma5MassCoordinate (gamma5GainScale N δ V) p -
      gamma5MassCoordinate ((N : ℝ) ^ (1 / 2 - δ) / d) p =
      (log (p : ℝ) / log ((N : ℝ) ^ (1 / 2 - δ) / d)) *
        ((log ((N : ℝ) ^ (1 / 2 - δ) / d) - log (gamma5GainScale N δ V)) /
          log (gamma5GainScale N δ V)) := by
    have halg (a b c : ℝ) (hb : b ≠ 0) (hc : c ≠ 0) :
        a / b - a / c = (a / c) * ((c - b) / b) := by
      field_simp
    exact halg _ _ _ hL0.ne' hL.ne'
  rw [he]
  constructor
  · exact mul_nonneg ht (div_nonneg (sub_nonneg.mpr hlo) hL0.le)
  · calc
      _ ≤ 1 * ((i : ℝ) * log Δ / log (gamma5GainScale N δ V)) :=
        mul_le_mul ht1 (div_le_div_of_nonneg_right (by linarith) hL0.le)
          (div_nonneg (sub_nonneg.mpr hlo) hL0.le) (by norm_num)
      _ = _ := one_mul _

end Wu2008DoubleSieve

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.Gamma5GainGrid

namespace Wu2008DoubleSieve

open Finset Set Real Filter

open scoped Classical Topology

noncomputable def gamma5GainStep (R Δ : ℝ) : ℝ := log Δ / log R

noncomputable def gamma5GainSize (R Δ A B : ℝ) : ℕ := ⌊(B - A) / gamma5GainStep R Δ⌋₊

noncomputable def gamma5GainPoint (R Δ A : ℝ) (j : ℕ) : ℝ := A + j * gamma5GainStep R Δ

noncomputable def gamma5GainTerminal (R Δ A B : ℝ) : ℝ :=
  gamma5GainPoint R Δ A (gamma5GainSize R Δ A B)

noncomputable def gamma5GainEnd (R Δ A : ℝ) (j : ℕ) : ℝ := R ^ gamma5GainPoint R Δ A (j + 1)

theorem gamma5Gain_step_pos {R Δ : ℝ} (hR : 1 < R) (hΔ : 1 < Δ) :
    0 < gamma5GainStep R Δ := div_pos (log_pos hΔ) (log_pos hR)

theorem gamma5Gain_terminal_bounds {R Δ A B : ℝ} (hR : 1 < R) (hΔ : 1 < Δ) (hAB : A ≤ B) :
    A ≤ gamma5GainTerminal R Δ A B ∧ gamma5GainTerminal R Δ A B ≤ B ∧
      B < gamma5GainTerminal R Δ A B + gamma5GainStep R Δ := by
  have hh := gamma5Gain_step_pos hR hΔ
  have hl := (le_div_iff₀ hh).mp (Nat.floor_le (div_nonneg (sub_nonneg.mpr hAB) hh.le))
  have hu := (div_lt_iff₀ hh).mp (Nat.lt_floor_add_one ((B - A) / gamma5GainStep R Δ))
  unfold gamma5GainTerminal gamma5GainPoint gamma5GainSize
  refine ⟨le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) hh.le), ?_, ?_⟩ <;> linarith

theorem gamma5Gain_point_strictMono {R Δ : ℝ} (hR : 1 < R) (hΔ : 1 < Δ) (A : ℝ) :
    StrictMono (gamma5GainPoint R Δ A) := by
  intro j l hjl
  exact add_lt_add_right
    (mul_lt_mul_of_pos_right (by exact_mod_cast hjl) (gamma5Gain_step_pos hR hΔ)) _

theorem gamma5Gain_point_bounds {R Δ A B : ℝ} {j : ℕ}
    (hR : 1 < R) (hΔ : 1 < Δ) (hAB : A ≤ B) (hj : j < gamma5GainSize R Δ A B) :
    A ≤ gamma5GainPoint R Δ A j ∧ gamma5GainPoint R Δ A (j + 1) ≤ B := by
  have hm := (gamma5Gain_point_strictMono hR hΔ A).monotone
  exact ⟨by simpa [gamma5GainPoint] using hm (Nat.zero_le j),
    (hm (by omega)).trans (gamma5Gain_terminal_bounds hR hΔ hAB).2.1⟩

theorem gamma5Gain_point_power {R Δ : ℝ} (hR : 1 < R) (hΔ : 1 < Δ) (A : ℝ) (j : ℕ) :
    R ^ gamma5GainPoint R Δ A j = reboxingAlpha (R ^ A) Δ 1 j := by
  have hR0 : 0 < R := by linarith
  have hh : R ^ gamma5GainStep R Δ = Δ := by
    rw [gamma5GainStep, rpow_def_of_pos hR0, mul_div_cancel₀ _ (log_pos hR).ne',
      exp_log (by linarith : 0 < Δ)]
  rw [gamma5GainPoint, rpow_add hR0, mul_comm (j : ℝ), rpow_mul hR0.le, hh]
  simp [reboxingAlpha]

theorem gamma5Gain_end_lower {R Δ : ℝ} (hR : 1 < R) (hΔ : 1 < Δ) (A : ℝ) (j : ℕ) :
    gamma5GainEnd R Δ A j / Δ = R ^ gamma5GainPoint R Δ A j := by
  unfold gamma5GainEnd
  rw [gamma5Gain_point_power hR hΔ, gamma5Gain_point_power hR hΔ]
  push_cast
  rw [reboxingAlpha_step (by linarith : 0 < Δ), mul_div_cancel_right₀ _ (by linarith : Δ ≠ 0)]

theorem gamma5Gain_grid_sum {R Δ : ℝ} (hR : 1 < R) (hΔ : 1 < Δ)
    (N : ℕ) (A B : ℝ) (f : ℕ → ℝ) :
    (∑ p ∈ primeWindow N (R ^ A) (R ^ gamma5GainTerminal R Δ A B), f p) =
      ∑ j ∈ range (gamma5GainSize R Δ A B),
        ∑ p ∈ primeWindow N (gamma5GainEnd R Δ A j / Δ) (gamma5GainEnd R Δ A j), f p := by
  simp_rw [gamma5Gain_end_lower hR hΔ, gamma5GainEnd, gamma5Gain_point_power hR hΔ]
  have h := reboxingAlpha_sum_partition (rpow_pos_of_pos (by linarith : 0 < R) A)
    hΔ N (gamma5GainSize R Δ A B) f (t := 1)
  simpa [gamma5GainTerminal, reboxingAlpha_zero, gamma5Gain_point_power hR hΔ] using h

end Wu2008DoubleSieve

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.Gamma5GainPacking

namespace Wu2008DoubleSieve

open Finset Set Real Filter

open scoped Classical Topology

theorem gamma5Gain_window_mono (N : ℕ) {a b c d : ℝ} (ha : a ≤ b) (hd : c ≤ d) :
    primeWindow N b c ⊆ primeWindow N a d := by
  intro p hp
  obtain ⟨hp, hc, hlo, hhi⟩ := mem_primeWindow.mp hp
  exact mem_primeWindow.mpr ⟨hp, hc, ha.trans hlo, hhi.trans_le hd⟩

end Wu2008DoubleSieve

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.FourthRowMotherSourceBands

namespace Wu2008DoubleSieve

open Finset

open scoped Classical

theorem fourthRowMother_single_mass (N d : ℕ) (a u : ℝ) :
    fourthRowMotherSingle N d (d * N) a u =
      ∑ ell ∈ sieveCarrier N d (d * N) a,
        ((divisorsIn (primeWindow (d * N) a u) ((N - ell) / d)).card : ℝ) := by
  simp only [fourthRowMotherSingle, sourceSieveCount, Int.cast_natCast]
  simp only [← fourthRowMother_fixed_carrier N d _ (d * N) a (dvd_mul_right d N),
    divisorsIn, ← sum_boole]
  rw [sum_comm]

theorem fourthRowMother_cutoff_card (N d : ℕ) {a b : ℝ} (hab : a ≤ b) :
    (sourceSieveCount N d (d * N) b : ℝ) =
      ∑ ell ∈ sieveCarrier N d (d * N) a,
        if divisorsIn (primeWindow (d * N) a b) ((N - ell) / d) = ∅
          then (1 : ℝ) else 0 := by
  rw [sum_boole]
  change _ = ((siftedIndices (sieveCarrier N d (d * N) a)
    (fun ell => (N - ell) / d) (primeWindow (d * N) a b)).card : ℝ)
  rw [siftedIndices_sieveCarrier N d (d * N) hab]
  simp only [sourceSieveCount, source_double_sieve_carriers, Int.cast_natCast]

end Wu2008DoubleSieve

end
