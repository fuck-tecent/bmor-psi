import Mathlib
import Conjectures.Goldbach.SynthWu2008ChenDoubleSieveConstant0836.WuPart061
import Conjectures.Goldbach.SynthWu2008ChenDoubleSieveConstant0836.WuPart062
import Conjectures.Goldbach.SynthWu2008ChenDoubleSieveConstant0836.WuPart063

-- Adapted from subfish-zhou/goldbach-lean, Apache-2.0.

section

-- Source: MathlibNt.Wu2008DoubleSieve.ReboxingUpperNormalization

namespace Wu2008DoubleSieve

open Finset Filter Real

open scoped Classical Topology

open AnalyticNumberTheory.LargeSieve.Bombieri1965Richert418

theorem wu_inserted_theta_upper_coefficient {N d p : ℕ} {Q a b : ℝ}
    (hN : 0 < N) (hd : 0 < d) (hp : p.Prime) (hp2 : 2 < p)
    (hpN : p.Coprime N) (hD : 1 < Q / d)
    (hpupper : (p : ℝ) ≤ (Q / d) ^ (1 / 2 : ℝ))
    (ha : 0 ≤ a) (hab : a ≤ b) :
    a * (wuSingularSeries ((d * p) * N) /
      ((Nat.totient (d * p) : ℝ) * log (Q / (d * p)))) ≤
      (wuSingularSeries (d * N) / ((Nat.totient d : ℝ) * log (Q / d))) *
        (b / (((p : ℝ) - 2) * (1 - log (p : ℝ) / log (Q / d)))) := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hp2' : (2 : ℝ) < p := by exact_mod_cast hp2
  have hgap := reboxing_log_ratio_half hD hp0 hpupper
  have hgap0 : 0 < 1 - log (p : ℝ) / log (Q / d) := by linarith
  have hw : 0 ≤ wuSingularSeries (d * N) /
      ((Nat.totient d : ℝ) * log (Q / d)) :=
    div_nonneg (wuSingularSeries_pos _ (Nat.mul_pos hd hN)).le
      (mul_nonneg (Nat.cast_nonneg _) (log_pos hD).le)
  have hlane : (if p ∣ d then 1 / (p : ℝ) else 1 / ((p : ℝ) - 2)) ≤
      1 / ((p : ℝ) - 2) := by
    split_ifs
    · exact one_div_le_one_div_of_le (by linarith) (by linarith)
    · exact le_rfl
  have hweight :
      (if p ∣ d then 1 / (p : ℝ) else 1 / ((p : ℝ) - 2)) /
          (1 - log (p : ℝ) / log (Q / d)) ≤
        1 / (((p : ℝ) - 2) * (1 - log (p : ℝ) / log (Q / d))) := by
    simpa only [div_div] using div_le_div_of_nonneg_right hlane hgap0.le
  rw [wu_inserted_theta_weight hN hd hp hp2 hpN hD, mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ hw
  calc
    _ ≤ a * (1 / (((p : ℝ) - 2) * (1 - log (p : ℝ) / log (Q / d)))) :=
      mul_le_mul_of_nonneg_left hweight ha
    _ ≤ b * (1 / (((p : ℝ) - 2) * (1 - log (p : ℝ) / log (Q / d)))) :=
      mul_le_mul_of_nonneg_right hab (by positivity)
    _ = _ := by ring

theorem reboxingGeometricMain_upper_prime_add_R3 (k : ℕ) {δ : ℝ}
    (hδ : 0 < δ) (hδhi : δ ≤ 1 / 10) :
    ∃ T : ℕ, 4 ≤ T ∧ ∀ N0 : ℕ, T ≤ N0 → ∀ N : ℕ, N0 ≤ N →
      ∀ (i : ℕ) (Δ : ℝ) (V : Fin i → ℝ), wuSourceBox k δ N i Δ V →
      ∀ s t : ℝ, 2 ≤ s → s ≤ t → t ≤ 10 →
      let q := (N : ℝ) ^ (1 / 2 - δ) / (∏ l, V l)
      ∀ r : ℕ, reboxingAlpha q Δ t r ≤ q ^ (1 / s) →
        q ^ (1 / s) < reboxingAlpha q Δ t (r + 1) →
        reboxingGeometricMain true k N0 N δ Δ V t r
            (fun j => reboxingS1 q Δ t (j + 1)) ≤
          reboxingPrimeSum false N δ s t (convolutionWuWindows N Δ V)
            (fun d p => wuEffectiveCoefficient true (k + 1) δ N0
              (log ((N : ℝ) ^ (1 / 2 - δ) / d) / log p - 1)) +
          reboxingR3Absolute true k N0 N δ Δ V t := by
  obtain ⟨T1, hT14, hparameters⟩ := reboxing_source_parameters k hδ hδhi
  obtain ⟨T2, hT2⟩ := eventually_atTop.mp
    (wuEffectiveCoefficient_uniform_monotone_bound true (k + 1) (by omega)
      hδ (by linarith : δ < 1 / 2))
  obtain ⟨T3, hT3⟩ := eventually_atTop.mp
    (wuEffectiveCoefficient_uniform_signed_bounds true (k + 1) (by omega)
      hδ (by linarith : δ < 1 / 2))
  obtain ⟨T4, hT4⟩ := eventually_atTop.mp
    (((tendsto_rpow_atTop (pow_pos hδ (k + 2))).comp
      tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop (4 : ℝ)))
  refine ⟨max T1 (max T2 (max T3 T4)), hT14.trans (le_max_left _ _), ?_⟩
  intro N0 hN0 N hN i Δ V hb s t hs hst ht q r hrlo hrhi
  have hN01 : T1 ≤ N0 := by omega
  have hN02 : T2 ≤ N0 := by omega
  have hN03 : T3 ≤ N0 := by omega
  have hN04 : T4 ≤ N0 := by omega
  have hN4 : 4 ≤ N := hT14.trans (hN01.trans hN)
  have hN2 : 2 ≤ N := by omega
  have hNr : (1 : ℝ) < N := by exact_mod_cast (show 1 < N by omega)
  have hNpos : (0 : ℝ) < N := by linarith
  have hΔ : 1 < Δ := by
    have hpow := rpow_pos_of_pos (log_pos hNr) (-4 : ℝ)
    linarith [hb.2.1]
  have hΔ0 : 0 < Δ := by linarith
  have hV : ∀ j, 0 < V j := fun j =>
    (rpow_pos_of_pos hNpos _).trans_le (hb.2.2.2.2.1 j)
  let Q := (N : ℝ) ^ (1 / 2 - δ)
  let W := convolutionWuWindows N Δ V
  let a := reboxingAlpha q Δ t
  let g := fun d p : ℕ => wuEffectiveCoefficient true (k + 1) δ N0
    (log (Q / d) / log p - 1)
  let F := fun d p : ℕ =>
    g d p / (((p : ℝ) - 2) * (1 - log (p : ℝ) / log (Q / d)))
  let b := fun d : ℕ =>
    wuSingularSeries (d * N) / ((Nat.totient d : ℝ) * log (Q / d))
  let w := fun d : ℕ => (convolutionCoeff W d : ℝ) *
    wuSingularSeries (d * N) / ((Nat.totient d : ℝ) * log (Q / d))
  have hQ : 0 < Q := rpow_pos_of_pos hNpos _
  have hq : 1 < q :=
    (one_lt_rpow hNr (pow_pos hδ (k + 1))).trans_le
      (reboxing_box_level_ge_lower hN2 hδ hδhi hb)
  have hq0 : 0 < q := by linarith
  have hs0 : 0 < s := by linarith
  have ht0 : 0 < t := by linarith
  have hY4 : 4 ≤ q ^ (1 / t) :=
    (hT4 N (hN04.trans hN)).trans
      (reboxing_endpoint_lower hN2 hδ hδhi hb ht0 ht le_rfl)
  have hmono := (hT2 N0 hN02).1
  have hcoeff : ∀ u ∈ Set.Icc (1 : ℝ) 10,
      0 ≤ wuEffectiveCoefficient true (k + 1) δ N0 u := by
    intro u hu
    exact (hT3 N0 hN03 u hu).1
  have hli : 0 ≤ 4 * logarithmicIntegral N := by
    have hli0 : 0 ≤ logarithmicIntegral N :=
      (by positivity : (0 : ℝ) ≤ N / (2 * log N)).trans (box_trueLi_lower hN4)
    positivity
  have hsupport := fun d hd => reboxing_support_level_bounds hQ.le hΔ0 hV
    (N := N) (d := d) hd
  have hpos := fun d hd =>
    (reboxing_support_product_bounds hΔ0 (fun j => (hV j).le) (N := N) (d := d) hd).1
  have hD : ∀ d ∈ boxConvolutionSupport W, 1 < Q / d :=
    fun d hd => hq.trans_le (hsupport d hd).1
  have hb0 : ∀ d ∈ boxConvolutionSupport W, 0 ≤ b d := by
    intro d hd
    exact div_nonneg (wuSingularSeries_pos _ (Nat.mul_pos (hpos d hd) (by omega))).le
      (mul_nonneg (Nat.cast_nonneg _) (log_pos (hD d hd)).le)
  have hw0 : ∀ d ∈ boxConvolutionSupport W, 0 ≤ w d := by
    intro d hd
    have he : w d = (convolutionCoeff W d : ℝ) * b d := by dsimp [w, b]; ring
    rw [he]
    exact mul_nonneg (Nat.cast_nonneg _) (hb0 d hd)
  obtain ⟨r', hrlo', hrhi', hp⟩ :=
    hparameters N (hN01.trans hN) i Δ V hb s t hs hst ht
  have herr : r' = r :=
    reboxingAlpha_terminal_unique hq0 hΔ ⟨hrlo', hrhi'⟩ ⟨hrlo, hrhi⟩
  subst r'
  have hblocks :
      reboxingGeometricMain true k N0 N δ Δ V t r
          (fun j => reboxingS1 q Δ t (j + 1)) ≤
        4 * logarithmicIntegral N *
          ∑ j ∈ range r, ∑ d ∈ boxConvolutionSupport W,
            (convolutionCoeff W d : ℝ) *
              ∑ p ∈ primeWindow N (a j) (a (j + 1)), b d * F d p := by
    unfold reboxingGeometricMain
    rw [mul_sum]
    apply sum_le_sum
    intro j hj
    have hjr : j + 1 ≤ r := by have := mem_range.mp hj; omega
    have hpj := hp (j + 1) (by omega) hjr
    simp only [Nat.cast_add, Nat.cast_one, add_sub_cancel_right] at hpj
    obtain ⟨_, hjhi, _, hS1lo, hS1hi, _, _, hatoms⟩ := hpj
    rw [boxTheta_cons, mul_left_comm
      (wuEffectiveCoefficient true (k + 1) δ N0 (reboxingS1 q Δ t (j + 1)))]
    apply mul_le_mul_of_nonneg_left _ hli
    simp only [mul_sum]
    apply sum_le_sum
    intro d hd
    apply sum_le_sum
    intro p hpmem
    have hatom := hatoms d hd p hpmem
    obtain ⟨hpp, hpN, hpY, hpZ⟩ := mem_primeWindow.mp hpmem
    have hstart : q ^ (1 / t) ≤ a j := by
      simpa only [a, reboxingAlpha_zero] using
        (reboxingAlpha_strictMono (t := t) hq0 hΔ).monotone
          (show (0 : ℝ) ≤ j by positivity)
    have hp4 : (4 : ℝ) ≤ p := hY4.trans (hstart.trans hpY)
    have hp2 : 2 < p := by exact_mod_cast (show (2 : ℝ) < p by linarith)
    have hpupper : (p : ℝ) ≤ (Q / d) ^ (1 / 2 : ℝ) :=
      hpZ.le.trans (hjhi.trans
        ((reboxing_support_cutoff_bounds hQ.le hΔ0 hV hs0 hd).1.trans
          (rpow_le_rpow_of_exponent_le (hD d hd).le
            (one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 2) hs))))
    have hc := wu_inserted_theta_upper_coefficient (Q := Q)
      (show 0 < N by omega) (hpos d hd) hpp hp2 hpN (hD d hd) hpupper
      (hcoeff _ ⟨hS1lo, hS1hi⟩)
      (hmono ⟨hS1lo, hS1hi⟩ ⟨hatom.2.2.1, hatom.2.2.2.1⟩ hatom.1)
    rw [mul_left_comm
      (wuEffectiveCoefficient true (k + 1) δ N0 (reboxingS1 q Δ t (j + 1)))]
    exact mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg (convolutionCoeff W d))
  have hpart := reboxingAlpha_convolution_sum_partition (t := t) hq0 hΔ N r W
    (fun d p => b d * F d p)
  rw [← hpart] at hblocks
  have hrect :
      reboxingGeometricMain true k N0 N δ Δ V t r
          (fun j => reboxingS1 q Δ t (j + 1)) ≤
        4 * logarithmicIntegral N *
          ∑ d ∈ boxConvolutionSupport W,
            w d * ∑ p ∈ primeWindow N (a 0) (a r), F d p := by
    convert hblocks using 1
    congr 1
    apply sum_congr rfl
    intro d _
    rw [← mul_sum]
    dsimp [w, b]
    ring
  have hwindow : ∀ d ∈ boxConvolutionSupport W,
      (∑ p ∈ primeWindow N (a 0) (a r), F d p) ≤
        (∑ p ∈ primeWindow N (wuLocalCutoff N δ d t) (wuLocalCutoff N δ d s), F d p) +
        ∑ p ∈ primeWindow N (q ^ (1 / t)) ((Q / d) ^ (1 / t)), |F d p| := by
    intro d hd
    let A := primeWindow N (a 0) (a r)
    let B := primeWindow N (wuLocalCutoff N δ d t) (wuLocalCutoff N δ d s)
    let C := primeWindow N (q ^ (1 / t)) ((Q / d) ^ (1 / t))
    have hsub : A ⊆ B ∪ C := by
      intro p hpA
      obtain ⟨hpp, hpc, hpl, hpu⟩ := mem_primeWindow.mp hpA
      have hlow : q ^ (1 / t) ≤ (p : ℝ) := by
        simpa only [a, reboxingAlpha_zero] using hpl
      by_cases hc : (p : ℝ) < (Q / d) ^ (1 / t)
      · exact mem_union_right _ (mem_primeWindow.mpr ⟨hpp, hpc, hlow, hc⟩)
      · exact mem_union_left _ (mem_primeWindow.mpr ⟨hpp, hpc, le_of_not_gt hc,
          hpu.trans_le (hrlo.trans (reboxing_support_cutoff_bounds hQ.le hΔ0 hV hs0 hd).1)⟩)
    have hdis : Disjoint B C := by
      apply disjoint_left.mpr
      intro p hpB hpC
      have h1 := (mem_primeWindow.mp hpB).2.2.1
      have h2 := (mem_primeWindow.mp hpC).2.2.2
      exact (not_lt_of_ge h1) h2
    have hF0 : ∀ p ∈ B, 0 ≤ F d p := by
      intro p hpB
      have hp' := mem_primeWindow.mp hpB
      have hpr : (1 : ℝ) < p := by exact_mod_cast hp'.1.one_lt
      have hu := wu_buchstab_prime_parameter_mem hN2 hδ
        (by linarith : δ < 1 / 2) hb hs hst ht hd hpB
      have hlog : log ((Q / d) / p) / log p = log (Q / d) / log p - 1 := by
        rw [log_div (by linarith [hD d hd] : Q / d ≠ 0)
          (by linarith : (p : ℝ) ≠ 0), sub_div, div_self (log_pos hpr).ne']
      change 1 ≤ log ((Q / d) / p) / log p ∧
        log ((Q / d) / p) / log p ≤ 10 at hu
      rw [hlog] at hu
      have hg0 : 0 ≤ g d p := hcoeff _ hu
      have hp4 : (4 : ℝ) ≤ p := hY4.trans
        ((reboxing_support_cutoff_bounds hQ.le hΔ0 hV ht0 hd).1.trans hp'.2.2.1)
      have hpupper : (p : ℝ) ≤ (Q / d) ^ (1 / 2 : ℝ) :=
        hp'.2.2.2.le.trans (rpow_le_rpow_of_exponent_le (hD d hd).le
          (one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 2) hs))
      have hw := (reboxing_prime_weight_le_four_div (hD d hd) hp4 hpupper).1
      dsimp only [F]
      rw [div_eq_mul_inv]
      exact mul_nonneg hg0 (by simpa only [one_div] using hw)
    calc
      _ ≤ ∑ p ∈ A, |F d p| := sum_le_sum fun _ _ => le_abs_self _
      _ ≤ ∑ p ∈ B ∪ C, |F d p| :=
        sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => abs_nonneg _)
      _ = _ := by
        rw [sum_union hdis]
        congr 1
        exact sum_congr rfl fun p hpB => abs_of_nonneg (hF0 p hpB)
  apply hrect.trans
  unfold reboxingPrimeSum reboxingR3Absolute
  simp only [Bool.false_eq_true, ite_false]
  rw [← mul_add, ← sum_add_distrib]
  apply mul_le_mul_of_nonneg_left _ hli
  apply sum_le_sum
  intro d hd
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (hwindow d hd) (hw0 d hd)

theorem reboxingRawPrimeSum_upper_prime (k : ℕ) {δ ε : ℝ}
    (hδ : 0 < δ) (hδhi : δ ≤ 1 / 10) (hε : 0 < ε) :
    ∃ T : ℕ, 4 ≤ T ∧ ∀ N0 : ℕ, T ≤ N0 → ∀ N : ℕ, N0 ≤ N → Even N →
      ∀ (i : ℕ) (Δ : ℝ) (V : Fin i → ℝ), wuSourceBox k δ N i Δ V →
      ∀ s t : ℝ, 2 ≤ s → s ≤ t → t ≤ 10 →
        reboxingRawPrimeSum true N δ s t (convolutionWuWindows N Δ V) ≤
          reboxingPrimeSum false N δ s t (convolutionWuWindows N Δ V)
            (fun d p => wuEffectiveCoefficient true (k + 1) δ N0
              (log ((N : ℝ) ^ (1 / 2 - δ) / d) / log p - 1)) +
          ε * boxTheta N ((N : ℝ) ^ (1 / 2 - δ)) (convolutionWuWindows N Δ V) := by
  obtain ⟨T1, hT14, hraw⟩ := reboxingRawPrimeSum_upper_geometric k hδ hδhi (half_pos hε)
  obtain ⟨T2, _, hnormalize⟩ := reboxingGeometricMain_upper_prime_add_R3 k hδ hδhi
  obtain ⟨T3, _, hR3⟩ := reboxingR3Absolute_relative k hδ hδhi (half_pos hε)
  refine ⟨max T1 (max T2 T3), hT14.trans (le_max_left _ _), ?_⟩
  intro N0 hN0 N hN he i Δ V hb s t hs hst ht
  have h1 : T1 ≤ N0 := by omega
  have h2 : T2 ≤ N0 := by omega
  have h3 : T3 ≤ N0 := by omega
  obtain ⟨r, hrlo, hrhi, hmain⟩ := hraw N0 h1 N hN he i Δ V hb s t hs hst ht
  have hprime := hnormalize N0 h2 N hN i Δ V hb s t hs hst ht r hrlo hrhi
  have hboundary := (hR3 N0 h3 N hN i Δ V hb t (by linarith) ht true).2
  linarith

end Wu2008DoubleSieve

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.ImprovementCrossUpper

namespace Wu2008DoubleSieve

open Finset Filter Real

open scoped Classical Topology Interval

theorem reboxingRawPrimeSum_upper_integral (k : ℕ) {δ ε : ℝ}
    (hδ : 0 < δ) (hδhi : δ ≤ 1 / 10) (hε : 0 < ε) :
    ∃ T : ℕ, 4 ≤ T ∧ ∀ N0 : ℕ, T ≤ N0 → ∀ N : ℕ, N0 ≤ N → Even N →
      ∀ (i : ℕ) (Δ : ℝ) (V : Fin i → ℝ), wuSourceBox k δ N i Δ V →
      ∀ s t : ℝ, 2 ≤ s → s ≤ t → t ≤ 10 →
        reboxingRawPrimeSum true N δ s t (convolutionWuWindows N Δ V) ≤
          ((∫ u in (s - 1)..(t - 1), wuEffectiveCoefficient true (k + 1) δ N0 u / u) +
            ε) * boxTheta N ((N : ℝ) ^ (1 / 2 - δ)) (convolutionWuWindows N Δ V) := by
  obtain ⟨T1, hT14, hT1⟩ := reboxingRawPrimeSum_upper_prime k hδ hδhi (half_pos hε)
  obtain ⟨T2, _, hT2⟩ := wu_reboxing_prime_integral_relative true k hδ
    (by linarith : δ < 1 / 2) (half_pos hε)
  refine ⟨max T1 T2, hT14.trans (le_max_left _ _), ?_⟩
  intro N0 hN0 N hN he i Δ V hb s t hs hst ht
  have h1 := hT1 N0 ((le_max_left _ _).trans hN0) N hN he i Δ V hb s t hs hst ht
  have h2 := (abs_le.mp
    (hT2 N0 ((le_max_right _ _).trans hN0) N hN i Δ V hb s t hs hst ht)).2
  nlinarith

theorem wuImprovementAt_lower_cross_eventually (k : ℕ) (hk : 1 ≤ k)
    {δ s t ε : ℝ} (hδ : 0 < δ) (hδhi : δ ≤ 1 / 10)
    (hs : 2 ≤ s) (hst : s ≤ t) (ht : t ≤ 10) (hε : 0 < ε) :
    ∀ᶠ N0 : ℕ in atTop,
      wuImprovementAt false k δ t N0 +
        (∫ u in (s - 1)..(t - 1), wuImprovementAt true (k + 1) δ u N0 / u) - ε ≤
      wuImprovementAt false k δ s N0 := by
  have hδhalf : δ < 1 / 2 := by linarith
  obtain ⟨T, _, hT⟩ := reboxingRawPrimeSum_upper_integral k hδ hδhi hε
  filter_upwards [eventually_ge_atTop T,
    wuImprovementAt_eventually_attained false k hk hδ hδhalf (by linarith) ht,
    wuEffectiveCoefficient_integral_eventually true (k + 1) (by omega)
      hδ hδhalf hs hst ht] with N0 hN0 hatt hint
  have hmem : wuImprovementAt false k δ t N0 +
        (∫ u in (s - 1)..(t - 1), wuImprovementAt true (k + 1) δ u N0 / u) - ε ∈
      wuAdmissibleImprovements false k δ s N0 := by
    intro N hN hN4 he i Δ V hb
    have hraw := hT N0 hN0 N hN he i Δ V hb s t hs hst ht
    rw [hint] at hraw
    simp only [ite_true] at hraw
    have hbase := hatt.2 N hN hN4 he i Δ V hb
    have hbuch := wuBoxPhi_buchstab (convolutionWuWindows N Δ V)
      (fun d hd => (wu_buchstab_prime_window_bounds (by omega) hδ hδhalf
        hb hs hst ht hd).2.2.1.le) (by linarith : 0 < s) hst
    change wuBoxPhi N δ (convolutionWuWindows N Δ V) t =
      wuBoxPhi N δ (convolutionWuWindows N Δ V) s +
        reboxingRawPrimeSum true N δ s t (convolutionWuWindows N Δ V) at hbuch
    change (wuLowerCoefficient t + wuImprovementAt false k δ t N0) *
      boxTheta N ((N : ℝ) ^ (1 / 2 - δ)) (convolutionWuWindows N Δ V) ≤ _ at hbase
    change (wuLowerCoefficient s + _) *
      boxTheta N ((N : ℝ) ^ (1 / 2 - δ)) (convolutionWuWindows N Δ V) ≤ _
    nlinarith
  have hsub : wuAdmissibleImprovements false k δ s N0 ⊆
      wuEventualImprovements false k δ s := fun _ hh => ⟨N0, hh⟩
  exact le_csSup ((wuEventualImprovements_bddAbove false k hδ hδhalf
    (by linarith : 1 ≤ s) (hst.trans ht)).mono hsub) hmem

theorem wuImprovementAtInfinity_lower_cross (k : ℕ) (hk : 1 ≤ k)
    {δ s t : ℝ} (hδ : 0 < δ) (hδhi : δ ≤ 1 / 10)
    (hs : 2 ≤ s) (hst : s ≤ t) (ht : t ≤ 10) :
    wuImprovementAtInfinity false k δ t +
      (∫ u in (s - 1)..(t - 1), wuImprovementAtInfinity true (k + 1) δ u / u) ≤
    wuImprovementAtInfinity false k δ s := by
  have hδhalf : δ < 1 / 2 := by linarith
  have hsconv := wuImprovementAt_tendsto false k hk hδ hδhalf
    (show 1 ≤ s by linarith) (hst.trans ht)
  have htconv := wuImprovementAt_tendsto false k hk hδ hδhalf
    (show 1 ≤ t by linarith) ht
  have hiconv := wuImprovement_integral_threshold_limit true (k + 1) (by omega)
    hδ hδhalf (show 1 ≤ s - 1 by linarith)
    (show s - 1 ≤ t - 1 by linarith) (show t - 1 ≤ 10 by linarith)
  apply le_of_forall_pos_le_add
  intro ε hε
  have h := le_of_tendsto_of_tendsto ((htconv.add hiconv).sub_const ε) hsconv
    (wuImprovementAt_lower_cross_eventually k hk hδ hδhi hs hst ht hε)
  linarith

theorem wuImprovementLimit_lower_cross {δ s t : ℝ}
    (hδ : 0 < δ) (hδhi : δ ≤ 1 / 10)
    (hs : 2 ≤ s) (hst : s ≤ t) (ht : t ≤ 10) :
    wuImprovementLimit false δ t +
      (∫ u in (s - 1)..(t - 1), wuImprovementLimit true δ u / u) ≤
    wuImprovementLimit false δ s := by
  have hδhalf : δ < 1 / 2 := by linarith
  have hsconv := wuImprovementAtInfinity_tendsto false hδ hδhalf
    (show 1 ≤ s by linarith) (hst.trans ht)
  have htconv := wuImprovementAtInfinity_tendsto false hδ hδhalf
    (show 1 ≤ t by linarith) ht
  have hiconv := (wuImprovement_integral_depth_limit true hδ hδhalf
    (show 1 ≤ s - 1 by linarith) (show s - 1 ≤ t - 1 by linarith)
    (show t - 1 ≤ 10 by linarith)).comp (tendsto_add_atTop_nat 1)
  exact le_of_tendsto_of_tendsto (htconv.add hiconv) hsconv
    (Eventually.of_forall fun k =>
      wuImprovementAtInfinity_lower_cross (k + 1) (by omega) hδ hδhi hs hst ht)

theorem wuImprovementLimit_lower_antitone {δ : ℝ}
    (hδ : 0 < δ) (hδhi : δ ≤ 1 / 10) :
    AntitoneOn (wuImprovementLimit false δ) (Set.Icc 2 10) := by
  intro s hs t ht hst
  have hcross := wuImprovementLimit_lower_cross hδ hδhi hs.1 hst ht.2
  have hi : 0 ≤ ∫ u in (s - 1)..(t - 1), wuImprovementLimit true δ u / u := by
    apply intervalIntegral.integral_nonneg (by linarith)
    intro u hu
    have hu1 : 1 ≤ u := by linarith [hs.1, hu.1]
    exact div_nonneg (wuImprovementLimit_nonneg true hδ (by linarith : δ < 1 / 2)
      hu1 (by linarith [hu.2, ht.2])) (by linarith)
  linarith

end Wu2008DoubleSieve

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.FourthRowMotherBadPrime

namespace Wu2008DoubleSieve

open Finset

open scoped Classical

noncomputable def fourthRowMotherBadPrime (N d : ℕ) (a u : ℝ) : ℝ :=
  ∑ p ∈ (primeWindow N a u).filter (fun p => p ∣ d),
    (sourceSieveCount N (d * p) (d * N) a : ℝ)

theorem fourthRowMother_negative_split (N d : ℕ) (a u : ℝ) :
    fourthRowMotherSingle N d N a u =
      fourthRowMotherSingle N d (d * N) a u + fourthRowMotherBadPrime N d a u := by
  have h := primeWindow_modulus_sum_difference N d a u
    (fun p => (sourceSieveCount N (d * p) (d * N) a : ℝ))
  change fourthRowMotherSingle N d N a u -
    fourthRowMotherSingle N d (d * N) a u = fourthRowMotherBadPrime N d a u at h
  linarith

theorem fourthRowMother_bad_prime_mono (N d : ℕ) (a : ℝ) {u v : ℝ} (huv : u ≤ v) :
    fourthRowMotherBadPrime N d a u ≤ fourthRowMotherBadPrime N d a v := by
  apply sum_le_sum_of_subset_of_nonneg
  · intro p hp
    obtain ⟨hp, hpd⟩ := mem_filter.mp hp
    obtain ⟨hpp, hpN, hap, hpu⟩ := mem_primeWindow.mp hp
    exact mem_filter.mpr ⟨mem_primeWindow.mpr ⟨hpp, hpN, hap, hpu.trans_le huv⟩, hpd⟩
  · intro p _ _
    simp only [sourceSieveCount, Int.cast_natCast]
    positivity

theorem fourthRowMother_single_floor {N d p : ℕ} {a : ℝ}
    (hN : 4 ≤ N) (he : Even N) :
    (sourceSieveCarrier N (d * p) (d * N) a).card ≤ N / (d * p) := by
  calc
    _ ≤ ((range (N + 1)).filter fun m => m ≠ 0 ∧ d * p ∣ m).card := by
      apply card_le_card_of_injOn (fun ell => N - ell)
      · intro ell hell
        change N - ell ∈ _
        obtain ⟨hrange, hprime, hdiv, _⟩ := mem_filter.mp hell
        have hlt := omega3_prime_output_lt hN he hprime
          (Nat.le_of_lt_succ (mem_range.mp hrange))
        exact mem_filter.mpr ⟨mem_range.mpr (by omega), by omega, hdiv⟩
      · intro ell hell ell' hell' h
        dsimp at h
        have hle := mem_range.mp (mem_filter.mp hell).1
        have hle' := mem_range.mp (mem_filter.mp hell').1
        omega
    _ = _ := Nat.card_multiples' N (d * p)

theorem fourthRowMother_bad_prime_floor {N d : ℕ} (a u : ℝ)
    (hN : 4 ≤ N) (he : Even N) (hd : 0 < d) :
    fourthRowMotherBadPrime N d a u ≤
      ∑ p ∈ d.primeFactors, ((N / (d * p) : ℕ) : ℝ) := by
  calc
    _ ≤ ∑ p ∈ (primeWindow N a u).filter (fun p => p ∣ d),
        ((N / (d * p) : ℕ) : ℝ) := by
      apply sum_le_sum
      intro p _
      simpa only [sourceSieveCount, Int.cast_natCast, Nat.cast_le] using
        fourthRowMother_single_floor (d := d) (p := p) (a := a) hN he
    _ ≤ _ := by
      apply sum_le_sum_of_subset_of_nonneg
      · intro p hp
        obtain ⟨hp, hpd⟩ := mem_filter.mp hp
        exact Nat.mem_primeFactors.mpr ⟨(mem_primeWindow.mp hp).1, hpd, Nat.ne_of_gt hd⟩
      · intro p _ _
        exact Nat.cast_nonneg _

theorem fourthRowMother_error_power {N d : ℕ} {a c f η : ℝ}
    (hN : 4 ≤ N) (he : Even N) (hd : 0 < d) (hdN : d ≤ N)
    (hcf : c ≤ f) (hη : 0 < η)
    (hlarge : ∀ p ∈ d.primeFactors, (N : ℝ) ^ η ≤ (p : ℝ)) :
    2 * fourthRowMotherBadPrime N d a f + fourthRowMotherBadPrime N d a c ≤
      (3 / η) * (N : ℝ) / ((d : ℝ) * (N : ℝ) ^ η) := by
  have hm := fourthRowMother_bad_prime_mono N d a hcf
  have hf := (fourthRowMother_bad_prime_floor a f hN he hd).trans
    (omega3_bad_floor_sum_le (by omega) hd hdN hη hlarge)
  calc
    _ ≤ 3 * fourthRowMotherBadPrime N d a f := by linarith
    _ ≤ 3 * ((1 / η) * (N : ℝ) / ((d : ℝ) * (N : ℝ) ^ η)) := by linarith
    _ = _ := by ring

end Wu2008DoubleSieve

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.SecondFunctionalMotherSourceCutoffs

namespace Wu2008DoubleSieve

open Finset

open scoped Classical

theorem secondFunctionalMother_source_cutoff_antitone
    {i k N d : ℕ} {δ Δ u v : ℝ} {V : Fin i → ℝ}
    (hN : 2 ≤ N) (hδ : 0 < δ) (hδhi : δ < 1 / 2)
    (hb : wuSourceBox k δ N i Δ V)
    (hd : d ∈ boxConvolutionSupport (convolutionWuWindows N Δ V))
    (hu : 0 < u) (huv : u ≤ v) :
    wuLocalCutoff N δ d v ≤ wuLocalCutoff N δ d u := by
  have hg := wu_buchstab_prime_window_bounds (s := 2) (t := 2)
    hN hδ hδhi hb le_rfl le_rfl (by norm_num) hd
  exact Real.rpow_le_rpow_of_exponent_le hg.2.2.1.le
    (one_div_le_one_div_of_le hu huv)

theorem secondFunctionalMother_source_cutoffs
    (p : SecondFunctionalParameters) (hp : p.MotherAdmissible)
    {i k N d : ℕ} {δ Δ : ℝ} {V : Fin i → ℝ}
    (hN : 2 ≤ N) (hδ : 0 < δ) (hδhi : δ < 1 / 2)
    (hb : wuSourceBox k δ N i Δ V)
    (hd : d ∈ boxConvolutionSupport (convolutionWuWindows N Δ V)) :
    0 < d ∧ d ≤ N ∧
      wuLocalCutoff N δ d p.S ≤ wuLocalCutoff N δ d p.kappa1 ∧
      wuLocalCutoff N δ d p.kappa1 ≤ wuLocalCutoff N δ d p.kappa2 ∧
      wuLocalCutoff N δ d p.kappa2 ≤ wuLocalCutoff N δ d p.kappa3 ∧
      wuLocalCutoff N δ d p.kappa3 ≤ wuLocalCutoff N δ d p.s := by
  have hs : 0 < p.s := lt_of_lt_of_le zero_lt_one hp.one_le_s
  have h3 := hs.trans_le hp.s_le_kappa3
  have h2 := h3.trans hp.kappa3_lt_kappa2
  have h1 := h2.trans hp.kappa2_lt_kappa1
  have hg := wu_buchstab_prime_window_bounds (s := 2) (t := 2)
    hN hδ hδhi hb le_rfl le_rfl (by norm_num) hd
  exact ⟨hg.1, hg.2.1,
    secondFunctionalMother_source_cutoff_antitone hN hδ hδhi hb hd h1 hp.kappa1_le_S,
    secondFunctionalMother_source_cutoff_antitone hN hδ hδhi hb hd h2 hp.kappa2_lt_kappa1.le,
    secondFunctionalMother_source_cutoff_antitone hN hδ hδhi hb hd h3 hp.kappa3_lt_kappa2.le,
    secondFunctionalMother_source_cutoff_antitone hN hδ hδhi hb hd hs hp.s_le_kappa3⟩

end Wu2008DoubleSieve

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.SecondFunctionalMotherPayment

namespace Wu2008DoubleSieve

theorem secondFunctionalMother_three_error_power {N d : ℕ} {a c e f η : ℝ}
    (hN : 4 ≤ N) (he : Even N) (hd : 0 < d) (hdN : d ≤ N)
    (hce : c ≤ e) (hef : e ≤ f) (hη : 0 < η)
    (hlarge : ∀ q ∈ d.primeFactors, (N : ℝ) ^ η ≤ (q : ℝ)) :
    fourthRowMotherBadPrime N d a f + fourthRowMotherBadPrime N d a c +
        fourthRowMotherBadPrime N d a e ≤
      (3 / η) * (N : ℝ) / ((d : ℝ) * (N : ℝ) ^ η) := by
  have hc := fourthRowMother_bad_prime_mono N d a (hce.trans hef)
  have he' := fourthRowMother_bad_prime_mono N d a hef
  have h := fourthRowMother_error_power (a := a) (c := f) (f := f)
    hN he hd hdN le_rfl hη hlarge
  linarith

open Finset

open scoped Classical

noncomputable def secondFunctionalMotherError (p : SecondFunctionalParameters)
    {i : ℕ} (N : ℕ) (δ : ℝ) (W : Fin i → Finset ℕ) : ℝ :=
  ∑ d ∈ boxConvolutionSupport W, (convolutionCoeff W d : ℝ) *
    (fourthRowMotherBadPrime N d (wuLocalCutoff N δ d p.S) (wuLocalCutoff N δ d p.s) +
      fourthRowMotherBadPrime N d (wuLocalCutoff N δ d p.S) (wuLocalCutoff N δ d p.kappa2) +
      fourthRowMotherBadPrime N d (wuLocalCutoff N δ d p.S) (wuLocalCutoff N δ d p.kappa3))

theorem secondFunctionalMother_error_relative
    (k : ℕ) (p : SecondFunctionalParameters) (hp : p.MotherAdmissible) {δ ε : ℝ}
    (hδ : 0 < δ) (hδhi : δ < 1 / 2) (hε : 0 < ε) :
    ∃ T : ℕ, 4 ≤ T ∧ ∀ N : ℕ, T ≤ N → Even N →
      ∀ (i : ℕ) (Δ : ℝ) (V : Fin i → ℝ), wuSourceBox k δ N i Δ V →
        secondFunctionalMotherError p N δ (convolutionWuWindows N Δ V) ≤
          ε * boxTheta N ((N : ℝ) ^ (1 / 2 - δ)) (convolutionWuWindows N Δ V) := by
  let η : ℝ := wuLocalExponent k δ / 10
  have hη : 0 < η := div_pos (wuLocalExponent_pos k hδ hδhi) (by norm_num)
  obtain ⟨T₀, hT₀4, hT₀⟩ := omega3_source_window_lower k hδ hδhi
  obtain ⟨T₁, hT₁4, hT₁⟩ := omega3_power_mass_relative k hδ hδhi hε
    (show 0 < 3 / η by positivity) hη
  refine ⟨max T₀ T₁, hT₀4.trans (le_max_left _ _), ?_⟩
  intro N hN he i Δ V hb
  have hN4 : 4 ≤ N := hT₀4.trans ((le_max_left _ _).trans hN)
  have hw := hT₀ N ((le_max_left _ _).trans hN) i Δ V hb
  have hfinite :
      secondFunctionalMotherError p N δ (convolutionWuWindows N Δ V) ≤
        ((3 / η) * ((N : ℝ) / (N : ℝ) ^ η)) *
          boxConvolutionReciprocalMass (convolutionWuWindows N Δ V) := by
    unfold secondFunctionalMotherError boxConvolutionReciprocalMass
    rw [mul_sum]
    apply sum_le_sum
    intro d hd
    obtain ⟨hd0, hdN, _, _, hce, hef⟩ := secondFunctionalMother_source_cutoffs p hp
      (by omega : 2 ≤ N) hδ hδhi hb hd
    have hlarge : ∀ q ∈ d.primeFactors, (N : ℝ) ^ η ≤ (q : ℝ) := by
      intro q hq
      obtain ⟨hqp, hqd, _⟩ := Nat.mem_primeFactors.mp hq
      exact omega3_support_prime_lower (convolutionWuWindows N Δ V)
        (fun j r hr => ⟨(hw j r hr).1, (hw j r hr).2.2⟩) hd hqp hqd
    have h := mul_le_mul_of_nonneg_left
      (secondFunctionalMother_three_error_power (a := wuLocalCutoff N δ d p.S)
        hN4 he hd0 hdN hce hef hη hlarge)
      (Nat.cast_nonneg (convolutionCoeff (convolutionWuWindows N Δ V) d) : (0 : ℝ) ≤ _)
    convert h using 1
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring
  exact hfinite.trans (hT₁ N ((le_max_right _ _).trans hN) i Δ V hb)

end Wu2008DoubleSieve

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.PositiveGainEnvelope

namespace Wu2008DoubleSieve

open Real Set LiLiuPrereqBuchstab

open scoped Interval

theorem positiveGain_kernel_le {φ t a b c : ℝ} (hφ : 2 ≤ φ)
    (ht : 0 < t) (ha : a ∈ Icc (1 / 10) (1 / 2))
    (hb : b ∈ Icc (1 / 10) (1 / 2)) (hc : c ∈ Icc (1 / 10) (1 / 2))
    (hat : 1 / t ≤ a) (hbt : 1 / t ≤ b) (hct : 1 / t ≤ c) :
    omega3XIntegralKernel φ a b c ≤ t ^ 4 := by
  have ha0 : 0 < a := by linarith [ha.1]
  have hb0 : 0 < b := by linarith [hb.1]
  have hc0 : 0 < c := by linarith [hc.1]
  have ht' : 0 ≤ 1 / t := (one_div_pos.mpr ht).le
  have hden : (1 / t) * (1 / t) ^ 2 * (1 / t) ≤ a * b ^ 2 * c :=
    mul_le_mul (mul_le_mul hat (pow_le_pow_left₀ ht' hbt 2) (sq_nonneg _) ha0.le)
      hct ht' (mul_nonneg ha0.le (sq_nonneg _))
  have hden' : 1 ≤ t ^ 4 * (a * b ^ 2 * c) := by
    have hh := mul_le_mul_of_nonneg_left hden (by positivity : 0 ≤ t ^ 4)
    have he : t ^ 4 * ((1 / t) * (1 / t) ^ 2 * (1 / t)) = 1 := by
      field_simp
    rwa [he] at hh
  unfold omega3XIntegralKernel
  apply (div_le_iff₀ (by positivity : 0 < a * b ^ 2 * c)).mpr
  exact (buchstab_le_one (omega3X_argument_bounds hφ ha hb hc).2.2).trans hden'

private theorem wu689_positiveGain_integral_linear (l h : ℝ) :
    (∫ x in l..h, h - x) = (h - l) ^ 2 / 2 := by
  have hd (x : ℝ) : HasDerivAt (fun x : ℝ => -(h-x)^2 / 2) (h-x) x := by
    convert ((((hasDerivAt_const x h).sub (hasDerivAt_id x)).pow 2).neg.div_const 2) using 1 <;> norm_num
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x (_ : x ∈ uIcc l h) => hd x)
    ((continuous_const.sub continuous_id).intervalIntegrable l h)
  convert hi using 1
  simp
  ring

private theorem wu689_positiveGain_integral_square (l h : ℝ) :
    (∫ x in l..h, (h - x)^2) = (h - l) ^ 3 / 3 := by
  have hd (x : ℝ) : HasDerivAt (fun x : ℝ => -(h-x)^3 / 3) ((h-x)^2) x := by
    convert ((((hasDerivAt_const x h).sub (hasDerivAt_id x)).pow 3).neg.div_const 3) using 1 <;> norm_num
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x (_ : x ∈ uIcc l h) => hd x)
    (((continuous_const.sub continuous_id).pow 2).intervalIntegrable l h)
  convert hi using 1
  simp
  ring

theorem positiveGain_integral_le_simplex {s t φ : ℝ}
    (hs : 2 ≤ s) (hst : s ≤ t) (ht : t ≤ 10) (hφ : 2 ≤ φ) :
    omega3XIntegral s t φ ≤ t ^ 4 * (1 / s - 1 / t)^3 / 6 := by
  have hs0 : 0 < s := by linarith
  have ht0 : 0 < t := by linarith
  let l := 1 / t
  let h := 1 / s
  have hl : 1 / 10 ≤ l := one_div_le_one_div_of_le ht0 ht
  have hh : h ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hs
  have hlh : l ≤ h := one_div_le_one_div_of_le hs0 hst
  have hinner (a : ℝ) (ha : a ∈ Icc l h) (b : ℝ) (hb : b ∈ Icc a h) :
      (∫ c in b..h, omega3XIntegralKernel φ a b c) ≤ (h-b) * t^4 := by
    calc
      _ ≤ ∫ _c in b..h, t^4 := by
        apply intervalIntegral.integral_mono_on hb.2
          (omega3XIntegralKernel_intervalIntegrable (hl.trans ha.1)
            ((hl.trans ha.1).trans hb.1) hb.2)
          (continuous_const.intervalIntegrable _ _)
        intro c hc
        exact positiveGain_kernel_le hφ ht0
          ⟨hl.trans ha.1, ha.2.trans hh⟩
          ⟨(hl.trans ha.1).trans hb.1, hb.2.trans hh⟩
          ⟨((hl.trans ha.1).trans hb.1).trans hc.1, hc.2.trans hh⟩
          ha.1 (ha.1.trans hb.1) ((ha.1.trans hb.1).trans hc.1)
      _ = _ := by simp
  have hmiddle (a : ℝ) (ha : a ∈ Icc l h) :
      (∫ b in a..h, ∫ c in b..h, omega3XIntegralKernel φ a b c) ≤
        (h-a)^2 / 2 * t^4 := by
    calc
      _ ≤ ∫ b in a..h, (h-b)*t^4 :=
        intervalIntegral.integral_mono_on ha.2
          (omega3XIntegral_inner_intervalIntegrable (hl.trans ha.1) ha.2)
          ((by fun_prop : Continuous (fun b : ℝ => (h-b)*t^4)).intervalIntegrable _ _)
          (hinner a ha)
      _ = _ := by rw [intervalIntegral.integral_mul_const, wu689_positiveGain_integral_linear]
  change (∫ a in l..h, ∫ b in a..h, ∫ c in b..h,
    omega3XIntegralKernel φ a b c) ≤ t^4*(h-l)^3/6
  calc
    _ ≤ ∫ a in l..h, (h-a)^2/2*t^4 :=
      intervalIntegral.integral_mono_on hlh
        (omega3XIntegral_middle_intervalIntegrable hl hlh)
        ((by fun_prop : Continuous (fun a : ℝ => (h-a)^2/2*t^4)).intervalIntegrable _ _)
        hmiddle
    _ = (∫ a in l..h, (h-a)^2) * (t^4/2) := by
      rw [← intervalIntegral.integral_mul_const]
      apply intervalIntegral.integral_congr
      intro a _
      ring
    _ = _ := by rw [wu689_positiveGain_integral_square]; ring

theorem positiveGain_envelope_le_simplex {s t : ℝ}
    (hs : 2 ≤ s) (hst : s ≤ t) (ht : t ≤ 10) :
    omega3XIntegralEnvelope s t ≤ t^4*(1/s-1/t)^3/6 := by
  apply csSup_le
  · exact ⟨omega3XIntegral s t 2, mem_image_of_mem _ (show (2 : ℝ) ∈ Ici 2 by simp)⟩
  · rintro y ⟨φ, hφ, rfl⟩
    exact positiveGain_integral_le_simplex hs hst ht hφ

end Wu2008DoubleSieve

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.PositiveGainSeed

namespace Wu2008DoubleSieve

open Real Set MeasureTheory

open scoped Interval

private theorem wu690_positiveGain_loss_le :
    (∫ v in (2 : ℝ)..(21/10), log (v-1)/v) ≤ 1/400 := by
  have hc : ContinuousOn (fun v : ℝ => log (v-1)/v) (Icc 2 (21/10)) := by
    apply ContinuousOn.div
    · apply ContinuousOn.log (by fun_prop)
      intro v hv
      linarith [hv.1]
    · fun_prop
    · intro v hv
      linarith [hv.1]
  calc
    _ ≤ ∫ v in (2 : ℝ)..(21/10), (v-2)/2 := by
      apply intervalIntegral.integral_mono_on (by norm_num)
        (hc.intervalIntegrable_of_Icc (by norm_num))
        ((by fun_prop : Continuous (fun v : ℝ => (v-2)/2)).intervalIntegrable _ _)
      intro v hv
      have hp : 0 < v := by linarith [hv.1]
      exact (div_le_div_of_nonneg_right
        (show log (v-1) ≤ v-2 by
          have := log_le_sub_one_of_pos (show 0 < v-1 by linarith [hv.1])
          linarith) hp.le).trans
        (div_le_div_of_nonneg_left (by linarith [hv.1]) (by norm_num) hv.1)
    _ = _ := by
      rw [intervalIntegral.integral_div,
        intervalIntegral.integral_sub (f := fun v : ℝ => v) (g := fun _ : ℝ => (2 : ℝ))
          (continuous_id.intervalIntegrable _ _)
          (continuous_const.intervalIntegrable _ _)]
      norm_num [integral_id]

private theorem wu690_positiveGain_log_minorant {u : ℝ} (hu : u ∈ Icc (19/29 : ℝ) (21/31)) :
    (841/209 : ℝ)*((31/10)*u-2) ≤ log ((31/10)*u-1)/(u*(1-u)) := by
  let z := (31/10 : ℝ)*u-1
  have hz1 : 1 ≤ z := by dsimp [z]; linarith [hu.1]
  have hzhi : z ≤ 11/10 := by dsimp [z]; linarith [hu.2]
  have hz0 : 0 < z := by linarith
  have hlog : (10/11 : ℝ)*(z-1) ≤ log z := by
    have hh := one_sub_inv_le_log_of_pos hz0
    have he : 1-z⁻¹ = (z-1)/z := by field_simp
    rw [he] at hh
    apply le_trans ?_ hh
    apply (le_div_iff₀ hz0).mpr
    nlinarith [mul_nonneg (sub_nonneg.mpr hz1) (sub_nonneg.mpr hzhi)]
  have hd0 : 0 < u*(1-u) := by
    apply mul_pos <;> linarith [hu.1, hu.2]
  have hd : u*(1-u) ≤ 190/841 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hu.1)
      (show 0 ≤ u+19/29-1 by linarith [hu.1])]
  apply (le_div_iff₀ hd0).mpr
  calc
    _ ≤ ((841/209 : ℝ)*((31/10)*u-2))*(190/841) :=
      mul_le_mul_of_nonneg_left hd (by dsimp [z] at hz1; nlinarith)
    _ = (10/11 : ℝ)*(z-1) := by dsimp [z]; ring
    _ ≤ _ := hlog

private theorem wu690_positiveGain_gain_ge :
    (1/341 : ℝ) ≤ (1/2)*(∫ u in (19/29 : ℝ)..(21/31),
      log ((31/10)*u-1)/(u*(1-u))) := by
  have hc : ContinuousOn (fun u : ℝ => log ((31/10)*u-1)/(u*(1-u)))
      (Icc (19/29) (21/31)) := by
    have harg : Continuous (fun u : ℝ => (31/10)*u-1) :=
      (continuous_const.mul continuous_id).sub continuous_const
    have hlog : ContinuousOn (fun u : ℝ => log ((31/10)*u-1)) (Icc (19/29) (21/31)) :=
      harg.continuousOn.log (fun u hu => ne_of_gt (by linarith [hu.1]))
    have hden : Continuous (fun u : ℝ => u*(1-u)) :=
      continuous_id.mul (continuous_const.sub continuous_id)
    exact hlog.div hden.continuousOn (fun u hu =>
      (mul_pos (by linarith [hu.1]) (by linarith [hu.2])).ne')
  have hi := intervalIntegral.integral_mono_on (μ := volume) (by norm_num : (19/29 : ℝ) ≤ 21/31)
    ((by fun_prop : Continuous (fun u : ℝ => (841/209)*((31/10)*u-2))).intervalIntegrable _ _)
    (hc.intervalIntegrable_of_Icc (by norm_num)) (fun _ hu => wu690_positiveGain_log_minorant hu)
  have he : (∫ u in (19/29 : ℝ)..(21/31), (841/209)*((31/10)*u-2)) = 2/341 := by
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_sub (f := fun u : ℝ => (31/10)*u)
        (g := fun _ : ℝ => (2 : ℝ))
        ((continuous_const.mul continuous_id).intervalIntegrable _ _)
        (continuous_const.intervalIntegrable _ _), intervalIntegral.integral_const_mul]
    norm_num [integral_id]
  rw [he] at hi
  linarith

theorem positiveGain_explicit_seed {δ : ℝ} (hδ : δ ≤ 1/10) :
    (1/5000 : ℝ) ≤
      -(∫ v in (2 : ℝ)..(21/10), log (v-1)/v) +
      (1/2)*(∫ u in (19/29 : ℝ)..(21/31), log ((31/10)*u-1)/(u*(1-u))) -
      omega3XIntegralEnvelope (29/10) (31/10)/(1-2*δ) := by
  have hi := positiveGain_envelope_le_simplex
    (by norm_num : (2 : ℝ) ≤ 29/10) (by norm_num : (29/10 : ℝ) ≤ 31/10)
    (by norm_num : (31/10 : ℝ) ≤ 10)
  norm_num at hi
  have hd : 0 < 1-2*δ := by linarith
  have hp : omega3XIntegralEnvelope (29/10) (31/10)/(1-2*δ) ≤ 31/146334 := by
    apply (div_le_iff₀ hd).mpr
    linarith
  linarith [wu690_positiveGain_loss_le, wu690_positiveGain_gain_ge]

end Wu2008DoubleSieve

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.SecondFunctionalMotherCarriers

namespace Wu2008DoubleSieve

open Finset

open scoped Classical

noncomputable def secondFunctionalMotherColour (b c e : ℝ) (p : ℕ) : ℕ :=
  if (p : ℝ) < b then 0 else if (p : ℝ) < c then 1
  else if (p : ℝ) < e then 2 else 3

theorem secondFunctionalMother_colour_monotone (b c e : ℝ) :
    Monotone (secondFunctionalMotherColour b c e) := by
  intro p q hpq
  have hpq' : (p : ℝ) ≤ q := by exact_mod_cast hpq
  unfold secondFunctionalMotherColour
  split_ifs <;> first | omega | linarith

theorem secondFunctionalMother_colour_le_three (b c e : ℝ) (p : ℕ) :
    secondFunctionalMotherColour b c e p ≤ 3 := by
  unfold secondFunctionalMotherColour
  split_ifs <;> omega

noncomputable def secondFunctionalMotherTuples (P : Finset ℕ) : ℕ → Finset (List ℕ)
  | 0 => {[]}
  | r+1 => P.biUnion fun p =>
      (secondFunctionalMotherTuples (P.filter fun q => p < q) r).image (List.cons p)

theorem secondFunctionalMother_tuple_mem (P : Finset ℕ) (r : ℕ) (l : List ℕ) :
    l ∈ secondFunctionalMotherTuples P r ↔
      l.length = r ∧ l.Pairwise (· < ·) ∧ ∀ p ∈ l, p ∈ P := by
  induction r generalizing P l with
  | zero => cases l <;> simp [secondFunctionalMotherTuples]
  | succ r ih =>
      cases l with
      | nil => simp [secondFunctionalMotherTuples]
      | cons p l =>
          simp only [secondFunctionalMotherTuples, mem_biUnion, mem_image,
            List.cons.injEq, existsAndEq, ih, List.length_cons,
            Nat.add_right_cancel_iff, List.pairwise_cons, List.mem_cons,
            forall_eq_or_imp, mem_filter, forall_and]
          tauto

noncomputable abbrev secondFunctionalMotherPrefixCarrier := fourthRowMotherPrefixCarrier

noncomputable def secondFunctionalMotherPrefixTerm (N d M : ℕ)
    (a b c e f : ℝ) (cs : List ℕ) : ℝ :=
  ∑ l ∈ secondFunctionalMotherTuples (primeWindow M a f) cs.length,
    if l.map (secondFunctionalMotherColour b c e) = cs then
      ((secondFunctionalMotherPrefixCarrier N d l).card : ℝ) else 0

noncomputable def secondFunctionalMotherGamma (N d M : ℕ) (a b c e f : ℝ) : ℕ → ℝ
  | 1 => 4 * (sourceSieveCount N d (d*N) a : ℝ) +
      (sourceSieveCount N d (d*N) b : ℝ)
  | 2 => fourthRowMotherSingle N d M a f
  | 3 => fourthRowMotherSingle N d M a c
  | 4 => fourthRowMotherSingle N d M a e
  | 5 => fourthRowMotherPair N d M a c a c
  | 6 => fourthRowMotherPair N d M a b c e
  | i => ((secondFunctionalMotherGammaWords i).map
      (secondFunctionalMotherPrefixTerm N d M a b c e f)).sum

noncomputable def secondFunctionalMotherLocal (N d M : ℕ) (a b c e f : ℝ) : ℝ :=
  secondFunctionalMotherGamma N d M a b c e f 1 -
    secondFunctionalMotherGamma N d M a b c e f 2 -
    secondFunctionalMotherGamma N d M a b c e f 3 -
    secondFunctionalMotherGamma N d M a b c e f 4 +
    ∑ i ∈ Finset.Icc 5 21, secondFunctionalMotherGamma N d M a b c e f i

end Wu2008DoubleSieve

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.SecondFunctionalMotherLabels

namespace Wu2008DoubleSieve

open Finset

open scoped Classical

def secondFunctionalMotherPrefixIndices : List ℕ :=
  [7,8,9,10,11,12,13,14,15,16,17,18,19,20,21]

noncomputable def secondFunctionalMotherGammaLabels (s : Finset ℕ) (χ : ℕ → ℕ) (i : ℕ) : ℕ :=
  ((secondFunctionalMotherGammaWords i).map fun cs => (fourthRowMotherColoured s χ cs).card).sum

theorem secondFunctionalMother_gamma_labels (s : Finset ℕ) (χ : ℕ → ℕ)
    (hχ : Monotone χ) (hcap : ∀ p ∈ s, χ p ≤ 3) (i : ℕ) :
    secondFunctionalMotherGammaLabels s χ i =
      secondFunctionalMotherGammaBand (fourthRowMotherColourCount s χ 0)
        (fourthRowMotherColourCount s χ 1) (fourthRowMotherColourCount s χ 2)
        (fourthRowMotherColourCount s χ 3) i := by
  simp only [secondFunctionalMotherGammaLabels, secondFunctionalMotherGammaBand,
    secondFunctionalMother_coloured_card s χ hχ hcap]

theorem secondFunctionalMother_mid_band_card (s : Finset ℕ) (χ : ℕ → ℕ) :
    (s.filter fun p => χ p ≤ 2).card = fourthRowMotherColourCount s χ 0 +
      fourthRowMotherColourCount s χ 1 + fourthRowMotherColourCount s χ 2 := by
  have he : (s.filter fun p => χ p ≤ 2) =
      (s.filter fun p => χ p ≤ 1) ∪ (s.filter fun p => χ p = 2) := by
    ext p
    simp only [mem_filter, mem_union]
    have he : χ p ≤ 2 ↔ χ p ≤ 1 ∨ χ p = 2 := by omega
    tauto
  rw [he, card_union_of_disjoint, fourthRowMother_low_band_card]
  · rfl
  · simp only [disjoint_left, mem_filter]
    omega

noncomputable def secondFunctionalMotherLabelWeight (s : Finset ℕ) (χ : ℕ → ℕ) : ℝ :=
  4 + (if (s.filter fun p => χ p = 0) = ∅ then 1 else 0) - (s.card : ℝ) -
    ((s.filter fun p => χ p ≤ 1).card : ℝ) - ((s.filter fun p => χ p ≤ 2).card : ℝ) +
    ((fourthRowMotherLowPairs s χ).card : ℝ) + ((fourthRowMotherCrossPairs s χ).card : ℝ) +
    (secondFunctionalMotherPrefixIndices.map fun i =>
      (secondFunctionalMotherGammaLabels s χ i : ℝ)).sum

theorem secondFunctionalMother_label_weight_eq (s : Finset ℕ) (χ : ℕ → ℕ)
    (hχ : Monotone χ) (hcap : ∀ p ∈ s, χ p ≤ 3) :
    secondFunctionalMotherLabelWeight s χ =
      secondFunctionalMotherScalar (fourthRowMotherColourCount s χ 0)
        (fourthRowMotherColourCount s χ 1) (fourthRowMotherColourCount s χ 2)
        (fourthRowMotherColourCount s χ 3) := by
  have hc := secondFunctionalMother_colour_count_sum s χ hcap
  have he : (s.filter fun p => χ p = 0) = ∅ ↔ fourthRowMotherColourCount s χ 0 = 0 :=
    card_eq_zero.symm
  simp only [secondFunctionalMotherLabelWeight, he, ← hc, fourthRowMother_low_band_card,
    secondFunctionalMother_mid_band_card, fourthRowMother_low_pairs_card,
    fourthRowMother_cross_pairs_card, secondFunctionalMother_gamma_labels s χ hχ hcap,
    secondFunctionalMotherPrefixIndices, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil,
    secondFunctionalMother_gamma7_formula,
    secondFunctionalMother_gamma8_formula,
    secondFunctionalMother_gamma9_formula,
    secondFunctionalMother_gamma10_formula,
    secondFunctionalMother_gamma11_formula,
    secondFunctionalMother_gamma12_formula,
    secondFunctionalMother_gamma13_formula,
    secondFunctionalMother_gamma14_formula,
    secondFunctionalMother_gamma15_formula,
    secondFunctionalMother_gamma16_formula,
    secondFunctionalMother_gamma17_formula,
    secondFunctionalMother_gamma18_formula,
    secondFunctionalMother_gamma19_formula,
    secondFunctionalMother_gamma20_formula,
    secondFunctionalMother_gamma21_formula,
    secondFunctionalMotherScalar, Nat.cast_add, Nat.cast_mul, Nat.cast_ite, Nat.cast_zero]
  ring

theorem secondFunctionalMother_label_weight (s : Finset ℕ) (χ : ℕ → ℕ)
    (hχ : Monotone χ) (hcap : ∀ p ∈ s, χ p ≤ 3) :
    (if s = ∅ then (5 : ℝ) else 0) ≤ secondFunctionalMotherLabelWeight s χ := by
  rw [secondFunctionalMother_label_weight_eq s χ hχ hcap]
  have hc := secondFunctionalMother_colour_count_sum s χ hcap
  have he : s = ∅ ↔ fourthRowMotherColourCount s χ 0 + fourthRowMotherColourCount s χ 1 +
      fourthRowMotherColourCount s χ 2 + fourthRowMotherColourCount s χ 3 = 0 := by
    rw [hc, card_eq_zero]
  simpa only [he] using secondFunctionalMother_scalar
    (fourthRowMotherColourCount s χ 0) (fourthRowMotherColourCount s χ 1)
    (fourthRowMotherColourCount s χ 2) (fourthRowMotherColourCount s χ 3)

end Wu2008DoubleSieve

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.FourthRowClassicalCoefficientTriangle

namespace Wu2008DoubleSieve

open Set MeasureTheory Real

open scoped Interval

noncomputable def fourthRowClassicalL (x : ℝ) : ℝ :=
  ∫ v in (2 : ℝ)..(x - 1), log (v - 1) / v

noncomputable def fourthRowClassicalJ (x y : ℝ) : ℝ :=
  ∫ u in (1 - 1 / x)..(1 - 1 / y), log (y * u - 1) / (u * (1 - u))

noncomputable def fourthRowClassicalTriangle (A B : ℝ) : ℝ :=
  ∫ t in (1 / A)..(1 / B), ∫ u in t..(1 / B), gamma5MassKernel t u

theorem fourthRowClassical_kernel_continuous {a b : ℝ}
    (ha : 0 < a) (hb : b < 1 / 2) :
    ContinuousOn (Function.uncurry gamma5MassKernel) (Icc a b ×ˢ Icc a b) := by
  apply continuousOn_const.div
    ((continuous_fst.continuousOn.mul continuous_snd.continuousOn).mul
      ((continuousOn_const.sub continuous_fst.continuousOn).sub continuous_snd.continuousOn))
  intro p hp
  exact mul_ne_zero (mul_ne_zero (ne_of_gt (ha.trans_le hp.1.1))
    (ne_of_gt (ha.trans_le hp.2.1))) (ne_of_gt (show 0 < 1 - p.1 - p.2 by linarith [hp.1.2, hp.2.2]))

theorem fourthRowClassical_triangle_fubini {a b : ℝ}
    (ha : 0 < a) (hab : a ≤ b) (hb : b < 1 / 2) :
    IntervalIntegrable (fun t => ∫ u in t..b, gamma5MassKernel t u) volume a b ∧
    IntervalIntegrable (fun u => ∫ t in a..u, gamma5MassKernel t u) volume a b ∧
    (∫ t in a..b, ∫ u in t..b, gamma5MassKernel t u) =
      ∫ u in a..b, ∫ t in a..u, gamma5MassKernel t u := by
  have h := firstFeedback_triangle (a := a) (c := b) (d := 0)
    (f := fun _ => 1) (k := gamma5MassKernel) (by simpa using hab)
    (intervalIntegrable_const)
    (by simpa using fourthRowClassical_kernel_continuous ha hb)
  have hs (u t : ℝ) : gamma5MassKernel u t = gamma5MassKernel t u := by
    unfold gamma5MassKernel
    congr 1
    ring
  simpa only [add_zero, sub_zero, one_mul, hs] using h

theorem fourthRowClassical_inner_log {a u : ℝ}
    (ha : 0 < a) (hau : a ≤ u) (hu : u < 1 / 2) :
    (∫ t in a..u, gamma5MassKernel t u) =
      (log ((1 - u - a) / a) - log (1 / u - 2)) / (u * (1 - u)) := by
  have hu0 : 0 < u := ha.trans_le hau
  have hc : 0 < 1 - u := by linarith
  have hd : 0 < 1 - u - u := by linarith
  have he : 0 < 1 - u - a := by linarith
  have hpos : 0 < 1 / u - 2 := by
    apply (sub_pos.mpr ((lt_div_iff₀ hu0).mpr (by linarith)))
  calc
    _ = (∫ t in a..u, firstFeedbackWeightedKernel (1 - u) t) / (u * (1 - u)) := by
      rw [← intervalIntegral.integral_div]
      apply intervalIntegral.integral_congr
      intro t ht
      simp only [uIcc_of_le hau, mem_Icc] at ht
      have ht0 : t ≠ 0 := ne_of_gt (ha.trans_le ht.1)
      have hdt : 1 - u - t ≠ 0 := ne_of_gt (by linarith [ht.2])
      dsimp [gamma5MassKernel, firstFeedbackWeightedKernel]
      have hswap : 1 - t - u = 1 - u - t := by ring
      rw [hswap]
      field_simp [ht0, hdt, hu0.ne', hc.ne']
    _ = log (u * (1 - u - a) / (a * (1 - u - u))) / (u * (1 - u)) := by
      rw [firstFeedbackWeightedKernel_integral ha hau (by linarith)]
    _ = _ := by
      congr 1
      rw [← log_div (ne_of_gt (div_pos he ha)) hpos.ne']
      congr 1
      have hd' : 1 - u * 2 ≠ 0 := by linarith
      field_simp [ha.ne', hu0.ne', hd.ne', hd']
      ring

end Wu2008DoubleSieve

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.FourthRowClassicalCoefficientLog

namespace Wu2008DoubleSieve

open Set MeasureTheory Real

open scoped Interval

theorem fourthRowClassical_log_continuous :
    ContinuousOn (fun v : ℝ => log (v - 1) / v) (Ioi 1) := by
  apply ((continuousOn_id.sub continuousOn_const).log (fun v hv => by
    exact ne_of_gt (sub_pos.mpr hv))).div continuousOn_id
  intro v hv
  exact ne_of_gt (lt_trans zero_lt_one (show 1 < v from hv))

theorem fourthRowClassical_L_integrable {x : ℝ} (hx : 2 < x) :
    IntervalIntegrable (fun v : ℝ => log (v - 1) / v) volume 2 (x - 1) := by
  apply (fourthRowClassical_log_continuous.mono _).intervalIntegrable
  intro v hv
  exact lt_of_lt_of_le (lt_min (by norm_num) (by linarith : (1 : ℝ) < x - 1)) hv.1

theorem fourthRowClassical_L_sub {A B : ℝ} (hA : 2 < A) (hB : 2 < B) :
    fourthRowClassicalL A - fourthRowClassicalL B =
      ∫ v in (B - 1)..(A - 1), log (v - 1) / v := by
  exact intervalIntegral.integral_interval_sub_left
    (fourthRowClassical_L_integrable hA) (fourthRowClassical_L_integrable hB)

theorem fourthRowClassical_reciprocal {a b : ℝ}
    (ha : 0 < a) (hab : a ≤ b) (hb : b < 1 / 2) :
    (∫ u in a..b, log (1 / u - 2) / (u * (1 - u))) =
      ∫ v in (1 / b - 1)..(1 / a - 1), log (v - 1) / v := by
  have hp (u : ℝ) (hu : u ∈ uIcc a b) : 0 < u ∧ u < 1 / 2 := by
    rw [uIcc_of_le hab] at hu
    exact ⟨ha.trans_le hu.1, hu.2.trans_lt hb⟩
  have hd (u : ℝ) (hu : u ∈ uIcc a b) :
      HasDerivAt (fun x : ℝ => 1 / x - 1) (-(1 / u ^ 2)) u := by
    simpa only [one_div, neg_div, one_mul, Pi.inv_apply, id_eq] using
      ((hasDerivAt_id u).inv (hp u hu).1.ne').sub_const 1
  have hc : ContinuousOn (fun u : ℝ => -(1 / u ^ 2)) (uIcc a b) := by
    apply (continuousOn_const.div (continuousOn_id.pow 2) _).neg
    intro u hu
    exact pow_ne_zero _ (hp u hu).1.ne'
  have hg : ContinuousOn (fun v : ℝ => log (v - 1) / v)
      ((fun x : ℝ => 1 / x - 1) '' uIcc a b) := by
    apply fourthRowClassical_log_continuous.mono
    rintro _ ⟨u, hu, rfl⟩
    change 1 < 1 / u - 1
    have hh := (lt_div_iff₀ (hp u hu).1).mpr (show 2 * u < 1 by linarith [(hp u hu).2])
    linarith
  have hs := intervalIntegral.integral_comp_mul_deriv' hd hc hg
  have he : (∫ u in a..b,
      ((fun v : ℝ => log (v - 1) / v) ∘ (fun x => 1 / x - 1)) u * -(1 / u ^ 2)) =
      -(∫ u in a..b, log (1 / u - 2) / (u * (1 - u))) := by
    rw [← intervalIntegral.integral_neg]
    apply intervalIntegral.integral_congr
    intro u hu
    dsimp
    rw [show 1 / u - 1 - 1 = 1 / u - 2 by ring]
    have hu0 := (hp u hu).1.ne'
    have hu1 : 1 - u ≠ 0 := by linarith [(hp u hu).2]
    field_simp [hu0, hu1]
  rw [he, intervalIntegral.integral_symm (a := 1 / b - 1) (b := 1 / a - 1)] at hs
  exact neg_injective hs

theorem fourthRowClassical_log_parts_integrable {a b : ℝ}
    (ha : 0 < a) (hab : a ≤ b) (hb : b < 1 / 2) :
    IntervalIntegrable (fun u : ℝ => log ((1 - u - a) / a) / (u * (1 - u))) volume a b ∧
    IntervalIntegrable (fun u : ℝ => log (1 / u - 2) / (u * (1 - u))) volume a b := by
  have hp (u : ℝ) (hu : u ∈ uIcc a b) : 0 < u ∧ u < 1 / 2 := by
    rw [uIcc_of_le hab] at hu
    exact ⟨ha.trans_le hu.1, hu.2.trans_lt hb⟩
  have hw : ContinuousOn (fun u : ℝ => u * (1 - u)) (uIcc a b) := by fun_prop
  have hn (u : ℝ) (hu : u ∈ uIcc a b) : u * (1 - u) ≠ 0 :=
    mul_ne_zero (hp u hu).1.ne' (ne_of_gt (by linarith [(hp u hu).2]))
  constructor
  · apply ContinuousOn.intervalIntegrable
    apply ContinuousOn.div _ hw hn
    apply ContinuousOn.log
      (((continuousOn_const.sub continuousOn_id).sub continuousOn_const).div_const a)
    intro u hu
    apply ne_of_gt
    apply div_pos _ ha
    change 0 < 1 - u - a
    have hu' := hp u hu
    linarith
  · apply ContinuousOn.intervalIntegrable
    apply ContinuousOn.div _ hw hn
    apply ContinuousOn.log
      ((continuousOn_const.div continuousOn_id (fun u hu => (hp u hu).1.ne')).sub continuousOn_const)
    intro u hu
    apply ne_of_gt
    exact sub_pos.mpr ((lt_div_iff₀ (hp u hu).1).mpr (by linarith [(hp u hu).2]))

theorem fourthRowClassical_J_positive_arguments {A B u : ℝ}
    (hAB : B ≤ A) (hB : 2 < B)
    (hu : u ∈ Icc (1 - 1 / B) (1 - 1 / A)) :
    0 < u ∧ 0 < 1 - u ∧ 0 < A * u - 1 := by
  have hA : 2 < A := hB.trans_le hAB
  have hAi : 0 < 1 / A := one_div_pos.mpr (by linarith)
  have hBi : 1 / B < 1 / 2 := one_div_lt_one_div_of_lt (by norm_num) hB
  have hu0 : 0 < u := by linarith [hu.1]
  have hm := mul_lt_mul_of_pos_right hA hu0
  exact ⟨hu0, by linarith [hu.2], by linarith [hu.1]⟩

theorem fourthRowClassical_J_integrable {A B : ℝ} (hAB : B ≤ A) (hB : 2 < B) :
    IntervalIntegrable (fun u : ℝ => log (A * u - 1) / (u * (1 - u))) volume
      (1 - 1 / B) (1 - 1 / A) := by
  have hab : 1 - 1 / B ≤ 1 - 1 / A :=
    sub_le_sub_left (one_div_le_one_div_of_le (by linarith : 0 < B) hAB) 1
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le hab]
  apply ContinuousOn.div
  · apply ContinuousOn.log
      ((continuousOn_const.mul continuousOn_id).sub continuousOn_const)
    intro u hu
    exact (fourthRowClassical_J_positive_arguments hAB hB hu).2.2.ne'
  · exact continuousOn_id.mul (continuousOn_const.sub continuousOn_id)
  · intro u hu
    have hp := fourthRowClassical_J_positive_arguments hAB hB hu
    exact mul_ne_zero hp.1.ne' hp.2.1.ne'

theorem fourthRowClassical_triangle_eq_log {A B : ℝ}
    (hAB : B ≤ A) (hB : 2 < B) :
    fourthRowClassicalTriangle A B = fourthRowClassicalJ B A -
      (fourthRowClassicalL A - fourthRowClassicalL B) := by
  have hA : 2 < A := hB.trans_le hAB
  have hA0 : 0 < A := by linarith
  have hB0 : 0 < B := by linarith
  have ha : 0 < 1 / A := one_div_pos.mpr hA0
  have hab : 1 / A ≤ 1 / B := one_div_le_one_div_of_le hB0 hAB
  have hb : 1 / B < 1 / 2 := one_div_lt_one_div_of_lt (by norm_num) hB
  have hparts := fourthRowClassical_log_parts_integrable ha hab hb
  unfold fourthRowClassicalTriangle
  rw [(fourthRowClassical_triangle_fubini ha hab hb).2.2]
  calc
    _ = ∫ u in (1 / A)..(1 / B),
        (log ((1 - u - 1 / A) / (1 / A)) - log (1 / u - 2)) / (u * (1 - u)) := by
      apply intervalIntegral.integral_congr
      rw [uIcc_of_le hab]
      intro u hu
      exact fourthRowClassical_inner_log ha hu.1 (hu.2.trans_lt hb)
    _ = (∫ u in (1 / A)..(1 / B), log ((1 - u - 1 / A) / (1 / A)) / (u * (1 - u))) -
        ∫ u in (1 / A)..(1 / B), log (1 / u - 2) / (u * (1 - u)) := by
      rw [← intervalIntegral.integral_sub hparts.1 hparts.2]
      apply intervalIntegral.integral_congr
      intro u _
      exact sub_div _ _ _
    _ = fourthRowClassicalJ B A - (fourthRowClassicalL A - fourthRowClassicalL B) := by
      congr 1
      · unfold fourthRowClassicalJ
        rw [← intervalIntegral.integral_comp_sub_left (fun u : ℝ => log (A * u - 1) / (u * (1 - u))) 1]
        apply intervalIntegral.integral_congr
        intro u _
        dsimp
        congr 1
        · congr 1
          field_simp [hA0.ne']
        · ring
      · rw [fourthRowClassical_reciprocal ha hab hb, fourthRowClassical_L_sub hA hB]
        simp only [one_div_one_div]

end Wu2008DoubleSieve

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.PositiveKernelElementary

namespace Wu2008DoubleSieve

open Set MeasureTheory Real

open scoped Interval

theorem positiveKernel_log_lower {x : ℝ} (hx : 1 ≤ x) :
    2 * (x - 1) / (x + 1) ≤ log x := by
  let f : ℝ → ℝ := fun t => log t - 2 * (t - 1) / (t + 1)
  have hd (t : ℝ) (ht : t ∈ Icc 1 x) :
      HasDerivAt f ((t - 1)^2 / (t * (t + 1)^2)) t := by
    have ht0 : t ≠ 0 := ne_of_gt (by linarith [ht.1])
    have ht1 : t + 1 ≠ 0 := by linarith [ht.1]
    convert! (hasDerivAt_log ht0).sub
      ((((hasDerivAt_id t).sub_const 1).const_mul 2).div
        ((hasDerivAt_id t).add_const 1) ht1) using 1
    dsimp [f]
    field_simp
    ring
  have hm : MonotoneOn f (Icc 1 x) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 1 x)
      (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hd t (interior_subset ht)).hasDerivWithinAt)
      (fun t ht => div_nonneg (sq_nonneg _) (by
        have h := (interior_subset ht : t ∈ Icc 1 x).1
        positivity))
  have h := hm (left_mem_Icc.mpr hx) (right_mem_Icc.mpr hx) hx
  dsimp [f] at h
  simpa using h

theorem positiveKernel_log_upper {x : ℝ} (hx : 1 ≤ x) :
    log x ≤ (x^2 - 1) / (2 * x) := by
  let f : ℝ → ℝ := fun t => (t^2 - 1) / (2 * t) - log t
  have hd (t : ℝ) (ht : t ∈ Icc 1 x) :
      HasDerivAt f ((t - 1)^2 / (2 * t^2)) t := by
    have ht0 : t ≠ 0 := ne_of_gt (by linarith [ht.1])
    convert! ((((hasDerivAt_id t).pow 2).sub_const 1).div
      ((hasDerivAt_id t).const_mul 2) (mul_ne_zero (by norm_num) ht0)).sub
      (hasDerivAt_log ht0) using 1
    dsimp [f]
    field_simp
    ring
  have hm : MonotoneOn f (Icc 1 x) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 1 x)
      (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hd t (interior_subset ht)).hasDerivWithinAt)
      (fun t _ => div_nonneg (sq_nonneg _) (by positivity))
  have h := hm (left_mem_Icc.mpr hx) (right_mem_Icc.mpr hx) hx
  dsimp [f] at h
  simpa using h

theorem positiveKernel_chord {h z : ℝ} (hh : 0 < h) (hh1 : h < 1)
    (hz : z ∈ Icc 0 h) :
    1 / ((3 - 2*z) * (2-z)) ≤
      (1-z/h) / 6 + (z/h) / ((3-2*h)*(2-h)) := by
  have hd : 0 < (3-2*z)*(2-z) := mul_pos (by linarith [hz.2]) (by linarith [hz.2])
  have he : 0 < (3-2*h)*(2-h) := mul_pos (by linarith) (by linarith)
  have hp : 0 ≤ 37-14*h-14*z+4*h*z := by
    have hz1 : z < 1 := hz.2.trans_lt hh1
    have hhz : 0 ≤ h*z := mul_nonneg hh.le hz.1
    linarith
  have hid : (1-z/h) / 6 + (z/h) / ((3-2*h)*(2-h)) -
      1 / ((3-2*z)*(2-z)) =
      z*(h-z)*(37-14*h-14*z+4*h*z) /
        (6*((3-2*h)*(2-h))*((3-2*z)*(2-z))) := by
    have hz3 : 3-2*z ≠ 0 := ne_of_gt (by linarith [hz.2])
    have hz2 : 2-z ≠ 0 := ne_of_gt (by linarith [hz.2])
    have hh3 : 3-2*h ≠ 0 := ne_of_gt (by linarith)
    have hh2 : 2-h ≠ 0 := ne_of_gt (by linarith)
    field_simp [hh.ne', hz3, hz2, hh3, hh2, show 3-z*2 ≠ 0 by linarith [hz.2],
      show 3-h*2 ≠ 0 by linarith]
    ring
  have hn : 0 ≤ z*(h-z)*(37-14*h-14*z+4*h*z) /
      (6*((3-2*h)*(2-h))*((3-2*z)*(2-z))) :=
    div_nonneg (mul_nonneg (mul_nonneg hz.1 (sub_nonneg.mpr hz.2)) hp)
      (le_of_lt (mul_pos (mul_pos (by norm_num) he) hd))
  linarith [hid]

end Wu2008DoubleSieve

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.PositiveKernelAnchor

namespace Wu2008DoubleSieve

open Set MeasureTheory Real

open scoped Interval

theorem positiveKernel_anchor_payment {h : ℝ} (hh : 0 < h) (hh1 : h < 1) :
    (∫ z in (0 : ℝ)..h, log ((3-z)/(3-2*z))/(2-z)) <
      h^2 * (1/36 + 1/(3*(3-2*h)*(2-h))) := by
  let D : ℝ := (3-2*h)*(2-h)
  let g : ℝ → ℝ := fun z => z*((1-z/h)/6 + (z/h)/D)
  let P : ℝ → ℝ := fun z => z^2/12 + z^3/(3*h)*(1/D-1/6)
  have hD : 0 < D := mul_pos (by linarith) (by linarith)
  have pos (z : ℝ) (hz : z ∈ Icc 0 h) :
      0 < 3-z ∧ 0 < 3-2*z ∧ 0 < 2-z := by
    exact ⟨by linarith [hz.2], by linarith [hz.2], by linarith [hz.2]⟩
  have cf : ContinuousOn (fun z : ℝ => log ((3-z)/(3-2*z))/(2-z)) (Icc 0 h) := by
    apply ContinuousOn.div
    · apply ContinuousOn.log
      · exact (continuousOn_const.sub continuousOn_id).div
          (continuousOn_const.sub (continuousOn_const.mul continuousOn_id))
          (fun z hz => (pos z hz).2.1.ne')
      · exact fun z hz => (div_pos (pos z hz).1 (pos z hz).2.1).ne'
    · exact continuousOn_const.sub continuousOn_id
    · exact fun z hz => (pos z hz).2.2.ne'
  have cg : Continuous g := by dsimp [g]; fun_prop
  have bound (z : ℝ) (hz : z ∈ Icc 0 h) :
      log ((3-z)/(3-2*z))/(2-z) ≤ g z := by
    have hl := Real.log_le_sub_one_of_pos (div_pos (pos z hz).1 (pos z hz).2.1)
    have he : ((3-z)/(3-2*z)-1)/(2-z) = z/((3-2*z)*(2-z)) := by
      field_simp [(pos z hz).2.1.ne', (pos z hz).2.2.ne',
        (show 3-z*2 ≠ 0 by linarith [hz.2])]
      ring
    calc
      _ ≤ ((3-z)/(3-2*z)-1)/(2-z) := div_le_div_of_nonneg_right hl (pos z hz).2.2.le
      _ = z * (1/((3-2*z)*(2-z))) := by rw [he]; ring
      _ ≤ g z := by
        exact mul_le_mul_of_nonneg_left (positiveKernel_chord hh hh1 hz) hz.1
  have strict : log ((3-h)/(3-2*h))/(2-h) < g h := by
    have hp := pos h (right_mem_Icc.mpr hh.le)
    have hne : (3-h)/(3-2*h) ≠ 1 := by
      intro he
      have := (div_eq_one_iff_eq hp.2.1.ne').mp he
      linarith
    have hl := Real.log_lt_sub_one_of_pos (div_pos hp.1 hp.2.1) hne
    have he : ((3-h)/(3-2*h)-1)/(2-h) = g h := by
      dsimp [g, D]
      field_simp [hh.ne', hp.2.1.ne', hp.2.2.ne', show 3-h*2 ≠ 0 by linarith]
      ring
    rw [← he]
    exact div_lt_div_of_pos_right hl hp.2.2
  have hi := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
    hh cf cg.continuousOn (fun z hz => bound z ⟨hz.1.le, hz.2⟩)
    ⟨h, right_mem_Icc.mpr hh.le, strict⟩
  have hd (z : ℝ) : HasDerivAt P (g z) z := by
    convert! ((((hasDerivAt_id z).pow 2).div_const 12).add
      ((((hasDerivAt_id z).pow 3).div_const (3*h)).mul_const (1/D-1/6))) using 1
    dsimp [P, g]
    field_simp
    ring
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun z _ => hd z) (cg.intervalIntegrable 0 h)
  have hv : P h - P 0 = h^2 * (1/36 + 1/(3*(3-2*h)*(2-h))) := by
    dsimp [P, D]
    field_simp [hh.ne', show 3-h*2 ≠ 0 by linarith, show 2-h ≠ 0 by linarith]
    ring
  rwa [he, hv] at hi

end Wu2008DoubleSieve

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.PositiveKernelOriginal

namespace Wu2008DoubleSieve

open Set MeasureTheory Real

open scoped Interval

theorem positiveKernel_J_domain {a b t : ℝ} (ha : 2 < a) (_hab : a ≤ b)
    (ht : t ∈ Icc a b) : 0 < t ∧ 0 < t-1 ∧ 0 < (b-1)*t-b := by
  have ht2 : 2 < t := ha.trans_le ht.1
  have ht1 : 0 < t-1 := by linarith
  have hh := mul_le_mul_of_nonneg_right ht.2 ht1.le
  have hp := mul_pos (show 0 < t by linarith) (show 0 < t-2 by linarith)
  exact ⟨by linarith, ht1, by nlinarith⟩

theorem positiveKernel_J_transform {a b : ℝ} (ha : 2 < a) (hab : a ≤ b) :
    fourthRowClassicalJ a b =
      ∫ t in a..b, log (b-1-b/t)/(t-1) := by
  have ha0 : 0 < a := by linarith
  have hb0 : 0 < b := ha0.trans_le hab
  have hp (t : ℝ) (ht : t ∈ uIcc a b) :=
    positiveKernel_J_domain ha hab (by rwa [uIcc_of_le hab] at ht)
  have hd (t : ℝ) (ht : t ∈ uIcc a b) :
      HasDerivAt (fun t : ℝ => 1-1/t) (1/t^2) t := by
    simpa only [one_div, neg_div, neg_neg, Pi.inv_apply, id_eq] using
      ((hasDerivAt_id t).inv (hp t ht).1.ne').const_sub 1
  have hc : ContinuousOn (fun t : ℝ => 1/t^2) (uIcc a b) :=
    continuousOn_const.div (continuousOn_id.pow 2 : ContinuousOn (fun t : ℝ => t ^ 2) (uIcc a b)) (fun t ht => by
      change t ^ 2 ≠ 0
      exact pow_ne_zero 2 (hp t ht).1.ne')
  have hm : MapsTo (fun t : ℝ => 1-1/t) (uIcc a b)
      (Icc (1-1/a) (1-1/b)) := by
    intro t ht
    rw [uIcc_of_le hab] at ht
    exact ⟨sub_le_sub_left (one_div_le_one_div_of_le ha0 ht.1) 1,
      sub_le_sub_left (one_div_le_one_div_of_le (ha0.trans_le ht.1) ht.2) 1⟩
  have hg : ContinuousOn (fun u : ℝ => log (b*u-1)/(u*(1-u)))
      ((fun t : ℝ => 1-1/t) '' uIcc a b) := by
    have hp' (u : ℝ) (hu : u ∈ ((fun t : ℝ => 1-1/t) '' uIcc a b)) :
        0 < u ∧ 0 < 1-u ∧ 0 < b*u-1 := by
      rcases hu with ⟨t, ht, rfl⟩
      exact fourthRowClassical_J_positive_arguments hab ha (hm ht)
    apply ContinuousOn.div
      (((continuousOn_const.mul continuousOn_id).sub continuousOn_const).log
        (fun u hu => (hp' u hu).2.2.ne'))
      (continuousOn_id.mul (continuousOn_const.sub continuousOn_id))
      (fun u hu => mul_ne_zero (hp' u hu).1.ne' (hp' u hu).2.1.ne')
  have he := intervalIntegral.integral_comp_mul_deriv' hd hc hg
  change _ = fourthRowClassicalJ a b at he
  rw [← he]
  apply intervalIntegral.integral_congr
  intro t ht
  dsimp
  have hp' := hp t ht
  have hlog : b*(1-1/t)-1 = b-1-b/t := by ring
  rw [hlog]
  field_simp [hp'.1.ne', hp'.2.1.ne']
  ring

theorem positiveKernel_original_anchor {a : ℝ} (ha : 2 < a) (ha3 : a < 3) :
    fourthRowClassicalJ a 3 - 2*fourthRowClassicalL 3 =
      -(∫ z in (0 : ℝ)..(3-a), log ((3-z)/(3-2*z))/(2-z)) := by
  rw [positiveKernel_J_transform ha ha3.le]
  have hL : fourthRowClassicalL 3 = 0 := by
    norm_num [fourthRowClassicalL]
  rw [hL, mul_zero, sub_zero]
  have href := intervalIntegral.integral_comp_sub_left
    (fun t : ℝ => log (3-1-3/t)/(t-1)) 3 (a := 0) (b := 3-a)
  simp only [sub_zero, sub_sub_cancel] at href
  rw [← href]
  rw [← intervalIntegral.integral_neg]
  apply intervalIntegral.integral_congr
  intro z hz
  rw [uIcc_of_le (by linarith : (0 : ℝ) ≤ 3-a)] at hz
  have hz1 : z < 1 := by linarith [hz.2]
  have h3 : 3-z ≠ 0 := by linarith
  have h32 : 3-2*z ≠ 0 := by linarith
  have hlog : 3-1-3/(3-z) = ((3-z)/(3-2*z))⁻¹ := by
    field_simp [h3, h32, show 3-z*2 ≠ 0 by linarith]
    ring
  dsimp
  rw [hlog, log_inv]
  ring

theorem positiveKernel_original_anchor_lower {a : ℝ} (ha : 2 < a) (ha3 : a < 3) :
    -(3-a)^2 * (1/36 + 1/(3*(2*a-3)*(a-1))) <
      fourthRowClassicalJ a 3 - 2*fourthRowClassicalL 3 := by
  rw [positiveKernel_original_anchor ha ha3]
  have h := positiveKernel_anchor_payment (h := 3-a) (by linarith) (by linarith)
  have h1 : 3-2*(3-a) = 2*a-3 := by ring
  have h2 : 2-(3-a) = a-1 := by ring
  rw [h1, h2] at h
  linarith

end Wu2008DoubleSieve

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.PositiveKernelIntegral

namespace Wu2008DoubleSieve

open Set MeasureTheory Real

open scoped Interval

theorem positiveKernel_ratio_domain {a b t : ℝ} (ha : 2 < a) (_hb : 3 ≤ b)
    (hcap : b ≤ a/(a-2)) (ht : t ∈ Icc 3 b) :
    0 < (a-1)*t-a ∧ 1 ≤ t/((a-1)*t-a) := by
  have ht3 : 3 ≤ t := ht.1
  have ha2 : 0 < a-2 := by linarith
  have hh := (le_div_iff₀ ha2).mp (ht.2.trans hcap)
  have hp : 0 < (a-1)*t-a := by
    nlinarith [mul_nonneg (show 0 ≤ a-2 by linarith) (show 0 ≤ t-3 by linarith)]
  exact ⟨hp, (one_le_div hp).mpr (by nlinarith)⟩

theorem positiveKernel_continuous {a b : ℝ} (ha : 2 < a) (hb : 3 ≤ b)
    (hcap : b ≤ a/(a-2)) :
    ContinuousOn (fun t : ℝ => log (t/((a-1)*t-a))/(t-1)) (Icc 3 b) := by
  have hp (t : ℝ) (ht : t ∈ Icc 3 b) := positiveKernel_ratio_domain ha hb hcap ht
  apply ContinuousOn.div
    ((continuousOn_id.div
      ((continuousOn_const.mul continuousOn_id).sub continuousOn_const)
      (fun t ht => (hp t ht).1.ne')).log
      (fun t ht => ne_of_gt (lt_of_lt_of_le (by norm_num) (hp t ht).2)))
    (continuousOn_id.sub continuousOn_const)
    (fun t ht => ne_of_gt (by change 0 < t-1; linarith [ht.1]))

theorem positiveKernel_pointwise {a b t : ℝ} (ha : 2 < a) (hb : 3 ≤ b)
    (hcap : b ≤ a/(a-2)) (ht : t ∈ Icc 3 b) :
    (2/a)*(2/(t-1)^2-(a-2)/(t-1)) ≤ log (t/((a-1)*t-a))/(t-1) := by
  have hp := positiveKernel_ratio_domain ha hb hcap ht
  have ht1 : 0 < t-1 := by linarith [ht.1]
  have ha0 : a ≠ 0 := by linarith
  have hq : t/((a-1)*t-a)+1 ≠ 0 := by linarith [hp.2]
  have hl := div_le_div_of_nonneg_right (positiveKernel_log_lower hp.2) ht1.le
  have he : (2*(t/((a-1)*t-a)-1)/(t/((a-1)*t-a)+1))/(t-1) =
      (2/a)*(2/(t-1)^2-(a-2)/(t-1)) := by
    rw [div_sub_one hp.1.ne', div_add_one hp.1.ne']
    rw [show t + ((a-1)*t-a) = a*(t-1) by ring]
    have hp' : t*(a-1)-a ≠ 0 := by nlinarith [hp.1]
    field_simp [ha0, ht1.ne', hp.1.ne', hp']
    ring
  rwa [he] at hl

theorem positiveKernel_integral_lower {a b : ℝ} (ha : 2 < a) (hb : 3 ≤ b)
    (hcap : b ≤ a/(a-2)) :
    (2/a)*(1-2/(b-1)-(a-2)*((((b-1)/2)^2-1)/(2*((b-1)/2)))) ≤
      ∫ t in (3 : ℝ)..b, log (t/((a-1)*t-a))/(t-1) := by
  let g : ℝ → ℝ := fun t => (2/a)*(2/(t-1)^2-(a-2)/(t-1))
  let P : ℝ → ℝ := fun t => (2/a)*(-2/(t-1)-(a-2)*log (t-1))
  have cg : ContinuousOn g (Icc 3 b) := by
    apply continuousOn_const.mul
    apply ContinuousOn.sub
    · exact continuousOn_const.div ((continuousOn_id.sub continuousOn_const).pow 2)
        (fun t ht => by
          change (t - 1) ^ 2 ≠ 0
          exact pow_ne_zero 2 (by linarith [ht.1]))
    · exact continuousOn_const.div (continuousOn_id.sub continuousOn_const)
        (fun t ht => by
          change t - 1 ≠ 0
          linarith [ht.1])
  have hd (t : ℝ) (ht : t ∈ uIcc 3 b) : HasDerivAt P (g t) t := by
    rw [uIcc_of_le hb] at ht
    have ht1 : t-1 ≠ 0 := by linarith [ht.1]
    convert! ((((hasDerivAt_const t (-2)).div ((hasDerivAt_id t).sub_const 1) ht1).sub
      ((((hasDerivAt_id t).sub_const 1).log ht1).const_mul (a-2))).const_mul (2/a)) using 1
    dsimp [P, g]
    field_simp
    ring
  have hg : IntervalIntegrable g volume 3 b := cg.intervalIntegrable_of_Icc hb
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hg
  have hm := intervalIntegral.integral_mono_on hb hg
    ((positiveKernel_continuous ha hb hcap).intervalIntegrable_of_Icc hb)
    (fun t ht => positiveKernel_pointwise ha hb hcap ht)
  have hb1 : 0 < b-1 := by linarith
  have hex : log ((b-1)/2) = log (b-1)-log 2 := log_div hb1.ne' (by norm_num)
  have heval : P b - P 3 = (2/a)*(1-2/(b-1)-(a-2)*log ((b-1)/2)) := by
    dsimp [P]
    rw [hex]
    norm_num
    ring
  rw [he, heval] at hm
  have hl := positiveKernel_log_upper (x := (b-1)/2) (by linarith)
  have ha0 : 0 ≤ 2/a := by positivity
  have hp := mul_le_mul_of_nonneg_left hl (show 0 ≤ a-2 by linarith)
  have hm' := mul_le_mul_of_nonneg_left (sub_le_sub_left hp (1-2/(b-1))) ha0
  exact hm'.trans hm

end Wu2008DoubleSieve

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.PositiveKernelCancellation

namespace Wu2008DoubleSieve

open Set MeasureTheory Real

open scoped Interval

theorem positiveKernel_mixed_pos {a v t : ℝ} (ha : 2 < a) (hv : a ≤ v) (ht : a ≤ t) :
    0 < (v-1)*t-v := by
  have h1 : 0 < v-2 := by linarith
  have h2 : 0 < t-1 := by linarith
  nlinarith [mul_pos h1 h2]

theorem positiveKernel_inner_parameter {a b t : ℝ} (ha : 2 < a)
    (ht : t ∈ Icc a b) :
    (∫ v in t..b, 1/((v-1)*t-v)) =
      log (b-1-b/t)/(t-1)-log (t-2)/(t-1) := by
  have ht0 : 0 < t := by linarith [ht.1]
  have ht1 : t-1 ≠ 0 := by linarith [ht.1]
  have hp (v : ℝ) (hv : v ∈ uIcc t b) : 0 < (v-1)*t-v := by
    rw [uIcc_of_le ht.2] at hv
    exact positiveKernel_mixed_pos ha (ht.1.trans hv.1) ht.1
  have he (v : ℝ) : v-1-v/t = ((v-1)*t-v)/t := by
    field_simp
  have hd (v : ℝ) (hv : v ∈ uIcc t b) :
      HasDerivAt (fun v : ℝ => log (v-1-v/t)/(t-1)) (1/((v-1)*t-v)) v := by
    have harg : v-1-v/t ≠ 0 := by rw [he]; exact (div_pos (hp v hv) ht0).ne'
    convert! (((((hasDerivAt_id v).sub_const 1).sub
      ((hasDerivAt_id v).div_const t)).log harg).div_const (t-1)) using 1
    dsimp only [Pi.sub_apply, id_eq]
    rw [he]
    field_simp [ht0.ne', ht1, (hp v hv).ne',
      (show t*(v-1)-v ≠ 0 by nlinarith [hp v hv])]
  have hi : IntervalIntegrable (fun v : ℝ => 1/((v-1)*t-v)) volume t b :=
    (continuousOn_const.div
      (((continuousOn_id.sub continuousOn_const).mul continuousOn_const).sub continuousOn_id)
      (fun v hv => (hp v hv).ne')).intervalIntegrable
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi
  have htarg : t-1-t/t = t-2 := by rw [div_self ht0.ne']; ring
  rwa [htarg] at h

theorem positiveKernel_inner_spatial {a b v : ℝ} (ha : 2 < a)
    (hv : v ∈ Icc a b) :
    (∫ t in a..v, 1/((v-1)*t-v)) =
      (log (v*(v-2))-log ((a-1)*v-a))/(v-1) := by
  have hv1 : v-1 ≠ 0 := by linarith [hv.1]
  have hp (t : ℝ) (ht : t ∈ uIcc a v) : 0 < (v-1)*t-v := by
    rw [uIcc_of_le hv.1] at ht
    exact positiveKernel_mixed_pos ha hv.1 ht.1
  have hd (t : ℝ) (ht : t ∈ uIcc a v) :
      HasDerivAt (fun t : ℝ => log ((v-1)*t-v)/(v-1)) (1/((v-1)*t-v)) t := by
    convert! (((((hasDerivAt_id t).const_mul (v-1)).sub_const v).log
      (hp t ht).ne').div_const (v-1)) using 1
    dsimp only [id_eq]
    field_simp [hv1]
  have hi : IntervalIntegrable (fun t : ℝ => 1/((v-1)*t-v)) volume a v :=
    (continuousOn_const.div
      ((continuousOn_const.mul continuousOn_id).sub continuousOn_const)
      (fun t ht => (hp t ht).ne')).intervalIntegrable
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi
  rw [show (v-1)*v-v = v*(v-2) by ring,
    show (v-1)*a-v = (a-1)*v-a by ring] at h
  simpa only [sub_div] using h

theorem positiveKernel_J_cancel {a b : ℝ} (ha : 2 < a) (hab : a ≤ b) :
    fourthRowClassicalJ a b =
      ∫ v in a..b, 2*(log (v-2)/(v-1)) + log (v/((a-1)*v-a))/(v-1) := by
  let k : ℝ → ℝ → ℝ := fun t v => 1/((v-1)*t-v)
  have hk : ContinuousOn (Function.uncurry k) (Icc a b ×ˢ Icc a b) := by
    apply continuousOn_const.div
      (((continuous_snd.continuousOn.sub continuousOn_const).mul continuous_fst.continuousOn).sub
        continuous_snd.continuousOn)
    intro p hp
    exact (positiveKernel_mixed_pos ha hp.2.1 hp.1.1).ne'
  have hf := firstFeedback_triangle (a := a) (c := b) (d := 0)
    (f := fun _ => 1) (k := k) (by simpa using hab) intervalIntegrable_const
    (by simpa using hk)
  simp only [sub_zero, add_zero, one_mul] at hf
  have hc : ContinuousOn (fun t : ℝ => log (t-2)/(t-1)) (Icc a b) := by
    exact ((continuousOn_id.sub continuousOn_const).log
      (fun t ht => ne_of_gt (by change 0 < t-2; linarith [ht.1]))).div
      (continuousOn_id.sub continuousOn_const)
      (fun t ht => by change t-1 ≠ 0; linarith [ht.1])
  have hi : IntervalIntegrable (fun t : ℝ => log (t-2)/(t-1)) volume a b :=
    hc.intervalIntegrable_of_Icc hab
  rw [positiveKernel_J_transform ha hab]
  calc
    _ = ∫ t in a..b, log (t-2)/(t-1) + ∫ v in t..b, k t v := by
      apply intervalIntegral.integral_congr
      intro t ht
      rw [uIcc_of_le hab] at ht
      dsimp only
      rw [show (∫ v in t..b, k t v) = _ from positiveKernel_inner_parameter ha ht]
      ring
    _ = (∫ t in a..b, log (t-2)/(t-1)) + ∫ v in a..b, ∫ t in a..v, k t v := by
      rw [intervalIntegral.integral_add hi hf.1, hf.2.2]
    _ = ∫ v in a..b, log (v-2)/(v-1) + ∫ t in a..v, k t v := by
      rw [intervalIntegral.integral_add hi hf.2.1]
    _ = _ := by
      apply intervalIntegral.integral_congr
      intro v hv
      rw [uIcc_of_le hab] at hv
      dsimp only
      rw [show (∫ t in a..v, k t v) = _ from positiveKernel_inner_spatial ha hv]
      have hv0 : v ≠ 0 := by linarith [hv.1]
      have hv2 : v-2 ≠ 0 := by linarith [hv.1]
      have hd : (a-1)*v-a ≠ 0 := by
        have := positiveKernel_mixed_pos ha hv.1 (le_refl a)
        nlinarith
      rw [log_mul hv0 hv2, log_div hv0 hd]
      ring

end Wu2008DoubleSieve

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.PositiveKernelBound

namespace Wu2008DoubleSieve

open Set MeasureTheory Real

open scoped Interval

theorem positiveKernel_cancel_continuous {a b : ℝ} (ha : 2 < a) :
    ContinuousOn (fun v : ℝ => log (v-2)/(v-1)) (Icc a b) ∧
    ContinuousOn (fun v : ℝ => log (v/((a-1)*v-a))/(v-1)) (Icc a b) := by
  have hd (v : ℝ) (hv : v ∈ Icc a b) : 0 < (a-1)*v-a :=
    positiveKernel_mixed_pos ha (le_refl a) hv.1
  constructor
  · exact ((continuousOn_id.sub continuousOn_const).log
      (fun v hv => ne_of_gt (by change 0 < v-2; linarith [hv.1]))).div
      (continuousOn_id.sub continuousOn_const)
      (fun v hv => by change v-1 ≠ 0; linarith [hv.1])
  · apply ContinuousOn.div
      ((continuousOn_id.div
        ((continuousOn_const.mul continuousOn_id).sub continuousOn_const)
        (fun v hv => (hd v hv).ne')).log
        (fun v hv => (div_pos (by change 0 < v; linarith [hv.1]) (hd v hv)).ne'))
      (continuousOn_id.sub continuousOn_const)
      (fun v hv => by change v-1 ≠ 0; linarith [hv.1])

theorem positiveKernel_L_shift (b : ℝ) :
    fourthRowClassicalL b = ∫ v in (3 : ℝ)..b, log (v-2)/(v-1) := by
  have h := intervalIntegral.integral_comp_sub_right
    (fun v : ℝ => log (v-1)/v) 1 (a := 3) (b := b)
  norm_num only [show (3 : ℝ)-1 = 2 by norm_num] at h
  change _ = fourthRowClassicalL b at h
  rw [← h]
  apply intervalIntegral.integral_congr
  intro v _
  dsimp
  rw [show v-1-1 = v-2 by ring]

theorem positiveKernel_original_decomposition {a b : ℝ} (ha : 2 < a) (ha3 : a < 3)
    (hb : 3 ≤ b) :
    fourthRowClassicalJ a b - 2*fourthRowClassicalL b =
      fourthRowClassicalJ a 3 - 2*fourthRowClassicalL 3 +
        ∫ v in (3 : ℝ)..b, log (v/((a-1)*v-a))/(v-1) := by
  let l : ℝ → ℝ := fun v => log (v-2)/(v-1)
  let q : ℝ → ℝ := fun v => log (v/((a-1)*v-a))/(v-1)
  have hab : a ≤ b := ha3.le.trans hb
  have hc := positiveKernel_cancel_continuous (b := b) ha
  have hi : IntervalIntegrable (fun v => 2*l v + q v) volume a b :=
    ((continuousOn_const.mul hc.1).add hc.2).intervalIntegrable_of_Icc hab
  have hsub : uIcc a 3 ⊆ uIcc a b := by
    rw [uIcc_of_le ha3.le, uIcc_of_le hab]
    intro v hv
    exact ⟨hv.1, hv.2.trans hb⟩
  have hsub' : uIcc 3 b ⊆ uIcc a b := by
    rw [uIcc_of_le hb, uIcc_of_le hab]
    intro v hv
    exact ⟨ha3.le.trans hv.1, hv.2⟩
  have hl : IntervalIntegrable l volume 3 b :=
    (hc.1.intervalIntegrable_of_Icc hab).mono_set hsub'
  have hq : IntervalIntegrable q volume 3 b :=
    (hc.2.intervalIntegrable_of_Icc hab).mono_set hsub'
  have he := intervalIntegral.integral_interval_sub_left hi (hi.mono_set hsub)
  change (∫ v in a..b, 2*l v + q v) - (∫ v in a..3, 2*l v + q v) = _ at he
  rw [intervalIntegral.integral_add (hl.const_mul 2) hq,
    intervalIntegral.integral_const_mul] at he
  rw [positiveKernel_J_cancel ha hab, positiveKernel_J_cancel ha ha3.le,
    positiveKernel_L_shift b, positiveKernel_L_shift 3]
  change (∫ v in a..b, 2*l v + q v) - 2*(∫ v in 3..b, l v) =
    (∫ v in a..3, 2*l v + q v) - 2*(∫ v in 3..3, l v) + ∫ v in 3..b, q v
  rw [intervalIntegral.integral_same]
  linarith

theorem positiveKernel_original_strict_lower {a b : ℝ} (ha : 2 < a) (ha3 : a < 3)
    (hb : 3 ≤ b) (hcap : b ≤ a/(a-2)) :
    -(3-a)^2*(1/36+1/(3*(2*a-3)*(a-1))) +
      (2/a)*(1-2/(b-1)-(a-2)*((((b-1)/2)^2-1)/(2*((b-1)/2)))) <
      fourthRowClassicalJ a b - 2*fourthRowClassicalL b := by
  rw [positiveKernel_original_decomposition ha ha3 hb]
  exact add_lt_add_of_lt_of_le (positiveKernel_original_anchor_lower ha ha3)
    (positiveKernel_integral_lower ha hb hcap)

end Wu2008DoubleSieve

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.FourModulusTransportPayment

namespace Wu2008DoubleSieve

open Real Filter

open scoped Topology

theorem fourModulus_power_budget {κ ε : ℝ} (hκ : 0 < κ) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, 4 ≤ N ∧ 2 ≤ (N : ℝ) ^ κ ∧
      2 / κ ^ 4 * (N : ℝ) ^ (1 - κ) ≤
        ε * wuSingularSeries N * N / log N ^ (2 : ℕ) := by
  have hC1 : 0 < wuSingularSeries 1 := wuSingularSeries_pos 1 (by norm_num)
  have hbudget := box_eventually_log_power_budget 2
    (show 0 < 2 / (κ ^ 4 * ε * wuSingularSeries 1) by positivity) hκ
  have hz := ((tendsto_rpow_atTop hκ).comp tendsto_natCast_atTop_atTop).eventually
    (eventually_ge_atTop (2 : ℝ))
  filter_upwards [eventually_ge_atTop (4 : ℕ), hz, hbudget] with N hN hcut hpay
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hlog : 0 < log (N : ℝ) := log_pos (by exact_mod_cast (show 1 < N by omega))
  have hC := wuSingularSeries_le_of_dvd (by norm_num : 0 < (1 : ℕ))
    (by omega : 0 < N) (one_dvd N)
  refine ⟨hN, hcut, ?_⟩
  calc
    2 / κ ^ 4 * (N : ℝ) ^ (1 - κ) =
        (2 / κ ^ 4 * N) / (N : ℝ) ^ κ := by rw [rpow_sub hN0, rpow_one]; ring
    _ ≤ (2 / κ ^ 4 * N) /
        ((2 / (κ ^ 4 * ε * wuSingularSeries 1)) * log (N : ℝ) ^ (2 : ℕ)) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hpay
    _ = ε * wuSingularSeries 1 * N / log N ^ (2 : ℕ) := by field_simp
    _ ≤ _ := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hC hε.le) hN0.le)
      (sq_nonneg _)

end Wu2008DoubleSieve

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.HighSixPhase5Envelope

namespace Wu2008DoubleSieve.HighSixPhase5

open Real Set MeasureTheory

noncomputable section

theorem argument_lower {φ a b c : ℝ} (hφ : 2 ≤ φ)
    (ha : 50/179 ≤ a) (hab : a ≤ b) (hbc : b ≤ c) (hc : c ≤ 5/13) :
    11/5 ≤ (φ-a-b-c)/b := by
  have hb : 0 < b := by linarith
  apply (le_div_iff₀ hb).2
  linarith

theorem kernel_chord {φ a b c : ℝ} (hφ : 2 ≤ φ)
    (ha : 50/179 ≤ a) (hab : a ≤ b) (hbc : b ≤ c) (hc : c ≤ 5/13) :
    omega3XIntegralKernel φ a b c ≤
      (4/7 : ℝ)*(179/50)^3*(179/50+13/5-(179/50)*(13/5)*c) := by
  have ha0 : 0 < a := by linarith
  have hb0 : 0 < b := by linarith
  have hc0 : 0 < c := by linarith
  have hω := SecondFunctionalFourSevenths.buchstab_le_four_sevenths
    (u := (φ-a-b-c)/b) (by linarith [argument_lower hφ ha hab hbc hc])
  have hA : 1/a ≤ (179/50 : ℝ) := (div_le_iff₀ ha0).2 (by linarith)
  have hB : 1/b ≤ (179/50 : ℝ) := (div_le_iff₀ hb0).2 (by linarith)
  have hC := SecondFunctionalFourSevenths.reciprocal_chord
    (a := (50/179 : ℝ)) (b := 5/13) (x := c) (by norm_num) (by norm_num)
    ⟨by linarith, hc⟩
  have hC' : 1/c ≤ 179/50+13/5-(179/50)*(13/5)*c := by
    convert hC using 1; ring
  calc
    _ ≤ (4/7)/(a*b^2*c) := div_le_div_of_nonneg_right hω (by positivity)
    _ = (4/7)*(1/a)*(1/b)^2*(1/c) := by field_simp
    _ ≤ (4/7)*(179/50)*(179/50)^2*(179/50+13/5-(179/50)*(13/5)*c) := by
      gcongr
    _ = _ := by ring

def chord (c : ℝ) : ℝ :=
  (4/7 : ℝ)*(179/50)^3*(179/50+13/5-(179/50)*(13/5)*c)

def chordPrimitive (c : ℝ) : ℝ :=
  (4/7 : ℝ)*(179/50)^3*((179/50+13/5)*c-(179/50)*(13/5)*c^2/2)

def innerChord (b : ℝ) : ℝ := chordPrimitive (5/13)-chordPrimitive b

def innerPrimitive (b : ℝ) : ℝ :=
  chordPrimitive (5/13)*b-(4/7 : ℝ)*(179/50)^3*
    ((179/50+13/5)*b^2/2-(179/50)*(13/5)*b^3/6)

def middleChord (a : ℝ) : ℝ := innerPrimitive (5/13)-innerPrimitive a

def middlePrimitive (a : ℝ) : ℝ :=
  innerPrimitive (5/13)*a-chordPrimitive (5/13)*a^2/2+
    (4/7 : ℝ)*(179/50)^3*((179/50+13/5)*a^3/6-(179/50)*(13/5)*a^4/24)

theorem chord_integral (b : ℝ) : (∫ c in b..(5/13 : ℝ), chord c) = innerChord b := by
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt (f := chordPrimitive)
  · intro x _
    convert (((hasDerivAt_id x).const_mul (179/50+13/5)).sub
      ((((hasDerivAt_id x).pow 2).const_mul ((179/50)*(13/5))).div_const 2)).const_mul
      ((4/7)*(179/50)^3) using 1 <;> first | rfl | (dsimp [chord]; ring)
  · exact (by unfold chord; fun_prop : Continuous chord).intervalIntegrable _ _

theorem inner_integral (a : ℝ) : (∫ b in a..(5/13 : ℝ), innerChord b) = middleChord a := by
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt (f := innerPrimitive)
  · intro x _
    have hd := (((((hasDerivAt_id x).pow 2).const_mul (179/50+13/5)).div_const 2).sub
      ((((hasDerivAt_id x).pow 3).const_mul ((179/50)*(13/5))).div_const 6)).const_mul ((4/7)*(179/50)^3)
    convert ((hasDerivAt_id x).const_mul (chordPrimitive (5/13))).sub hd using 1 <;> first | rfl | (dsimp [innerChord, chordPrimitive]; ring)
  · exact (by unfold innerChord chordPrimitive; fun_prop : Continuous innerChord).intervalIntegrable _ _

theorem middle_integral : (∫ a in (50/179 : ℝ)..(5/13), middleChord a) = 9563183/659100000 := by
  have h : (∫ a in (50/179 : ℝ)..(5/13), middleChord a) =
      middlePrimitive (5/13)-middlePrimitive (50/179) := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt (f := middlePrimitive)
    · intro x _
      have hd := (((((hasDerivAt_id x).pow 3).const_mul (179/50+13/5)).div_const 6).sub
        ((((hasDerivAt_id x).pow 4).const_mul ((179/50)*(13/5))).div_const 24)).const_mul ((4/7)*(179/50)^3)
      convert (((hasDerivAt_id x).const_mul (innerPrimitive (5/13))).sub
        ((((hasDerivAt_id x).pow 2).const_mul (chordPrimitive (5/13))).div_const 2)).add hd using 1 <;> first | rfl | (dsimp [middleChord, innerPrimitive, chordPrimitive]; ring)
    · exact (by unfold middleChord innerPrimitive chordPrimitive; fun_prop : Continuous middleChord).intervalIntegrable _ _
  rw [h]
  norm_num [middlePrimitive, innerPrimitive, chordPrimitive]

theorem integral_upper {φ : ℝ} (hφ : 2 ≤ φ) :
    omega3XIntegral (13/5) (179/50) φ ≤ 9563183/659100000 := by
  have hinner (a b : ℝ) (ha : 50/179 ≤ a) (hab : a ≤ b) (hb : b ≤ 5/13) :
      (∫ c in b..(5/13 : ℝ), omega3XIntegralKernel φ a b c) ≤ innerChord b := by
    rw [← chord_integral]
    apply intervalIntegral.integral_mono_on hb
      (omega3XIntegralKernel_intervalIntegrable (by linarith) (by linarith) hb)
      ((by unfold chord; fun_prop : Continuous chord).intervalIntegrable _ _)
    intro c hc
    exact kernel_chord hφ ha hab hc.1 hc.2
  have hmiddle (a : ℝ) (ha : a ∈ Icc (50/179 : ℝ) (5/13)) :
      (∫ b in a..(5/13 : ℝ), ∫ c in b..(5/13 : ℝ), omega3XIntegralKernel φ a b c) ≤ middleChord a := by
    rw [← inner_integral]
    exact intervalIntegral.integral_mono_on ha.2
      (omega3XIntegral_inner_intervalIntegrable (by linarith [ha.1]) ha.2)
      ((by unfold innerChord chordPrimitive; fun_prop : Continuous innerChord).intervalIntegrable _ _)
      (fun b hb => hinner a b ha.1 hb.1 hb.2)
  rw [← middle_integral]
  change (∫ a in (1/(179/50) : ℝ)..(1/(13/5)), ∫ b in a..(1/(13/5)),
    ∫ c in b..(1/(13/5)), omega3XIntegralKernel φ a b c) ≤ _
  norm_num only [one_div_div]
  exact intervalIntegral.integral_mono_on (by norm_num)
    (omega3XIntegral_middle_intervalIntegrable (by norm_num) (by norm_num))
    ((by unfold middleChord innerPrimitive chordPrimitive; fun_prop : Continuous middleChord).intervalIntegrable _ _) hmiddle

theorem envelope_upper : omega3XIntegralEnvelope (13/5) (179/50) ≤ 9563183/659100000 := by
  apply csSup_le
  · exact ⟨omega3XIntegral (13/5) (179/50) 2, mem_image_of_mem _ (show (2 : ℝ) ∈ Ici 2 by simp)⟩
  · rintro y ⟨φ, hφ, rfl⟩
    exact integral_upper hφ

end

end Wu2008DoubleSieve.HighSixPhase5

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.HighSixPhase5LogBounds

namespace Wu2008DoubleSieve.HighSixPhase5

open Real Set MeasureTheory

noncomputable section

def q : ℝ := 391/325

def r : ℝ := 79/50

def d : ℝ := 179/130

def e : ℝ := 129/50

def baseLog (v : ℝ) : ℝ := log v/(v+1)

def combined (v : ℝ) : ℝ := (2+2*v-179/50)*log v/(2*(179/50-1-v)*(v+1))

def lowerPoly (v : ℝ) : ℝ :=
  (2+2*v-179/50)*(v-1)*(1/d+(v-q)/d^2)*(1/e^2-2*(v-r)/e^3)

def upperPoly (v : ℝ) : ℝ := (v-1)/2-(v-1)^2/(2*q)

theorem log_lower {v : ℝ} (hv : 1 ≤ v) : 2*(v-1)/(v+1) ≤ log v := by
  convert le_log_one_add_of_nonneg (sub_nonneg.mpr hv) using 1 <;> congr 1 <;> ring

theorem log_upper {v : ℝ} (hv : 1 ≤ v) : log v ≤ (v-1/v)/2 := by
  have h := SecondFunctionalFourSevenths.log_chord_bound (a := (1 : ℝ)) (b := v)
    (by norm_num) hv
  norm_num at h
  convert h using 1
  field_simp
  ring

theorem reciprocal_tangent {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    1/y+(y-x)/y^2 ≤ 1/x := by
  have hid : 1/x-(1/y+(y-x)/y^2) = (x-y)^2/(x*y^2) := by field_simp; ring
  have hn : 0 ≤ (x-y)^2/(x*y^2) := by positivity
  linarith only [hid,hn]

theorem reciprocal_sq_tangent {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    1/y^2-2*(x-y)/y^3 ≤ 1/x^2 := by
  have hid : 1/x^2-(1/y^2-2*(x-y)/y^3) = (x-y)^2*(2*x+y)/(y^3*x^2) := by
    field_simp
    ring
  have hn : 0 ≤ (x-y)^2*(2*x+y)/(y^3*x^2) := by positivity
  linarith only [hid,hn]

theorem combined_lower {v : ℝ} (hv : v ∈ Icc q r) : lowerPoly v ≤ combined v := by
  have hv1 : 1 ≤ v := by norm_num [q] at hv; linarith [hv.1]
  have hD : 0 < 179/50-1-v := by norm_num [r] at hv; linarith [hv.2]
  have hV : 0 < v+1 := by linarith
  have hL : 0 ≤ 2+2*v-(179/50 : ℝ) := by norm_num [q] at hv; linarith [hv.1]
  have ht1 : 1/d+(v-q)/d^2 ≤ 1/(179/50-1-v) := by
    convert reciprocal_tangent hD (show 0 < d by norm_num [d]) using 1; dsimp [d,q]; ring
  have ht2 : 1/e^2-2*(v-r)/e^3 ≤ 1/(v+1)^2 := by
    convert reciprocal_sq_tangent hV (show 0 < e by norm_num [e]) using 1; dsimp [e,r]; ring
  have ht10 : 0 ≤ 1/d+(v-q)/d^2 := by
    have h : 0 ≤ v-q := sub_nonneg.mpr hv.1
    dsimp [d]
    positivity
  have ht20 : 0 ≤ 1/e^2-2*(v-r)/e^3 := by
    have h : v-r ≤ 0 := sub_nonpos.mpr hv.2
    have hd' : 0 < e^3 := by norm_num [e]
    have hn : 2*(v-r)/e^3 ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hd'.le
    have he' : 0 ≤ 1/e^2 := by positivity
    linarith
  calc
    lowerPoly v ≤ (2+2*v-179/50)*(v-1)*(1/(179/50-1-v))*(1/(v+1)^2) := by
      unfold lowerPoly
      gcongr
    _ = (2+2*v-179/50)*(2*(v-1)/(v+1))/(2*(179/50-1-v)*(v+1)) := by field_simp
    _ ≤ combined v := by
      unfold combined
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (log_lower hv1) hL) (by positivity)

theorem baseLog_upper {v : ℝ} (hv : v ∈ Icc 1 q) : baseLog v ≤ upperPoly v := by
  have hv0 : 0 < v := by linarith [hv.1]
  have hvp : 0 < v+1 := by linarith
  have hq : 0 < q := by norm_num [q]
  calc
    baseLog v ≤ ((v-1/v)/2)/(v+1) := div_le_div_of_nonneg_right (log_upper hv.1) hvp.le
    _ = (v-1)/(2*v) := by field_simp; ring
    _ ≤ upperPoly v := by
      have hid : upperPoly v-(v-1)/(2*v) = (v-1)^2*(q-v)/(2*q*v) := by
        unfold upperPoly
        field_simp
        ring
      have hn : 0 ≤ (v-1)^2*(q-v)/(2*q*v) := by
        apply div_nonneg (mul_nonneg (sq_nonneg _) (sub_nonneg.mpr hv.2))
        positivity
      linarith only [hid, hn]

end

end Wu2008DoubleSieve.HighSixPhase5

end

section

-- Source: MathlibNt.SieveTheory.LiLiuPrereqWFExternalSieve

namespace MathlibNt.SieveTheory.LiLiuPrereqWF

open Finset ArithmeticFunction SmallRosser

open JurkatRichert1965ChenGammaOneQOne

theorem exists_outerFamilyDensity_ff :
    ∃ C : ℝ, 0 < C ∧ ∀ ε : ℝ, 0 < ε → ε < 1 / 8 →
      ∃ Q₀ : ℝ, 4 ≤ Q₀ ∧ ∀ Q : ℝ, Q₀ ≤ Q →
        ∀ P : Finset ℕ, (∀ p ∈ P, p.Prime) →
          ∀ ω : ArithmeticFunction ℝ, ω.IsMultiplicative →
            (∀ p ∈ P, 0 ≤ ω p / (p : ℝ) ∧ ω p / (p : ℝ) < 1) →
            ∀ z : ℝ, 2 ≤ z → z ≤ Real.sqrt Q → (∀ p ∈ P, (p : ℝ) < z) →
              ∀ K : ℝ, 0 ≤ K → DimensionOneProductBound P (primeDensity ω) K →
                let D := outerInternalLevel Q ε
                let V := ∏ p ∈ P, (1 - ω p / (p : ℝ))
                let E := C * (ε + (ε ^ 8)⁻¹ * Real.exp (6 * K + 2) *
                  Real.log Q ^ (-(1 / 3 : ℝ)))
                4 ≤ D ∧
                  V * (jr1965f (Real.log Q / Real.log z) - E) ≤
                    outerDensity false P D ε z (primeDensity ω) ∧
                  outerDensity true P D ε z (primeDensity ω) ≤
                    V * (jr1965F (Real.log Q / Real.log z) + E) := by
  obtain ⟨Ci, hCi, hi⟩ := exists_signedFamilyDensity_ff
  obtain ⟨Ce, hCe, he⟩ := EdgeDensity.exists_signedFamilyDensity_upper_edge
  obtain ⟨Cs, hCs, hs⟩ := CoordinateShift.exists_uniform_coordinate_shift
  let A := jr1965DelayConstant
  have hA : 0 < A := CoordinateShift.delayConstant_pos
  let C := 2 * Ci + Cs + 2 * Ce + 2 * A
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C, hC, ?_⟩
  intro ε hε hε8
  obtain ⟨Di, hDi, hi⟩ := hi ε hε hε8
  obtain ⟨De, hDe, he⟩ := he ε hε hε8
  let D₀ := max Di De
  have hD₀ : 4 ≤ D₀ := hDe.trans (le_max_right _ _)
  have hc : 1 ≤ 1 + ε + ε ^ 9 := (outer_dilation_bounds hε hε8).1.le
  have hD₀Q : D₀ ≤ D₀ ^ (1 + ε + ε ^ 9) := by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ D₀) hc
  refine ⟨D₀ ^ (1 + ε + ε ^ 9), hD₀.trans hD₀Q, ?_⟩
  intro Q hQ P hP ω hω hg z hz hzQ hcut K hK hdim
  let D := outerInternalLevel Q ε
  have hD : D₀ ≤ D := outerInternalLevel_ge_threshold (by linarith) hε hε8 hQ
  have hD4 : 4 ≤ D := hD₀.trans hD
  have hDiD : Di ≤ D := (le_max_left _ _).trans hD
  have hDeD : De ≤ D := (le_max_right _ _).trans hD
  have hQ4 : 4 ≤ Q := hD₀.trans (hD₀Q.trans hQ)
  have hlevel : D ^ (1 + ε + ε ^ 9) = Q :=
    outerInternalLevel_level (by linarith) hε hε8
  let V := ∏ p ∈ P, (1 - ω p / (p : ℝ))
  let T := ε + (ε ^ 8)⁻¹ * Real.exp (6 * K + 2) * Real.log Q ^ (-(1 / 3 : ℝ))
  let TD := ε + (ε ^ 8)⁻¹ * Real.exp (6 * K + 2) * Real.log D ^ (-(1 / 3 : ℝ))
  have hV : 0 ≤ V := prod_nonneg (fun p hp => sub_nonneg.mpr (hg p hp).2.le)
  have htail : 0 ≤ (ε ^ 8)⁻¹ * Real.exp (6 * K + 2) *
      Real.log Q ^ (-(1 / 3 : ℝ)) :=
    mul_nonneg (by positivity) (Real.rpow_nonneg (Real.log_pos (by linarith)).le _)
  have hT : 0 ≤ T := add_nonneg hε.le htail
  have hεT : ε ≤ T := le_add_of_nonneg_right htail
  have hTD : TD ≤ 2 * T := outerInternalLevel_error (by linarith) hε hε8
  have hCiC : 2 * Ci + Cs ≤ C := by dsimp [C]; linarith
  have hCeC : 2 * Ce ≤ C := by dsimp [C]; linarith
  have hAC : 2 * A ≤ C := by dsimp [C]; linarith
  change 4 ≤ D ∧
    V * (jr1965f (Real.log Q / Real.log z) - C * T) ≤
      outerDensity false P D ε z (primeDensity ω) ∧
    outerDensity true P D ε z (primeDensity ω) ≤
      V * (jr1965F (Real.log Q / Real.log z) + C * T)
  refine ⟨hD4, ?_⟩
  rw [outerDensity_eq false P hP, outerDensity_eq true P hP]
  by_cases hzD : z ≤ Real.sqrt D
  · simp only [hzD, ite_true]
    have hden := hi D hDiD P hP ω hω hg z hz hzD
      (fun p hp => hcut p (mem_sdiff.mp hp).1) K hK hdim
    have hshift := hs ε hε hε8 (Real.log D / Real.log z)
      (sieve_coordinate_ge_two (by linarith) hz hzD)
    have hcoord : Real.log Q / Real.log z =
        (1 + ε + ε ^ 9) * (Real.log D / Real.log z) :=
      outerInternalLevel_coordinate (by linarith) hε hε8
    rw [← hcoord] at hshift
    have herror : Ci * TD + Cs * ε ≤ C * T := by
      nlinarith only [mul_le_mul_of_nonneg_left hTD hCi.le,
        mul_le_mul_of_nonneg_left hεT hCs.le,
        mul_le_mul_of_nonneg_right hCiC hT]
    have hpay := mul_le_mul_of_nonneg_left herror hV
    have hfl := mul_le_mul_of_nonneg_left hshift.2 hV
    have hfu := mul_le_mul_of_nonneg_left hshift.1 hV
    change V * (jr1965f (Real.log D / Real.log z) - Ci * TD) ≤ _ ∧
      _ ≤ V * (jr1965F (Real.log D / Real.log z) + Ci * TD) at hden
    constructor
    · nlinarith only [hden.1, hpay, hfl]
    · nlinarith only [hden.2, hpay, hfu]
  · simp only [hzD, ite_false, Bool.false_eq_true, ite_true]
    have hedge : Real.sqrt D < z := lt_of_not_ge hzD
    have hcoord := outer_edge_coordinate (by linarith : 1 < Q) hε hε8 hz hzQ hedge
    have hlow := CoordinateShift.lower_edge_le hε hε8 hcoord.1 hcoord.2.le
    change jr1965f (Real.log Q / Real.log z) ≤ 2 * A * ε at hlow
    have hlowpay : jr1965f (Real.log Q / Real.log z) ≤ C * T := by
      nlinarith only [hlow, mul_le_mul_of_nonneg_left hεT (by positivity : 0 ≤ 2 * A),
        mul_le_mul_of_nonneg_right hAC hT]
    refine ⟨mul_nonpos_of_nonneg_of_nonpos hV (sub_nonpos.mpr hlowpay), ?_⟩
    have hupper := he D hDeD P hP ω hω hg K hK hdim z hedge
      (by simpa only [hlevel] using hzQ) hcut
    rw [hlevel] at hupper
    change signedFamilyDensity true (outerEdgePrimes P D) D ε
      (geometricSieveLabel D ε) (primeDensity ω) ≤
        V * (jr1965F (Real.log Q / Real.log z) + Ce * TD) at hupper
    have herror : Ce * TD ≤ C * T := by
      nlinarith only [mul_le_mul_of_nonneg_left hTD hCe.le,
        mul_le_mul_of_nonneg_right hCeC hT]
    exact hupper.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl herror) hV)

end MathlibNt.SieveTheory.LiLiuPrereqWF

end

section

-- Source: MathlibNt.SieveTheory.LiLiuFouvryG9ExtendedUpper

namespace MathlibNt.SieveTheory.LiLiuPrereqWF.G9ExtendedUpper

open Finset ArithmeticFunction SmallRosser

open JurkatRichert1965ChenGammaOneQOne

theorem exists_outerFamilyDensity_upper_extended :
    ∃ C : ℝ, 0 < C ∧ ∀ ε : ℝ, 0 < ε → ε < 1 / 8 →
      ∃ Q₀ : ℝ, 4 ≤ Q₀ ∧ ∀ Q : ℝ, Q₀ ≤ Q →
        ∀ P : Finset ℕ, (∀ p ∈ P, p.Prime) →
          ∀ ω : ArithmeticFunction ℝ, ω.IsMultiplicative →
            (∀ p ∈ P, 0 ≤ ω p / (p : ℝ) ∧ ω p / (p : ℝ) < 1) →
            ∀ z : ℝ, 2 ≤ z → z ≤ Q ^ (2 : ℕ) → (∀ p ∈ P, (p : ℝ) < z) →
              ∀ K : ℝ, 0 ≤ K → DimensionOneProductBound P (primeDensity ω) K →
                outerDensity true P (outerInternalLevel Q ε) ε z (primeDensity ω) ≤
                  (∏ p ∈ P, (1 - ω p / (p : ℝ))) *
                    (jr1965F (Real.log Q / Real.log z) +
                      C * (ε + (ε ^ 8)⁻¹ * Real.exp (6 * K + 2) *
                        Real.log Q ^ (-(1 / 3 : ℝ)))) := by
  obtain ⟨Co, hCo, ho⟩ := exists_outerFamilyDensity_ff
  obtain ⟨Ce, hCe, he⟩ := exists_signedFamilyDensity_upper_extended
  let C := Co + 2 * Ce
  refine ⟨C, by dsimp [C]; positivity, ?_⟩
  intro ε hε hε8
  obtain ⟨Qo, hQo, ho⟩ := ho ε hε hε8
  obtain ⟨De, hDe, he⟩ := he ε hε hε8
  refine ⟨max Qo (De ^ (1 + ε + ε ^ 9)), hQo.trans (le_max_left _ _), ?_⟩
  intro Q hQ P hP ω hω hg z hz hzQ hcut K hK hdim
  have hQoQ : Qo ≤ Q := (le_max_left _ _).trans hQ
  have hDeQ : De ^ (1 + ε + ε ^ 9) ≤ Q := (le_max_right _ _).trans hQ
  have hQ4 : 4 ≤ Q := hQo.trans hQoQ
  let D := outerInternalLevel Q ε
  let V := ∏ p ∈ P, (1 - ω p / (p : ℝ))
  let T := ε + (ε ^ 8)⁻¹ * Real.exp (6 * K + 2) * Real.log Q ^ (-(1 / 3 : ℝ))
  let TD := ε + (ε ^ 8)⁻¹ * Real.exp (6 * K + 2) * Real.log D ^ (-(1 / 3 : ℝ))
  have hV : 0 ≤ V := prod_nonneg (fun p hp => sub_nonneg.mpr (hg p hp).2.le)
  have hlogQ : 0 < Real.log Q := Real.log_pos (by linarith)
  have hT : 0 ≤ T := by dsimp [T]; positivity
  change outerDensity true P D ε z (primeDensity ω) ≤
    V * (jr1965F (Real.log Q / Real.log z) + C * T)
  by_cases hzroot : z ≤ Real.sqrt Q
  · have hold := (ho Q hQoQ P hP ω hω hg z hz hzroot hcut K hK hdim).2.2
    change outerDensity true P D ε z (primeDensity ω) ≤
      V * (jr1965F (Real.log Q / Real.log z) + Co * T) at hold
    apply hold.trans
    apply mul_le_mul_of_nonneg_left _ hV
    apply add_le_add_right
    exact mul_le_mul_of_nonneg_right (by dsimp [C]; linarith) hT
  · have hD : De ≤ D := outerInternalLevel_ge_threshold (by linarith) hε hε8 hDeQ
    have hD4 : 4 ≤ D := hDe.trans hD
    have hlevel : D ^ (1 + ε + ε ^ 9) = Q :=
      outerInternalLevel_level (by linarith) hε hε8
    have hDleQ : D ≤ Q := by
      rw [← hlevel]
      simpa only [Real.rpow_one] using
        Real.rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ D)
          (CoordinateShift.scale_bounds hε hε8).1
    have hzD : Real.sqrt D < z :=
      (Real.sqrt_le_sqrt hDleQ).trans_lt (lt_of_not_ge hzroot)
    have hupper := he D hD P hP ω hω hg K hK hdim z hzD
      (by simpa only [hlevel] using hzQ) hcut
    rw [hlevel] at hupper
    have hTD : TD ≤ 2 * T := outerInternalLevel_error (by linarith) hε hε8
    have hconst : 2 * Ce ≤ C := by dsimp [C]; linarith
    have herror : Ce * TD ≤ C * T := by
      nlinarith only [mul_le_mul_of_nonneg_left hTD hCe.le,
        mul_le_mul_of_nonneg_right hconst hT]
    rw [outerDensity_eq true P hP]
    simp only [not_le.mpr hzD, ite_false, ite_true]
    change signedFamilyDensity true (outerEdgePrimes P D) D ε
      (geometricSieveLabel D ε) (primeDensity ω) ≤
        V * (jr1965F (Real.log Q / Real.log z) + Ce * TD) at hupper
    exact hupper.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl herror) hV)

end MathlibNt.SieveTheory.LiLiuPrereqWF.G9ExtendedUpper

end

section

-- Source: MathlibNt.SieveTheory.LiLiuFouvryG9ProgressionDensity

namespace MathlibNt.SieveTheory.LiLiuPrereqWF

open Finset ArithmeticFunction SmallRosser

open scoped Classical

noncomputable def progressionOmega (v : ℕ) : ArithmeticFunction ℝ :=
  ⟨fun n => (n : ℝ) * progressionDensity v n, by simp⟩

@[simp] theorem progressionOmega_apply (v n : ℕ) :
    progressionOmega v n = (n : ℝ) * progressionDensity v n := rfl

theorem progressionOmega_isMultiplicative (v : ℕ) :
    (progressionOmega v).IsMultiplicative := by
  refine ⟨?_, ?_⟩
  · simp [progressionOmega, progressionDensity]
  · intro m n hmn
    change ((m * n : ℕ) : ℝ) *
        (if (m * n).Coprime v then ((m * n).totient : ℝ)⁻¹ else 0) =
      ((m : ℝ) * (if m.Coprime v then (m.totient : ℝ)⁻¹ else 0)) *
      ((n : ℝ) * (if n.Coprime v then (n.totient : ℝ)⁻¹ else 0))
    simp only [Nat.totient_mul hmn, Nat.coprime_mul_iff_left, Nat.cast_mul]
    split_ifs <;> simp_all [mul_inv_rev]
    ring

@[simp] theorem primeDensity_progressionOmega_apply (v n : ℕ) :
    primeDensity (progressionOmega v) n = progressionDensity v n := by
  by_cases hn : n = 0
  · subst n
    simp
  · rw [primeDensity_apply, progressionOmega_apply]
    exact mul_div_cancel_left₀ _ (by exact_mod_cast hn)

@[simp] theorem primeDensity_progressionOmega (v : ℕ) :
    primeDensity (progressionOmega v) = progressionDensity v := by
  ext n
  exact primeDensity_progressionOmega_apply v n

theorem progressionDensity_prime (v : ℕ) {p : ℕ} (hp : p.Prime) :
    progressionDensity v p = if p.Coprime v then 1 / ((p : ℝ) - 1) else 0 := by
  change (if p.Coprime v then (p.totient : ℝ)⁻¹ else 0) = _
  rw [Nat.totient_prime hp, Nat.cast_sub hp.one_le]
  simp [one_div]

theorem progressionDensity_prime_nonneg_lt_one (v : ℕ) {p : ℕ}
    (hp : p.Prime) (hp2 : 2 < p) :
    0 ≤ progressionDensity v p ∧ progressionDensity v p < 1 := by
  rw [progressionDensity_prime v hp]
  have hp2r : (2 : ℝ) < p := by exact_mod_cast hp2
  split_ifs
  · constructor
    · exact div_nonneg (by norm_num) (by linarith)
    · apply (div_lt_one (by linarith : 0 < (p : ℝ) - 1)).mpr
      linarith
  · norm_num

theorem progressionOmega_prime_nonneg_lt_one (v : ℕ) {p : ℕ}
    (hp : p.Prime) (hp2 : 2 < p) :
    0 ≤ progressionOmega v p / (p : ℝ) ∧
      progressionOmega v p / (p : ℝ) < 1 := by
  change 0 ≤ primeDensity (progressionOmega v) p ∧
    primeDensity (progressionOmega v) p < 1
  simpa only [primeDensity_progressionOmega_apply] using
    progressionDensity_prime_nonneg_lt_one v hp hp2

end MathlibNt.SieveTheory.LiLiuPrereqWF

end

section

-- Source: MathlibNt.SieveTheory.LiLiuFouvryG9ProgressionDensityDimension

namespace MathlibNt.SieveTheory.LiLiuPrereqWF

open Finset ArithmeticFunction SmallRosser

open scoped Classical

theorem exists_progressionDensity_dimensionOneProductBound :
    ∃ K : ℝ, 1 < K ∧ ∀ (v : ℕ) (P : Finset ℕ),
      (∀ p ∈ P, p.Prime ∧ 2 < p) →
        DimensionOneProductBound P (progressionDensity v) K := by
  obtain ⟨K, hK, hinterval⟩ :=
    MertensTheorem.exists_goldbach_inverse_interval_bound
  refine ⟨K, hK, ?_⟩
  intro v P hP w z hw hwz
  let T := P.filter (fun p : ℕ => p.Prime ∧ w ≤ (p : ℝ) ∧ (p : ℝ) < z)
  let S := T.filter (fun p => p.Coprime v)
  have hS : ∀ p ∈ S, p.Prime ∧ 2 < p := by
    intro p hp
    exact hP p (mem_filter.mp (mem_filter.mp hp).1).1
  have hSinterval : ∀ p ∈ S, w ≤ (p : ℝ) ∧ (p : ℝ) < z := by
    intro p hp
    exact (mem_filter.mp (mem_filter.mp hp).1).2.2
  have heq : (∏ p ∈ T, (1 - progressionDensity v p)⁻¹) =
      ∏ p ∈ S, (1 - 1 / ((p : ℝ) - 1))⁻¹ := by
    change _ = ∏ p ∈ T.filter (fun p => p.Coprime v), _
    conv_rhs => rw [prod_filter]
    apply prod_congr rfl
    intro p hp
    rw [progressionDensity_prime v (hP p (mem_filter.mp hp).1).1]
    split_ifs <;> simp
  change (∏ p ∈ T, (1 - progressionDensity v p)⁻¹) ≤ _
  rw [heq]
  exact hinterval S hS w z hw hwz.le hSinterval

theorem exists_progressionOmega_dimensionOneProductBound :
    ∃ K : ℝ, 1 < K ∧ ∀ (v : ℕ) (P : Finset ℕ),
      (∀ p ∈ P, p.Prime ∧ 2 < p) →
        DimensionOneProductBound P (primeDensity (progressionOmega v)) K := by
  simpa only [primeDensity_progressionOmega] using
    exists_progressionDensity_dimensionOneProductBound

end MathlibNt.SieveTheory.LiLiuPrereqWF

end

section

-- Source: MathlibNt.SieveTheory.LiLiuFouvryG9EulerCorrection

namespace MathlibNt.SieveTheory.LiLiuPrereqWF

open Finset

open scoped Classical

noncomputable def g9BaseEuler (P : Finset ℕ) : ℝ :=
  ∏ p ∈ P, (1 - 1 / ((p : ℝ) - 1))

theorem g9_euler_factor_payment {x L : ℝ} (hL : 4 ≤ L) (hx : L ≤ x) :
    1 ≤ (1 - 1 / (x - 1)) * (1 + 1 / (L - 2)) := by
  have hx1 : 0 < x - 1 := by linarith
  have hL2 : 0 < L - 2 := by linarith
  rw [show 1 - 1 / (x - 1) = (x - 2) / (x - 1) by field_simp; ring,
    show 1 + 1 / (L - 2) = (L - 1) / (L - 2) by field_simp; ring,
    div_mul_div_comm]
  apply (le_div_iff₀ (mul_pos hx1 hL2)).mpr
  nlinarith

theorem g9_baseEuler_nonneg (P : Finset ℕ) (hP : ∀ p ∈ P, 2 < p) :
    0 ≤ g9BaseEuler P := by
  apply prod_nonneg
  intro p hp
  have hpr : (2 : ℝ) < p := by exact_mod_cast hP p hp
  have : 1 / ((p : ℝ) - 1) ≤ 1 :=
    (div_le_one (by linarith)).mpr (by linarith)
  linarith

theorem g9_baseEuler_erase_le (P : Finset ℕ) (hP : ∀ p ∈ P, 2 < p)
    (q : ℕ) {L : ℝ} (hL : 4 ≤ L) (hq : L ≤ (q : ℝ)) :
    g9BaseEuler (P.erase q) ≤ g9BaseEuler P * (1 + 1 / (L - 2)) := by
  have hC : 1 ≤ 1 + 1 / (L - 2) := by
    have : 0 ≤ 1 / (L - 2) := div_nonneg zero_le_one (by linarith)
    linarith
  by_cases hqP : q ∈ P
  · have he : g9BaseEuler P = g9BaseEuler (P.erase q) *
        (1 - 1 / ((q : ℝ) - 1)) := (prod_erase_mul P _ hqP).symm
    rw [he, mul_assoc]
    exact le_mul_of_one_le_right
      (g9_baseEuler_nonneg _ (fun p hp => hP p (mem_of_mem_erase hp)))
      (g9_euler_factor_payment hL hq)
  · rw [erase_eq_of_notMem hqP]
    exact le_mul_of_one_le_right (g9_baseEuler_nonneg P hP) hC

theorem g9_euler_three_primes_exact (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime) {n s t : ℕ}
    (hn : n.Prime) (hs : s.Prime) (ht : t.Prime) :
    (∏ p ∈ P, (1 - progressionDensity (n * (s * t)) p)) =
      g9BaseEuler (((P.erase n).erase s).erase t) := by
  have he : ((P.erase n).erase s).erase t =
      P.filter (fun p => p.Coprime (n * (s * t))) := by
    ext p
    simp only [mem_erase, mem_filter, Nat.coprime_mul_iff_right]
    by_cases hp : p ∈ P
    · simp only [hp, and_true, true_and, Nat.coprime_primes (hP p hp) hn,
        Nat.coprime_primes (hP p hp) hs, Nat.coprime_primes (hP p hp) ht]
      tauto
    · simp [hp]
  rw [g9BaseEuler, he, prod_filter]
  apply prod_congr rfl
  intro p hp
  rw [progressionDensity_prime _ (hP p hp)]
  split_ifs <;> simp

theorem g9_euler_three_primes_le (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime ∧ 2 < p) {n s t : ℕ}
    (hn : n.Prime) (hs : s.Prime) (ht : t.Prime)
    {L : ℝ} (hL : 4 ≤ L) (hnL : L ≤ (n : ℝ))
    (hsL : L ≤ (s : ℝ)) (htL : L ≤ (t : ℝ)) :
    (∏ p ∈ P, (1 - progressionDensity (n * (s * t)) p)) ≤
      g9BaseEuler P * (1 + 1 / (L - 2)) ^ 3 := by
  rw [g9_euler_three_primes_exact P (fun p hp => (hP p hp).1) hn hs ht]
  have hP2 : ∀ p ∈ P, 2 < p := fun p hp => (hP p hp).2
  have hPn : ∀ p ∈ P.erase n, 2 < p := fun p hp => hP2 p (mem_of_mem_erase hp)
  have hPns : ∀ p ∈ (P.erase n).erase s, 2 < p :=
    fun p hp => hPn p (mem_of_mem_erase hp)
  have hC : 0 ≤ 1 + 1 / (L - 2) := by
    have : 0 ≤ 1 / (L - 2) := div_nonneg zero_le_one (by linarith)
    linarith
  calc
    _ ≤ g9BaseEuler ((P.erase n).erase s) * (1 + 1 / (L - 2)) :=
      g9_baseEuler_erase_le _ hPns t hL htL
    _ ≤ (g9BaseEuler (P.erase n) * (1 + 1 / (L - 2))) *
        (1 + 1 / (L - 2)) :=
      mul_le_mul_of_nonneg_right (g9_baseEuler_erase_le _ hPn s hL hsL) hC
    _ ≤ ((g9BaseEuler P * (1 + 1 / (L - 2))) * (1 + 1 / (L - 2))) *
        (1 + 1 / (L - 2)) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (g9_baseEuler_erase_le P hP2 n hL hnL) hC) hC
    _ = _ := by ring

theorem g9_weighted_euler_three_primes_le (P U V : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime ∧ 2 < p) (α β : ℕ → ℝ)
    (hα0 : ∀ m ∈ U, 0 ≤ α m) (hβ0 : ∀ n ∈ V, 0 ≤ β n)
    {L : ℝ} (hL : 4 ≤ L)
    (hα : ∀ m ∈ U, α m ≠ 0 → ∃ s t : ℕ,
      s.Prime ∧ t.Prime ∧ m = s * t ∧ L ≤ (s : ℝ) ∧ L ≤ (t : ℝ))
    (hβ : ∀ n ∈ V, β n ≠ 0 → n.Prime ∧ L ≤ (n : ℝ)) :
    (∑ m ∈ U, ∑ n ∈ V, α m * β n *
      (∏ p ∈ P, (1 - progressionDensity (m * n) p))) ≤
      g9BaseEuler P * (1 + 1 / (L - 2)) ^ 3 *
        (∑ m ∈ U, ∑ n ∈ V, α m * β n) := by
  rw [mul_sum]
  apply sum_le_sum
  intro m hm
  rw [mul_sum]
  apply sum_le_sum
  intro n hn
  by_cases ham : α m = 0
  · simp [ham]
  by_cases hbn : β n = 0
  · simp [hbn]
  obtain ⟨s, t, hs, ht, hme, hsL, htL⟩ := hα m hm ham
  obtain ⟨hnp, hnL⟩ := hβ n hn hbn
  have he := g9_euler_three_primes_le P hP hnp hs ht hL hnL hsL htL
  rw [← hme, Nat.mul_comm n m] at he
  simpa only [mul_comm (g9BaseEuler P * (1 + 1 / (L - 2)) ^ 3)] using
    mul_le_mul_of_nonneg_left he (mul_nonneg (hα0 m hm) (hβ0 n hn))

end MathlibNt.SieveTheory.LiLiuPrereqWF

end

section

-- Source: MathlibNt.SieveTheory.LiLiuFouvryG9ProductFibreActual

open Finset

open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

namespace MathlibNt.SieveTheory.LiLiuOnePlusOneNine.GoldbachBig

theorem fouvryG9_prime_copN_beta_bounds (N n : ℕ) :
    0 ≤ (if n.Coprime N then primeSWBeta n else 0) ∧
    (if n.Coprime N then primeSWBeta n else 0) ≤ (fouvryTau 1 n : ℝ) := by
  classical
  by_cases hc : n.Coprime N
  · simp only [ite_eq_left hc]
    by_cases hp : n.Prime
    · simp [primeSWBeta, hp, fouvryTau, ArithmeticFunction.zeta_apply, hp.ne_zero]
    · simp [primeSWBeta, hp]
  · simp [hc]

end MathlibNt.SieveTheory.LiLiuOnePlusOneNine.GoldbachBig

end
