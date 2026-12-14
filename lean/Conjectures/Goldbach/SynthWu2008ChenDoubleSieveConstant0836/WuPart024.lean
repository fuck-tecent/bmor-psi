import Mathlib
import Conjectures.Goldbach.SynthWu2008ChenDoubleSieveConstant0836.WuPart016
import Conjectures.Goldbach.SynthWu2008ChenDoubleSieveConstant0836.WuPart017
import Conjectures.Goldbach.SynthWu2008ChenDoubleSieveConstant0836.WuPart018

-- Adapted from subfish-zhou/goldbach-lean, Apache-2.0.

section

-- Source: MathlibNt.Wu2008DoubleSieve.LocalProductTail

namespace Wu2008DoubleSieve

open Finset Real Filter

open MathlibNt.SieveTheory.SingularSeries

open scoped Topology

noncomputable def localDivisorTail (M y : ℕ) : ℝ :=
  ∏ p ∈ M.primeFactors.filter (fun p => 2 < p ∧ y < p),
    (1 - 1 / ((p : ℝ) - 1))

private theorem wu215_inverse_correction (p : ℕ) (hp : 2 < p) :
    1 - 1 / ((p : ℝ) - 1) = (liuCorrectionFactor p)⁻¹ := by
  have hp' : (2 : ℝ) < p := by exact_mod_cast hp
  unfold liuCorrectionFactor
  field_simp [show (p : ℝ) - 1 ≠ 0 by linarith,
    show (p : ℝ) - 2 ≠ 0 by linarith]
  ring

theorem localDivisorTail_eq_correction_ratio (M y : ℕ) (hM : 0 < M) :
    localDivisorTail M y = liuCorrectionTruncated M y / liuCorrection M := by
  classical
  let S := M.primeFactors.filter (fun p => 2 < p)
  have htr :
      liuCorrectionTruncated M y =
        ∏ p ∈ S.filter (fun p => p ≤ y), liuCorrectionFactor p := by
    unfold liuCorrectionTruncated
    rw [← prod_filter]
    congr 1
    ext p
    simp only [S, mem_filter, mem_range, Nat.mem_primeFactors]
    constructor
    · rintro ⟨⟨hpy, hp, hp2⟩, hpd⟩
      exact ⟨⟨⟨hp, hpd, hM.ne'⟩, hp2⟩, by omega⟩
    · rintro ⟨⟨⟨hp, hpd, _⟩, hp2⟩, hpy⟩
      exact ⟨⟨by omega, hp, hp2⟩, hpd⟩
  have htail :
      localDivisorTail M y =
        (∏ p ∈ S.filter (fun p => ¬p ≤ y), liuCorrectionFactor p)⁻¹ := by
    rw [← prod_inv_distrib]
    unfold localDivisorTail
    have hsets :
        M.primeFactors.filter (fun p => 2 < p ∧ y < p) =
          S.filter (fun p => ¬p ≤ y) := by
      ext p
      simp [S, and_assoc]
    rw [hsets]
    apply prod_congr rfl
    intro p hp
    exact wu215_inverse_correction p (mem_filter.mp (mem_filter.mp hp).1).2
  have hfactor :
      liuCorrection M =
        liuCorrectionTruncated M y *
          ∏ p ∈ S.filter (fun p => ¬p ≤ y), liuCorrectionFactor p := by
    rw [htr, prod_filter_mul_prod_filter_not]
    rfl
  rw [htail, hfactor]
  field_simp [ne_of_gt (liuCorrectionTruncated_pos M y)]

private theorem wu215_one_sub_prod_le_sum (S : Finset ℕ) (f : ℕ → ℝ)
    (hf : ∀ p ∈ S, 0 ≤ f p ∧ f p ≤ 1) :
    1 - ∏ p ∈ S, (1 - f p) ≤ ∑ p ∈ S, f p := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert p S hp ih =>
    have hp' := hf p (mem_insert_self p S)
    have hf' : ∀ q ∈ S, 0 ≤ f q ∧ f q ≤ 1 :=
      fun q hq => hf q (mem_insert_of_mem hq)
    have hprod : ∏ q ∈ S, (1 - f q) ≤ 1 :=
      prod_le_one₀ (fun q hq => sub_nonneg.mpr (hf' q hq).2)
        (fun q hq => sub_le_self _ (hf' q hq).1)
    rw [prod_insert hp, sum_insert hp]
    have := ih hf'
    nlinarith

theorem localDivisorTail_pos (M y : ℕ) : 0 < localDivisorTail M y := by
  unfold localDivisorTail
  apply prod_pos
  intro p hp
  rw [wu215_inverse_correction p (mem_filter.mp hp).2.1]
  exact inv_pos.mpr (liuCorrectionFactor_pos (mem_filter.mp hp).2.1)

theorem one_sub_localDivisorTail_le_card (M y : ℕ) (hy : 2 ≤ y) :
    1 - localDivisorTail M y ≤ (M.primeFactors.card : ℝ) / y := by
  classical
  let S := M.primeFactors.filter (fun p => 2 < p ∧ y < p)
  have hpbound (p : ℕ) (hp : p ∈ S) :
      0 ≤ 1 / ((p : ℝ) - 1) ∧ 1 / ((p : ℝ) - 1) ≤ 1 / (y : ℝ) := by
    have hpy : y + 1 ≤ p := (mem_filter.mp hp).2.2
    have hpy' : (y : ℝ) + 1 ≤ p := by exact_mod_cast hpy
    have hy' : (0 : ℝ) < y := by exact_mod_cast (by omega : 0 < y)
    exact ⟨div_nonneg zero_le_one (by linarith),
      one_div_le_one_div_of_le hy' (by linarith)⟩
  calc
    1 - localDivisorTail M y ≤ ∑ p ∈ S, 1 / ((p : ℝ) - 1) := by
      apply wu215_one_sub_prod_le_sum
      intro p hp
      refine ⟨(hpbound p hp).1, (hpbound p hp).2.trans ?_⟩
      exact (div_le_one (by positivity : (0 : ℝ) < y)).mpr
        (by exact_mod_cast (by omega : 1 ≤ y))
    _ ≤ ∑ _p ∈ S, 1 / (y : ℝ) :=
      sum_le_sum fun p hp => (hpbound p hp).2
    _ = (S.card : ℝ) / y := by simp [div_eq_mul_inv]
    _ ≤ (M.primeFactors.card : ℝ) / y := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact_mod_cast card_le_card (filter_subset _ _)

theorem primeFactors_card_mul_log_two_le (M : ℕ) (hM : 0 < M) :
    (M.primeFactors.card : ℝ) * log 2 ≤ log M := by
  have hp : 2 ^ M.primeFactors.card ≤ ∏ p ∈ M.primeFactors, p := by
    calc
      _ = ∏ _p ∈ M.primeFactors, 2 := by simp
      _ ≤ _ := prod_le_prod fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le
  have hpow : (2 : ℝ) ^ M.primeFactors.card ≤ M := by
    exact_mod_cast hp.trans (Nat.le_of_dvd hM (Nat.prod_primeFactors_dvd M))
  have hl := Real.log_le_log (by positivity : (0 : ℝ) < 2 ^ M.primeFactors.card) hpow
  simpa only [Real.log_pow, Nat.cast_commute] using hl

theorem one_sub_localDivisorTail_le_log (M y : ℕ) (hM : 0 < M) (hy : 2 ≤ y) :
    1 - localDivisorTail M y ≤ log M / (log 2 * y) := by
  have hcard :
      (M.primeFactors.card : ℝ) ≤ log M / log 2 :=
    (le_div_iff₀ (Real.log_pos (by norm_num : (1 : ℝ) < 2))).mpr
      (primeFactors_card_mul_log_two_le M hM)
  calc
    _ ≤ (M.primeFactors.card : ℝ) / y := one_sub_localDivisorTail_le_card M y hy
    _ ≤ (log M / log 2) / y := div_le_div_of_nonneg_right hcard (by positivity)
    _ = _ := by ring

theorem liuTruncated_div_wu_eq_tails (M y : ℕ) (hM : 0 < M) :
    liuSingularSeriesTruncated M y / wuSingularSeries M =
      localDivisorTail M y *
        (liuUniversalProductTruncated y / liuUniversalProduct) := by
  rw [wuSingularSeries_eq_liu M hM, liuSingularSeriesTruncated_factorization,
    localDivisorTail_eq_correction_ratio M y hM, liuSingularSeries]
  ring

theorem liuTruncated_relative_lower (M y : ℕ) (hM : 0 < M) (hy : 2 ≤ y) :
    1 - log M / (log 2 * y) ≤
      liuSingularSeriesTruncated M y / wuSingularSeries M := by
  have hU : 1 ≤ liuUniversalProductTruncated y / liuUniversalProduct :=
    (one_le_div liuUniversalProduct_pos).mpr (liuUniversalProduct_le_truncated y)
  rw [liuTruncated_div_wu_eq_tails M y hM]
  have htail := one_sub_localDivisorTail_le_log M y hM hy
  have hmul := mul_le_mul_of_nonneg_left hU (localDivisorTail_pos M y).le
  nlinarith

theorem eventually_liuTruncated_relative_error (η : ℝ) (hη : 0 < η) :
    ∀ᶠ y : ℕ in atTop, ∀ M : ℕ, 0 < M →
      |liuSingularSeriesTruncated M y / wuSingularSeries M - 1| ≤
        η + log M / (log 2 * y) := by
  filter_upwards [eventually_liuSingularSeriesTruncated_le η hη,
    eventually_ge_atTop 2] with y hu hy M hM
  have hpos := wuSingularSeries_pos M hM
  have hlo := liuTruncated_relative_lower M y hM hy
  have hhi :
      liuSingularSeriesTruncated M y / wuSingularSeries M ≤ 1 + η := by
    apply (div_le_iff₀ hpos).mpr
    simpa only [wuSingularSeries_eq_liu M hM] using hu M hM
  have hlog : 0 ≤ log M :=
    Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ M))
  have htail : 0 ≤ log M / (log 2 * y) := by positivity
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem eventually_liuTruncated_relative_error_polynomial
    (B ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ y : ℕ in atTop, ∀ M : ℕ, 0 < M → (M : ℝ) ≤ (y : ℝ) ^ B →
      |liuSingularSeriesTruncated M y / wuSingularSeries M - 1| ≤ ε := by
  have hlim : Tendsto (fun y : ℕ => B * log y / (log 2 * y)) atTop (𝓝 0) := by
    have h := (isLittleO_log_rpow_atTop
      (by norm_num : (0 : ℝ) < 1)).tendsto_div_nhds_zero
    have hnat := h.comp tendsto_natCast_atTop_atTop
    have hscaled := hnat.const_mul (B / log 2)
    simpa only [Real.rpow_one, mul_zero] using
      hscaled.congr (fun y => by simp only [Function.comp_apply, Real.rpow_one]; ring)
  have he := hlim.eventually (gt_mem_nhds (by linarith : (0 : ℝ) < ε / 2))
  filter_upwards [eventually_liuTruncated_relative_error (ε / 2) (by linarith),
    he, eventually_ge_atTop 2] with y hrel hsmall hy M hM hpoly
  have hlog : log M ≤ B * log y := by
    have h := Real.log_le_log (by exact_mod_cast hM) hpoly
    rwa [Real.log_rpow (by positivity : (0 : ℝ) < y)] at h
  have hden : 0 ≤ log 2 * (y : ℝ) := by positivity
  have htail := div_le_div_of_nonneg_right hlog hden
  exact (hrel M hM).trans (by linarith)

end Wu2008DoubleSieve

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.LocalProductReal

namespace Wu2008DoubleSieve

open Finset Real Filter

open MathlibNt.SieveTheory.SingularSeries

open MathlibNt.SieveTheory.MertensTheorem

open scoped Topology

noncomputable def localSievePrimes (M : ℕ) (z : ℝ) : Finset ℕ :=
  (range ⌈z⌉₊).filter (fun p => p.Prime ∧ p.Coprime M)

theorem mem_localSievePrimes (M p : ℕ) (z : ℝ) :
    p ∈ localSievePrimes M z ↔ (p : ℝ) < z ∧ p.Prime ∧ p.Coprime M := by
  simp [localSievePrimes, Nat.lt_ceil]

noncomputable def localSieveProduct (M : ℕ) (z : ℝ) : ℝ :=
  ∏ p ∈ localSievePrimes M z, (1 - 1 / ((p : ℝ) - 1))

theorem localSieveProduct_eq_goldbach (M : ℕ) (z : ℝ) :
    localSieveProduct M z = goldbachSieveProduct M ⌈z⌉₊ := by
  unfold localSieveProduct localSievePrimes goldbachSieveProduct
  congr 1
  ext p
  simp only [mem_filter, mem_range]
  constructor
  · rintro ⟨hpz, hp, hc⟩
    exact ⟨hpz, hp, hp.coprime_iff_not_dvd.mp hc⟩
  · rintro ⟨hpz, hp, hc⟩
    exact ⟨hpz, hp, hp.coprime_iff_not_dvd.mpr hc⟩

noncomputable def localClosedCutoff (z : ℝ) : ℕ := ⌈z⌉₊ - 1

theorem localClosedCutoff_bounds (z : ℝ) (hz : 3 ≤ z) :
    2 ≤ localClosedCutoff z ∧
      (localClosedCutoff z : ℝ) < z ∧
      z ≤ (localClosedCutoff z : ℝ) + 1 := by
  have hc : 2 < ⌈z⌉₊ := Nat.lt_ceil.mpr (by norm_num; linarith)
  have hc1 : 1 ≤ ⌈z⌉₊ := by omega
  have hcast : (localClosedCutoff z : ℝ) = (⌈z⌉₊ : ℝ) - 1 := by
    simp only [localClosedCutoff, Nat.cast_sub hc1, Nat.cast_one]
  refine ⟨by unfold localClosedCutoff; omega, ?_, ?_⟩
  · rw [hcast]
    have := Nat.ceil_lt_add_one (by linarith : 0 ≤ z)
    linarith
  · rw [hcast]
    simpa using (Nat.le_ceil z : z ≤ (⌈z⌉₊ : ℝ))

theorem tendsto_localClosedCutoff :
    Tendsto localClosedCutoff atTop atTop := by
  apply tendsto_atTop.2
  intro n
  filter_upwards [eventually_ge_atTop (max 3 ((n : ℝ) + 1))] with z hz
  have h := localClosedCutoff_bounds z ((le_max_left _ _).trans hz)
  have hn : (n : ℝ) + 1 ≤ z := (le_max_right _ _).trans hz
  exact_mod_cast (show (n : ℝ) ≤ localClosedCutoff z by linarith)

theorem localSieveProduct_identity (M : ℕ) (z : ℝ)
    (hM : Even M) (hz : 3 ≤ z) :
    localSieveProduct M z =
      2 * primeProduct (localClosedCutoff z) *
        liuSingularSeriesTruncated M (localClosedCutoff z) := by
  have hc := (localClosedCutoff_bounds z hz).1
  rw [localSieveProduct_eq_goldbach, sieveProduct_identity M ⌈z⌉₊
    (by unfold localClosedCutoff at hc; omega) hM,
    singularSeriesTruncated_eq_two_mul_liuSingularSeriesTruncated M
      (⌈z⌉₊ - 1) hM hc]
  change _ = 2 * primeProduct (⌈z⌉₊ - 1) *
    liuSingularSeriesTruncated M (⌈z⌉₊ - 1)
  ring

theorem tendsto_mertens_relative :
    Tendsto (fun y : ℕ => primeProduct y * log y / exp (-eulerMascheroniConstant))
      atTop (𝓝 1) := by
  obtain ⟨C, hC⟩ := mertens_product_formula
  have hlog : Tendsto (fun y : ℕ => log (y : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hbound : Tendsto
      (fun y : ℕ => C / exp (-eulerMascheroniConstant) / log y) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hlog
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  apply squeeze_zero' (Eventually.of_forall fun y => norm_nonneg _) _ hbound
  filter_upwards [eventually_ge_atTop 2] with y hy
  have hly : 0 < log (y : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < y))
  have he : 0 < exp (-eulerMascheroniConstant) := exp_pos _
  have hb := mul_le_mul_of_nonneg_right (hC y hy) (div_pos hly he).le
  rw [Real.norm_eq_abs]
  calc
    |primeProduct y * log y / exp (-eulerMascheroniConstant) - 1| =
        |primeProduct y - exp (-eulerMascheroniConstant) / log y| *
          (log y / exp (-eulerMascheroniConstant)) := by
      rw [← abs_of_pos (div_pos hly he), ← abs_mul]
      congr 1
      field_simp
    _ ≤ C / (log y) ^ 2 * (log y / exp (-eulerMascheroniConstant)) := hb
    _ = C / exp (-eulerMascheroniConstant) / log y := by
      field_simp

theorem tendsto_log_div_localClosedCutoff :
    Tendsto (fun z : ℝ => log z / log (localClosedCutoff z : ℝ)) atTop (𝓝 1) := by
  have hlog : Tendsto (fun z : ℝ => log (localClosedCutoff z : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp
      (tendsto_natCast_atTop_atTop.comp tendsto_localClosedCutoff)
  have hupper : Tendsto
      (fun z : ℝ => 1 + log 2 / log (localClosedCutoff z : ℝ)) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.add
      (tendsto_const_nhds.div_atTop hlog : Tendsto
        (fun z : ℝ => log 2 / log (localClosedCutoff z : ℝ)) atTop (𝓝 0))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper
  · filter_upwards [eventually_ge_atTop 3] with z hz
    have hc := localClosedCutoff_bounds z hz
    have hp : (1 : ℝ) < localClosedCutoff z := by exact_mod_cast (by omega : 1 < localClosedCutoff z)
    exact (one_le_div (log_pos hp)).mpr (log_le_log (by linarith) hc.2.1.le)
  · filter_upwards [eventually_ge_atTop 3] with z hz
    have hc := localClosedCutoff_bounds z hz
    have hp : (1 : ℝ) < localClosedCutoff z := by exact_mod_cast (by omega : 1 < localClosedCutoff z)
    have hmul : z ≤ 2 * (localClosedCutoff z : ℝ) := by linarith [hc.2.2]
    have hl := log_le_log (by linarith : 0 < z) hmul
    rw [log_mul (by norm_num) (by positivity)] at hl
    apply (div_le_iff₀ (log_pos hp)).mpr
    have hlogne := ne_of_gt (log_pos hp)
    field_simp
    nlinarith

theorem tendsto_real_mertens_relative :
    Tendsto (fun z : ℝ =>
      primeProduct (localClosedCutoff z) * log z / exp (-eulerMascheroniConstant))
      atTop (𝓝 1) := by
  have h := (tendsto_mertens_relative.comp tendsto_localClosedCutoff).mul
    tendsto_log_div_localClosedCutoff
  simp only [mul_one] at h
  apply h.congr'
  filter_upwards [eventually_ge_atTop 3] with z hz
  have hc := (localClosedCutoff_bounds z hz).1
  have hl : log (localClosedCutoff z : ℝ) ≠ 0 :=
    ne_of_gt (log_pos (by exact_mod_cast (by omega : 1 < localClosedCutoff z)))
  dsimp
  field_simp

private theorem wu216_abs_mul_sub_one_le {a b η : ℝ} (hη : 0 ≤ η) (hη1 : η ≤ 1)
    (ha : |a - 1| ≤ η) (hb : |b - 1| ≤ η) :
    |a * b - 1| ≤ 3 * η := by
  have ha' := abs_le.mp ha
  have habs : |a| ≤ 1 + η := abs_le.mpr ⟨by linarith, by linarith⟩
  calc
    |a * b - 1| = |a * (b - 1) + (a - 1)| := by congr 1; ring
    _ ≤ |a * (b - 1)| + |a - 1| := abs_add_le _ _
    _ = |a| * |b - 1| + |a - 1| := by rw [abs_mul]
    _ ≤ (1 + η) * η + η := by
      exact add_le_add (mul_le_mul habs hb (abs_nonneg _) (by linarith)) ha
    _ ≤ 3 * η := by nlinarith

theorem eventually_localSieveProduct_relative
    (B ε : ℝ) (hB : 0 ≤ B) (hε : 0 < ε) :
    ∀ᶠ z : ℝ in atTop, ∀ M : ℕ, 0 < M → Even M → (M : ℝ) ≤ z ^ B →
      |localSieveProduct M z /
        (2 * exp (-eulerMascheroniConstant) * wuSingularSeries M / log z) - 1| ≤ ε := by
  let η := min 1 (ε / 3)
  have hη : 0 < η := lt_min (by norm_num) (by positivity)
  have hη1 : η ≤ 1 := min_le_left _ _
  have hηε : 3 * η ≤ ε := by have := min_le_right 1 (ε / 3); dsimp [η]; linarith
  have hscalar := tendsto_real_mertens_relative.eventually
    (Metric.ball_mem_nhds 1 hη)
  have htail := eventually_liuTruncated_relative_error_polynomial (2 * B) η hη
  have ht := tendsto_localClosedCutoff.eventually htail
  filter_upwards [hscalar, ht, eventually_ge_atTop 3] with z hs ht hz M hM hEven hpoly
  rw [Real.dist_eq] at hs
  have hc := localClosedCutoff_bounds z hz
  have hcy : (2 : ℝ) ≤ localClosedCutoff z := by exact_mod_cast hc.1
  have hzy : z ≤ (localClosedCutoff z : ℝ) ^ (2 : ℝ) := by
    rw [Real.rpow_two]
    nlinarith [hc.2.2]
  have hpoly' : (M : ℝ) ≤ (localClosedCutoff z : ℝ) ^ (2 * B) := by
    calc
      _ ≤ z ^ B := hpoly
      _ ≤ ((localClosedCutoff z : ℝ) ^ (2 : ℝ)) ^ B :=
        Real.rpow_le_rpow (by linarith) hzy hB
      _ = _ := (Real.rpow_mul (by positivity) 2 B).symm
  have htr := ht M hM hpoly'
  have heq :
      localSieveProduct M z /
          (2 * exp (-eulerMascheroniConstant) * wuSingularSeries M / log z) =
        (primeProduct (localClosedCutoff z) * log z / exp (-eulerMascheroniConstant)) *
          (liuSingularSeriesTruncated M (localClosedCutoff z) / wuSingularSeries M) := by
    rw [localSieveProduct_identity M z hEven hz]
    field_simp
  rw [heq]
  exact (wu216_abs_mul_sub_one_le hη.le hη1 hs.le htr).trans hηε

end Wu2008DoubleSieve

end

section

-- Source: MathlibNt.AnalyticNumberTheory.LargeSieve.PrimitiveGaussFareyExactBridge

namespace AnalyticNumberTheory.LargeSieve

open scoped BigOperators

open Classical

noncomputable section

def primitiveIntervalAmplitude {q : ℕ} (b : ℤ → ℂ) (M : ℤ) (N : ℕ)
    (χ : PrimitiveCharacter q) : ℂ :=
  ∑ n ∈ Finset.Icc (M + 1) (M + N), b n * χ.1 (n : ZMod q)

def reducedAdditiveAmplitude (q : ℕ) (b : ℤ → ℂ) (M : ℤ) (N a : ℕ) : ℂ :=
  ∑ n ∈ Finset.Icc (M + 1) (M + N),
    (charReal ((n : ℝ) * (a : ℝ) / (q : ℝ)) : ℂ) * b n

def primitiveReducedGaussAmplitude {q : ℕ} (b : ℤ → ℂ) (M : ℤ) (N : ℕ)
    (χ : PrimitiveCharacter q) : ℂ :=
  ∑ a ∈ reducedResidues q,
    χ.1⁻¹ (a : ZMod q) * reducedAdditiveAmplitude q b M N a

theorem primitiveIntervalAmplitude_gauss_exact {q : ℕ} [NeZero q]
    (b : ℤ → ℂ) (M : ℤ) (N : ℕ) (χ : PrimitiveCharacter q) :
    gaussSum χ.1⁻¹ (primitiveGaussAddChar q) *
        primitiveIntervalAmplitude b M N χ =
      primitiveReducedGaussAmplitude b M N χ := by
  let χi : PrimitiveCharacter q :=
    ⟨χ.1⁻¹, by
      change χ.1⁻¹.conductor = q
      rw [DirichletCharacter.conductor_inv]
      exact χ.2⟩
  calc
    gaussSum χ.1⁻¹ (primitiveGaussAddChar q) *
        primitiveIntervalAmplitude b M N χ =
      ∑ n ∈ Finset.Icc (M + 1) (M + N),
        b n * (χi.1⁻¹ (n : ZMod q) *
          gaussSum χi.1 (primitiveGaussAddChar q)) := by
            rw [primitiveIntervalAmplitude, Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro n hn
            simp [χi]
            ring
    _ = ∑ n ∈ Finset.Icc (M + 1) (M + N), b n *
          (∑ a ∈ reducedResidues q,
            χi.1 (a : ZMod q) *
              charReal ((n : ℝ) * (a : ℝ) / (q : ℝ))) := by
            apply Finset.sum_congr rfl
            intro n hn
            rw [sum_reducedResidues_eq_invChar_mul_gaussSum χi n]
    _ = ∑ n ∈ Finset.Icc (M + 1) (M + N),
          ∑ a ∈ reducedResidues q,
            b n * (χi.1 (a : ZMod q) *
              charReal ((n : ℝ) * (a : ℝ) / (q : ℝ))) := by
            apply Finset.sum_congr rfl
            intro n hn
            rw [Finset.mul_sum]
    _ = primitiveReducedGaussAmplitude b M N χ := by
            rw [primitiveReducedGaussAmplitude, Finset.sum_comm]
            apply Finset.sum_congr rfl
            intro a ha
            rw [reducedAdditiveAmplitude, Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro n hn
            simp [χi]
            ring

theorem primitiveGaussSquareLedger_exact {q : ℕ} [NeZero q]
    (b : ℤ → ℂ) (M : ℤ) (N : ℕ) :
    (1 / (q.totient : ℝ)) *
        ∑ χ : PrimitiveCharacter q,
          ‖gaussSum χ.1⁻¹ (primitiveGaussAddChar q) *
            primitiveIntervalAmplitude b M N χ‖ ^ 2 =
      (1 / (q.totient : ℝ)) *
        ∑ χ : PrimitiveCharacter q,
          ‖primitiveReducedGaussAmplitude b M N χ‖ ^ 2 := by
  congr 1
  apply Finset.sum_congr rfl
  intro χ hχ
  rw [primitiveIntervalAmplitude_gauss_exact]

theorem weightedPrimitiveSquareLedger_eq_reducedGauss {q : ℕ} [NeZero q]
    (b : ℤ → ℂ) (M : ℤ) (N : ℕ) :
    ((q : ℝ) / (q.totient : ℝ)) *
        ∑ χ : PrimitiveCharacter q,
          ‖primitiveIntervalAmplitude b M N χ‖ ^ 2 =
      (1 / (q.totient : ℝ)) *
        ∑ χ : PrimitiveCharacter q,
          ‖primitiveReducedGaussAmplitude b M N χ‖ ^ 2 := by
  have hφ : (q.totient : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.totient_pos.mpr (NeZero.pos q)).ne'
  calc
    ((q : ℝ) / (q.totient : ℝ)) *
        ∑ χ : PrimitiveCharacter q,
          ‖primitiveIntervalAmplitude b M N χ‖ ^ 2 =
      (1 / (q.totient : ℝ)) *
        ∑ χ : PrimitiveCharacter q,
          ‖gaussSum χ.1⁻¹ (primitiveGaussAddChar q) *
            primitiveIntervalAmplitude b M N χ‖ ^ 2 := by
          rw [Finset.mul_sum, Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro χ hχ
          have hn := primitive_gaussSum_norm_sq
            (⟨χ.1⁻¹, by
              change χ.1⁻¹.conductor = q
              rw [DirichletCharacter.conductor_inv]
              exact χ.2⟩ : PrimitiveCharacter q)
          rw [norm_mul, mul_pow]
          rw [hn]
          field_simp
    _ = _ := primitiveGaussSquareLedger_exact b M N

def PrimitiveReducedBesselDirect (q : ℕ) [NeZero q] : Prop :=
  ∀ c : ℕ → ℂ,
    (∑ χ : PrimitiveCharacter q,
        ‖∑ a ∈ reducedResidues q, c a * χ.1⁻¹ (a : ZMod q)‖ ^ 2) ≤
      (q.totient : ℝ) * ∑ a ∈ reducedResidues q, ‖c a‖ ^ 2

private def wu737_normalizedPrimitiveCharacterVector {q : ℕ} [NeZero q]
    (χ : PrimitiveCharacter q) : EuclideanSpace ℂ (ZMod q) :=
  WithLp.toLp 2 (fun a => ((Real.sqrt (q.totient : ℝ) : ℂ)⁻¹) * χ.1 a)

private lemma wu737_primitiveCharacter_raw_inner {q : ℕ} [NeZero q]
    (χ ψ : PrimitiveCharacter q) :
    (∑ a : ZMod q, inner ℂ (χ.1 a) (ψ.1 a)) =
      if χ = ψ then (q.totient : ℂ) else 0 := by
  rw [show (∑ a : ZMod q, inner ℂ (χ.1 a) (ψ.1 a)) =
      ∑ a : ZMod q, (ψ.1 * χ.1⁻¹) a by
    apply Finset.sum_congr rfl
    intro a ha
    rw [RCLike.inner_apply]
    change ψ.1 a * star (χ.1 a) = _
    rw [MulChar.star_apply', MulChar.mul_apply]]
  split_ifs with h
  · subst ψ
    simp [MulChar.sum_one_eq_card_units, ZMod.card_units_eq_totient]
  · have hne : ψ.1 * χ.1⁻¹ ≠ 1 := by
      intro hp
      apply h
      exact Subtype.ext (mul_inv_eq_one.mp hp).symm
    exact MulChar.sum_eq_zero_of_ne_one hne

private lemma wu737_normalizedPrimitiveCharacterVector_orthonormal
    {q : ℕ} [NeZero q] :
    Orthonormal ℂ (wu737_normalizedPrimitiveCharacterVector (q := q)) := by
  rw [orthonormal_iff_ite]
  intro χ ψ
  calc
    inner ℂ (wu737_normalizedPrimitiveCharacterVector χ)
        (wu737_normalizedPrimitiveCharacterVector ψ) =
        ((Real.sqrt (q.totient : ℝ) : ℂ)⁻¹) ^ 2 *
          ∑ a : ZMod q, inner ℂ (χ.1 a) (ψ.1 a) := by
      rw [PiLp.inner_apply, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro a ha
      simp only [wu737_normalizedPrimitiveCharacterVector, WithLp.ofLp_toLp,
        RCLike.inner_apply]
      rw [map_mul (starRingEnd ℂ)]
      rw [show (starRingEnd ℂ) ((Real.sqrt (q.totient : ℝ) : ℂ)⁻¹) =
          ((Real.sqrt (q.totient : ℝ) : ℂ)⁻¹) by simp]
      ring
    _ = if χ = ψ then 1 else 0 := by
      rw [wu737_primitiveCharacter_raw_inner χ ψ]
      split_ifs with h
      · have hφ : (0 : ℝ) < (q.totient : ℝ) := by
          exact_mod_cast Nat.totient_pos.mpr (NeZero.pos q)
        rw [inv_pow]
        have hs : ((Real.sqrt (q.totient : ℝ) : ℂ) ^ 2) =
            (q.totient : ℂ) := by
          norm_cast
          exact Real.sq_sqrt (le_of_lt hφ)
        rw [hs]
        field_simp [show (q.totient : ℂ) ≠ 0 by exact_mod_cast
          (Nat.totient_pos.mpr (NeZero.pos q)).ne']
      · simp

private def wu737_reducedCoefficientVector {q : ℕ} (c : ℕ → ℂ) :
    EuclideanSpace ℂ (ZMod q) :=
  WithLp.toLp 2 (fun a => if IsUnit a then c a.val else 0)

private lemma wu737_inner_normalizedPrimitiveCharacter_reducedCoefficient
    {q : ℕ} [NeZero q] (c : ℕ → ℂ) (χ : PrimitiveCharacter q) :
    inner ℂ (wu737_normalizedPrimitiveCharacterVector χ) (wu737_reducedCoefficientVector c) =
      ((Real.sqrt (q.totient : ℝ) : ℂ)⁻¹) *
        ∑ a ∈ reducedResidues q, c a * χ.1⁻¹ (a : ZMod q) := by
  rw [PiLp.inner_apply]
  rw [show (∑ a : ZMod q,
      inner ℂ (wu737_normalizedPrimitiveCharacterVector χ a) (wu737_reducedCoefficientVector c a)) =
      ((Real.sqrt (q.totient : ℝ) : ℂ)⁻¹) *
        ∑ a : ZMod q, (if IsUnit a then c a.val else 0) * χ.1⁻¹ a by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a ha
    simp only [wu737_normalizedPrimitiveCharacterVector, wu737_reducedCoefficientVector,
      WithLp.ofLp_toLp, RCLike.inner_apply]
    rw [map_mul (starRingEnd ℂ),
      show (starRingEnd ℂ) ((Real.sqrt (q.totient : ℝ) : ℂ)⁻¹) =
        ((Real.sqrt (q.totient : ℝ) : ℂ)⁻¹) by simp,
      show (starRingEnd ℂ) (χ.1 a) = χ.1⁻¹ a by
        change star (χ.1 a) = χ.1⁻¹ a
        exact MulChar.star_apply' χ.1 a]
    ring]
  rw [sum_zmod_eq_sum_range]
  rw [reducedResidues, Finset.sum_filter]
  apply congrArg
  apply Finset.sum_congr rfl
  intro a ha
  have haval : (a : ZMod q).val = a := by
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt (Finset.mem_range.mp ha)]
  simp only [haval, ZMod.isUnit_iff_coprime, ite_mul, zero_mul]

private lemma wu737_reducedCoefficientVector_norm_sq {q : ℕ} [NeZero q]
    (c : ℕ → ℂ) :
    ‖wu737_reducedCoefficientVector (q := q) c‖ ^ 2 =
      ∑ a ∈ reducedResidues q, ‖c a‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, sum_zmod_eq_sum_range]
  rw [reducedResidues, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro a ha
  have haval : (a : ZMod q).val = a := by
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt (Finset.mem_range.mp ha)]
  simp only [wu737_reducedCoefficientVector, WithLp.ofLp_toLp, haval,
    ZMod.isUnit_iff_coprime]
  split_ifs <;> simp

theorem primitiveReducedBesselDirect (q : ℕ) [NeZero q] :
    PrimitiveReducedBesselDirect q := by
  classical
  intro c
  have h := wu737_normalizedPrimitiveCharacterVector_orthonormal (q := q)
    |>.sum_inner_products_le (s := Finset.univ) (wu737_reducedCoefficientVector c)
  simp_rw [wu737_inner_normalizedPrimitiveCharacter_reducedCoefficient, norm_mul, norm_inv,
    Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
    mul_pow, inv_pow, Real.sq_sqrt (Nat.cast_nonneg q.totient)] at h
  rw [← Finset.mul_sum, wu737_reducedCoefficientVector_norm_sq] at h
  exact (inv_mul_le_iff₀ (Nat.cast_pos.mpr (Nat.totient_pos.mpr (NeZero.pos q)))).mp h

theorem weightedPrimitiveSquareLedger_le_reducedAdditive_of_directBessel
    {q : ℕ} [NeZero q] (hB : PrimitiveReducedBesselDirect q)
    (b : ℤ → ℂ) (M : ℤ) (N : ℕ) :
    ((q : ℝ) / (q.totient : ℝ)) *
        ∑ χ : PrimitiveCharacter q,
          ‖primitiveIntervalAmplitude b M N χ‖ ^ 2 ≤
      ∑ a ∈ reducedResidues q, ‖reducedAdditiveAmplitude q b M N a‖ ^ 2 := by
  rw [weightedPrimitiveSquareLedger_eq_reducedGauss]
  have hφ : (0 : ℝ) < (q.totient : ℝ) := by
    exact_mod_cast Nat.totient_pos.mpr (NeZero.pos q)

  have hgauss :
      (∑ χ : PrimitiveCharacter q, ‖primitiveReducedGaussAmplitude b M N χ‖ ^ 2) ≤
        (q.totient : ℝ) *
          ∑ a ∈ reducedResidues q, ‖reducedAdditiveAmplitude q b M N a‖ ^ 2 := by
    simpa only [primitiveReducedGaussAmplitude, mul_comm] using
      hB (reducedAdditiveAmplitude q b M N)
  calc
    _ ≤ (1 / (q.totient : ℝ)) *
        ((q.totient : ℝ) *
          ∑ a ∈ reducedResidues q, ‖reducedAdditiveAmplitude q b M N a‖ ^ 2) :=
      mul_le_mul_of_nonneg_left hgauss (by positivity)
    _ = _ := by field_simp

theorem reducedAdditiveEnergy_reindex_exact (b : ℤ → ℂ) (M : ℤ) (N Q : ℕ) :
    (∑ q ∈ Finset.Icc 1 Q, ∑ a ∈ reducedResidues q,
        ‖reducedAdditiveAmplitude q b M N a‖ ^ 2) =
      ∑ qa ∈ reducedFareyIndices Q,
        ‖∑ n ∈ Finset.Icc (M + 1) (M + N),
          (charReal ((n : ℝ) * reducedFareyPoint qa) : ℂ) * b n‖ ^ 2 := by
  rw [Finset.sum_sigma']
  refine Finset.sum_bij (fun x _ => (x.1, x.2)) ?_ ?_ ?_ ?_
  · intro x hx
    rcases x with ⟨q, a⟩
    simp only [Finset.mem_sigma] at hx
    rw [mem_reducedFareyIndices]
    rcases Finset.mem_Icc.mp hx.1 with ⟨hq1, hqQ⟩
    rcases mem_reducedResidues.mp hx.2 with ⟨haq, hcop⟩
    exact ⟨hq1, hqQ, haq, hcop⟩
  · intro x hx y hy hxy
    rcases x with ⟨q, a⟩
    rcases y with ⟨r, c⟩
    cases hxy
    rfl
  · intro qa hqa
    rcases qa with ⟨q, a⟩
    rw [mem_reducedFareyIndices] at hqa
    refine ⟨⟨q, a⟩, ?_, rfl⟩
    simp only [Finset.mem_sigma]
    exact ⟨Finset.mem_Icc.mpr ⟨hqa.1, hqa.2.1⟩,
      mem_reducedResidues.mpr ⟨hqa.2.2.1, hqa.2.2.2⟩⟩
  · intro x hx
    rcases x with ⟨q, a⟩
    apply congrArg (fun z : ℂ => ‖z‖ ^ 2)
    unfold reducedAdditiveAmplitude
    apply Finset.sum_congr rfl
    intro n _
    have hphase : (n : ℝ) * (a : ℝ) / (q : ℝ) =
        (n : ℝ) * reducedFareyPoint (q, a) :=
      mul_div_assoc (n : ℝ) (a : ℝ) (q : ℝ)
    rw [hphase]

end

end AnalyticNumberTheory.LargeSieve

end

section

-- Source: MathlibNt.AnalyticNumberTheory.Chen1973.Chen1973Lemma2PrimitiveLargeSieve

namespace AnalyticNumberTheory.LargeSieve

open Classical Finset Set MeasureTheory

open scoped BigOperators Interval

noncomputable section

def chen1973ExponentialSum (a : ℤ → ℝ) (M : ℤ) (N : ℕ) (α : ℝ) : ℂ :=
  ∑ n ∈ Finset.Icc (M + 1) (M + N),
    (a n : ℂ) * charReal ((n : ℝ) * α)

def chen1973CoefficientEnergy (a : ℤ → ℝ) (M : ℤ) (N : ℕ) : ℝ :=
  ∑ n ∈ Finset.Icc (M + 1) (M + N), |a n| ^ 2

private def wu738_chen1973ShiftedExponentialSum (a : ℤ → ℝ) (M : ℤ) (N : ℕ)
    (τ α : ℝ) : ℂ :=
  ∑ n ∈ Finset.Icc (M + 1) (M + N),
    (a n : ℂ) * charReal (((n : ℝ) - τ) * α)

private def wu738_chen1973ShiftedDerivativeSum (a : ℤ → ℝ) (M : ℤ) (N : ℕ)
    (τ α : ℝ) : ℂ :=
  ∑ n ∈ Finset.Icc (M + 1) (M + N),
    (((2 * Real.pi * ((n : ℝ) - τ) : ℝ) : ℂ) * (a n : ℂ)) *
      charReal (((n : ℝ) - τ) * α)

lemma charReal_intervalIntegral_int (k : ℤ) (u : ℝ) :
    (∫ x in u..u + 1, charReal ((k : ℝ) * x)) = if k = 0 then 1 else 0 := by
  by_cases hk : k = 0
  · subst k
    simp [charReal]
  · rw [ite_eq_right hk]
    unfold charReal
    rw [show (fun x : ℝ => Complex.exp ((2 * Real.pi * (((k : ℝ) * x : ℝ) : ℂ)) * Complex.I)) =
        (fun x : ℝ => Complex.exp ((((2 * Real.pi * (k : ℝ) : ℝ) : ℂ) * Complex.I) * x)) by
      funext x
      congr 1
      push_cast
      ring]
    rw [integral_exp_mul_complex]
    · have hkexp :
        Complex.exp ((((2 * Real.pi * (k : ℝ) : ℝ) : ℂ) * Complex.I) * (u + 1)) =
          Complex.exp ((((2 * Real.pi * (k : ℝ) : ℝ) : ℂ) * Complex.I) * u) := by
        rw [show ((((2 * Real.pi * (k : ℝ) : ℝ) : ℂ) * Complex.I) * (u + 1)) =
            ((((2 * Real.pi * (k : ℝ) : ℝ) : ℂ) * Complex.I) * u) +
              (k : ℂ) * (2 * Real.pi * Complex.I) by
              push_cast
              ring,
            Complex.exp_add, Complex.exp_int_mul, Complex.exp_two_pi_mul_I, one_zpow, mul_one]
      simp only [Complex.ofReal_add, Complex.ofReal_one]
      rw [hkexp, sub_self, zero_div]
    · have hkR : (k : ℝ) ≠ 0 := by
        exact_mod_cast hk
      exact mul_ne_zero
        (Complex.ofReal_ne_zero.mpr
          (mul_ne_zero (mul_ne_zero (by norm_num) Real.pi_ne_zero) hkR))
        Complex.I_ne_zero

lemma chen1973_fourier_parseval (s : Finset ℤ) (b : ℤ → ℂ) (u : ℝ) :
    (∫ x in u..u + 1, ‖∑ n ∈ s, b n * charReal ((n : ℝ) * x)‖ ^ 2) =
      ∑ n ∈ s, ‖b n‖ ^ 2 := by
  apply Complex.ofReal_inj.mp
  rw [← intervalIntegral.integral_ofReal]
  push_cast
  rw [intervalIntegral.integral_congr (fun x _ =>
    normSq_sum_eq_sum_mul_star s (fun n => b n * charReal ((n : ℝ) * x)))]
  rw [intervalIntegral.integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro n hn
    rw [intervalIntegral.integral_finsetSum]
    calc
      (∑ m ∈ s, ∫ x in u..u + 1,
          (b n * charReal ((n : ℝ) * x)) *
            star (b m * charReal ((m : ℝ) * x))) =
          ∑ m ∈ s, if n = m then ((‖b n‖ : ℂ) ^ 2) else 0 := by
        apply Finset.sum_congr rfl
        intro m hm
        rw [show (fun x : ℝ =>
            (b n * charReal ((n : ℝ) * x)) * star (b m * charReal ((m : ℝ) * x))) =
            (fun x : ℝ => (b n * star (b m)) *
              charReal (((n - m : ℤ) : ℝ) * x)) by
            funext x
            rw [star_mul]
            calc
              b n * charReal ((n : ℝ) * x) *
                  (star (charReal ((m : ℝ) * x)) * star (b m)) =
                (b n * star (b m)) *
                  (charReal ((n : ℝ) * x) * star (charReal ((m : ℝ) * x))) := by
                    ring
              _ = (b n * star (b m)) * charReal (((n - m : ℤ) : ℝ) * x) := by
                    rw [← charReal_sub]
                    congr 2
                    push_cast
                    ring]
        rw [intervalIntegral.integral_const_mul, charReal_intervalIntegral_int]
        by_cases hnm : n = m
        · subst m
          simp only [sub_self, ite_eq_left, mul_one]
          calc
            b n * star (b n) = (Complex.normSq (b n) : ℂ) := Complex.mul_conj (b n)
            _ = (‖b n‖ : ℂ) ^ 2 := by
              rw [Complex.normSq_eq_norm_sq]
              norm_cast
        · have hsub : n - m ≠ 0 := sub_ne_zero.mpr hnm
          simp [hsub, hnm]
      _ = (‖b n‖ : ℂ) ^ 2 := by
        simp [hn]
    · intro m hm
      apply Continuous.intervalIntegrable
      unfold charReal
      fun_prop
  · intro n hn
    refine continuous_finsetSum _ ?_ |>.intervalIntegrable u (u + 1)
    intro m hm
    unfold charReal
    fun_prop

lemma chen1973_fourier_parseval_shift (s : Finset ℤ) (b : ℤ → ℂ) (τ u : ℝ) :
    (∫ x in u..u + 1, ‖∑ n ∈ s, b n * charReal (((n : ℝ) - τ) * x)‖ ^ 2) =
      ∑ n ∈ s, ‖b n‖ ^ 2 := by

  have hmod (x : ℝ) :
      (∑ n ∈ s, b n * charReal (((n : ℝ) - τ) * x)) =
        charReal (-τ * x) * ∑ n ∈ s, b n * charReal ((n : ℝ) * x) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro n hn
    rw [show ((n : ℝ) - τ) * x = -τ * x + (n : ℝ) * x by ring, charReal_add]
    ring
  have hnorm (x : ℝ) : ‖charReal (-τ * x)‖ = 1 := by
    rw [charReal]
    simpa [mul_comm] using Complex.norm_exp_ofReal_mul_I (-(2 * Real.pi * (τ * x)))
  simp_rw [hmod, norm_mul, hnorm, one_mul]
  exact chen1973_fourier_parseval s b u

private lemma wu738_chen1973ShiftedExponentialSum_eq_modulation
    (a : ℤ → ℝ) (M : ℤ) (N : ℕ) (τ α : ℝ) :
    wu738_chen1973ShiftedExponentialSum a M N τ α =
      (charReal (-τ * α) : ℂ) * chen1973ExponentialSum a M N α := by
  unfold wu738_chen1973ShiftedExponentialSum chen1973ExponentialSum
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro n hn
  unfold charReal
  rw [show (2 * Real.pi * ((((n : ℝ) - τ) * α : ℝ) : ℂ)) * Complex.I =
      (2 * Real.pi * (((-τ * α : ℝ) : ℂ)) * Complex.I) +
        (2 * Real.pi * ((((n : ℝ) * α : ℝ) : ℂ)) * Complex.I) by
          push_cast
          ring,
      Complex.exp_add]
  ring

private lemma wu738_norm_chen1973ShiftedExponentialSum_eq
    (a : ℤ → ℝ) (M : ℤ) (N : ℕ) (τ α : ℝ) :
    ‖wu738_chen1973ShiftedExponentialSum a M N τ α‖ =
      ‖chen1973ExponentialSum a M N α‖ := by
  rw [wu738_chen1973ShiftedExponentialSum_eq_modulation, norm_mul]
  have hnorm : ‖(charReal (-τ * α) : ℂ)‖ = 1 := by
    rw [charReal]
    simpa [mul_comm] using Complex.norm_exp_ofReal_mul_I (-(2 * Real.pi * (τ * α)))
  rw [hnorm, one_mul]

private lemma wu738_hasDerivAt_charReal_mul (c x : ℝ) :
    HasDerivAt (fun y : ℝ => charReal (c * y))
      ((((2 * Real.pi * c : ℝ) : ℂ) * Complex.I) * charReal (c * x)) x := by
  let K : ℂ := ((2 * Real.pi * c : ℝ) : ℂ) * Complex.I
  have hc : HasDerivAt (fun z : ℂ => Complex.exp (K * z))
      (Complex.exp (K * (x : ℂ)) * K) (x : ℂ) := by
    simpa only [id_eq, mul_one] using ((hasDerivAt_id (x : ℂ)).const_mul K).cexp
  simpa [charReal, K, mul_assoc, mul_left_comm, mul_comm] using hc.comp_ofReal

private lemma wu738_hasDerivAt_chen1973ShiftedExponentialSum
    (a : ℤ → ℝ) (M : ℤ) (N : ℕ) (τ x : ℝ) :
    HasDerivAt (wu738_chen1973ShiftedExponentialSum a M N τ)
      (Complex.I * wu738_chen1973ShiftedDerivativeSum a M N τ x) x := by
  unfold wu738_chen1973ShiftedExponentialSum wu738_chen1973ShiftedDerivativeSum
  have h := HasDerivAt.sum (u := Finset.Icc (M + 1) (M + N)) (fun n hn =>
    (wu738_hasDerivAt_charReal_mul ((n : ℝ) - τ) x).const_mul (a n : ℂ))
  have hfun :
      (∑ i ∈ Finset.Icc (M + 1) (M + N), fun y => (a i : ℂ) * charReal (((i : ℝ) - τ) * y)) =
        (fun α => ∑ n ∈ Finset.Icc (M + 1) (M + N), (a n : ℂ) * charReal (((n : ℝ) - τ) * α)) := by
    funext α
    simp
  rw [hfun] at h
  have hd :
      Complex.I * ∑ n ∈ Finset.Icc (M + 1) (M + N),
          (((2 * Real.pi * ((n : ℝ) - τ) : ℝ) : ℂ) * (a n : ℂ)) *
            charReal (((n : ℝ) - τ) * x) =
        ∑ n ∈ Finset.Icc (M + 1) (M + N),
          (a n : ℂ) *
            ((((2 * Real.pi * ((n : ℝ) - τ) : ℝ) : ℂ) * Complex.I) *
              charReal (((n : ℝ) - τ) * x)) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro n hn
    ring
  rw [hd]
  exact h

private lemma wu738_continuous_chen1973ShiftedExponentialSum
    (a : ℤ → ℝ) (M : ℤ) (N : ℕ) (τ : ℝ) :
    Continuous (wu738_chen1973ShiftedExponentialSum a M N τ) := by
  unfold wu738_chen1973ShiftedExponentialSum
  refine continuous_finsetSum _ ?_
  intro n hn
  unfold charReal
  fun_prop

private lemma wu738_continuous_chen1973ShiftedDerivativeSum
    (a : ℤ → ℝ) (M : ℤ) (N : ℕ) (τ : ℝ) :
    Continuous (wu738_chen1973ShiftedDerivativeSum a M N τ) := by
  unfold wu738_chen1973ShiftedDerivativeSum
  refine continuous_finsetSum _ ?_
  intro n hn
  unfold charReal
  fun_prop

private def wu738_chen1973Center (M : ℤ) (N : ℕ) : ℝ :=
  (M : ℝ) + ((N : ℝ) + 1) / 2

private lemma wu738_abs_sub_chen1973Center_le
    {M n : ℤ} {N : ℕ} (hn : n ∈ Finset.Icc (M + 1) (M + N)) :
    |(n : ℝ) - wu738_chen1973Center M N| ≤ (N : ℝ) / 2 := by
  rcases Finset.mem_Icc.mp hn with ⟨hnl, hnu⟩
  have hnlR : (M : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hnl
  have hnuR : (n : ℝ) ≤ (M : ℝ) + N := by exact_mod_cast hnu
  dsimp [wu738_chen1973Center]
  rw [abs_le]
  constructor <;> linarith [hnlR, hnuR]

private lemma wu738_chen1973_shiftedDerivative_energy_le
    (a : ℤ → ℝ) (M : ℤ) (N : ℕ) (u : ℝ) :
    (∫ x in u..u + 1,
        ‖wu738_chen1973ShiftedDerivativeSum a M N (wu738_chen1973Center M N) x‖ ^ 2) ≤
      (Real.pi * (N : ℝ)) ^ 2 * chen1973CoefficientEnergy a M N := by
  let τ : ℝ := wu738_chen1973Center M N
  let s : Finset ℤ := Finset.Icc (M + 1) (M + N)
  have hparse :
      (∫ x in u..u + 1, ‖wu738_chen1973ShiftedDerivativeSum a M N τ x‖ ^ 2) =
        ∑ n ∈ s, ‖(((2 * Real.pi * ((n : ℝ) - τ) : ℝ) : ℂ) * (a n : ℂ))‖ ^ 2 := by
    simpa [wu738_chen1973ShiftedDerivativeSum, s, τ] using
    chen1973_fourier_parseval_shift s
      (fun n => (((2 * Real.pi * ((n : ℝ) - τ) : ℝ) : ℂ) * (a n : ℂ))) τ u
  rw [hparse]
  have hsum :
      (∑ n ∈ s, ‖(((2 * Real.pi * ((n : ℝ) - τ) : ℝ) : ℂ) * (a n : ℂ))‖ ^ 2) ≤
        ∑ n ∈ s, (Real.pi * (N : ℝ)) ^ 2 * ‖(a n : ℂ)‖ ^ 2 := by
    apply Finset.sum_le_sum
    intro n hn
    have hcenter : |(n : ℝ) - τ| ≤ (N : ℝ) / 2 := by
      simpa [τ, s] using wu738_abs_sub_chen1973Center_le (M := M) (N := N) hn
    have hcoef :
        ‖(((2 * Real.pi * ((n : ℝ) - τ) : ℝ) : ℂ) * (a n : ℂ))‖ ≤
          Real.pi * (N : ℝ) * ‖(a n : ℂ)‖ := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have hfac : |2 * Real.pi * ((n : ℝ) - τ)| ≤ Real.pi * (N : ℝ) := by
        calc
          |2 * Real.pi * ((n : ℝ) - τ)| = (2 * Real.pi) * |(n : ℝ) - τ| := by
            rw [abs_mul, abs_mul, abs_of_nonneg (by positivity), abs_of_nonneg Real.pi_pos.le]
          _ ≤ Real.pi * (N : ℝ) := by
            nlinarith [hcenter, Real.pi_pos]
      exact mul_le_mul_of_nonneg_right hfac (norm_nonneg ((a n : ℂ)))
    have hnonneg :
        0 ≤ Real.pi * (N : ℝ) * ‖(a n : ℂ)‖ := by positivity
    calc
      ‖(((2 * Real.pi * ((n : ℝ) - τ) : ℝ) : ℂ) * (a n : ℂ))‖ ^ 2
          ≤ (Real.pi * (N : ℝ) * ‖(a n : ℂ)‖) ^ 2 := by
              nlinarith [hcoef, norm_nonneg ((((2 * Real.pi * ((n : ℝ) - τ) : ℝ) : ℂ) * (a n : ℂ))), hnonneg]
      _ = (Real.pi * (N : ℝ)) ^ 2 * ‖(a n : ℂ)‖ ^ 2 := by ring
  refine hsum.trans ?_
  rw [← Finset.mul_sum]
  gcongr
  simp [s, chen1973CoefficientEnergy, Real.norm_eq_abs]

private lemma wu738_local_norm_sq_le_average_add_cross
    {f g : ℝ → ℂ} {u v : ℝ} (huv : u < v)
    (hf : Continuous f) (hg : Continuous g)
    (hderiv : ∀ x ∈ Set.Ioo u v, HasDerivAt f (Complex.I * g x) x) :
    ‖f u‖ ^ 2 ≤
      (v - u)⁻¹ * (∫ x in u..v, ‖f x‖ ^ 2) +
        ∫ x in u..v, (2 : ℝ) * ‖f x‖ * ‖g x‖ := by
  let F : ℝ → ℝ := fun x => ‖f x‖ ^ 2
  let B : ℝ → ℝ := fun x => (2 : ℝ) * ‖f x‖ * ‖g x‖
  have hFcont : Continuous F := by
    dsimp [F]
    fun_prop
  have hBcont : Continuous B := by
    dsimp [B]
    fun_prop
  have hpoint : ∀ y ∈ Set.Icc u v, F u ≤ F y + ∫ x in u..v, B x := by
    intro y hy
    have huy : u ≤ y := hy.1
    have hyv : y ≤ v := hy.2
    have hFcontOn : ContinuousOn F (Set.Icc u y) := hFcont.continuousOn
    have hFdiffOn : DifferentiableOn ℝ F (Set.Ioo u y) := by
      intro t ht
      exact ((hderiv t ⟨ht.1, lt_of_lt_of_le ht.2 hyv⟩).norm_sq.differentiableAt).differentiableWithinAt
    have hBiuy : IntervalIntegrable B volume u y := hBcont.intervalIntegrable _ _
    have hBuv : IntervalIntegrable B volume u v := hBcont.intervalIntegrable _ _
    have hFB : ∀ᵐ t, t ∈ Set.Ioo u y → ‖deriv F t‖ ≤ B t := by
      refine Filter.Eventually.of_forall ?_
      intro t ht
      have htuv : t ∈ Set.Ioo u v := ⟨ht.1, lt_of_lt_of_le ht.2 hyv⟩
      have hsq := (hderiv t htuv).norm_sq
      rw [show deriv F t = 2 * inner ℝ (f t) (Complex.I * g t) by
          dsimp [F]
          simpa using hsq.deriv]
      calc
        ‖(2 : ℝ) * inner ℝ (f t) (Complex.I * g t)‖ ≤
            ‖(2 : ℝ)‖ * (‖f t‖ * ‖Complex.I * g t‖) := by
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_left (norm_inner_le_norm _ _) (norm_nonneg _)
        _ = B t := by simp [B, mul_assoc]
    have hdisp :=
      norm_sub_le_integral_of_norm_deriv_le_of_le huy hFcontOn hFdiffOn hFB hBiuy
    have hmono :
        ∫ x in u..y, B x ≤ ∫ x in u..v, B x := by
      rw [intervalIntegral.integral_of_le huy, intervalIntegral.integral_of_le huv.le]
      apply MeasureTheory.integral_mono_measure
      · exact volume.restrict_mono_set (show Set.Ioc u y ⊆ Set.Ioc u v by
          intro t ht
          exact ⟨ht.1, ht.2.trans hyv⟩)
      · exact Filter.Eventually.of_forall fun t => by
          dsimp [B]
          positivity
      · exact (intervalIntegrable_iff_integrableOn_Ioc_of_le huv.le).mp hBuv
    have hbase : F u ≤ F y + ∫ x in u..y, B x := by
      have habs : |F y - F u| ≤ ∫ x in u..y, B x := by
        simpa [Real.norm_eq_abs] using hdisp
      have hparts := abs_le.mp habs
      linarith
    linarith
  have hconst : IntervalIntegrable (fun _ : ℝ => F u) volume u v := intervalIntegrable_const
  have hsumInt : IntervalIntegrable (fun y : ℝ => F y + ∫ x in u..v, B x) volume u v := by
    exact (hFcont.intervalIntegrable _ _).add intervalIntegrable_const
  have hint :
      ∫ y in u..v, F u ≤ ∫ y in u..v, (F y + ∫ x in u..v, B x) := by
    apply intervalIntegral.integral_mono_on huv.le hconst hsumInt
    intro y hy
    exact hpoint y hy
  have hmain :
      (v - u) * F u ≤ (∫ y in u..v, F y) + (v - u) * ∫ x in u..v, B x := by
    calc
      (v - u) * F u = ∫ y in u..v, F u := by
        simp [intervalIntegral.integral_const]
      _ ≤ ∫ y in u..v, (F y + ∫ x in u..v, B x) := hint
      _ = (∫ y in u..v, F y) + (v - u) * ∫ x in u..v, B x := by
        rw [intervalIntegral.integral_add]
        · simp [intervalIntegral.integral_const]
        · exact hFcont.intervalIntegrable _ _
        · exact intervalIntegrable_const
  have hvu : 0 < v - u := sub_pos.mpr huv
  have hmul :
      (v - u) * ‖f u‖ ^ 2 ≤
        (v - u) *
          ((v - u)⁻¹ * (∫ x in u..v, ‖f x‖ ^ 2) +
            ∫ x in u..v, (2 : ℝ) * ‖f x‖ * ‖g x‖) := by
    calc
      (v - u) * ‖f u‖ ^ 2 = (v - u) * F u := by rfl
      _ ≤ (∫ y in u..v, F y) + (v - u) * ∫ x in u..v, B x := hmain
      _ = (v - u) *
            ((v - u)⁻¹ * (∫ x in u..v, ‖f x‖ ^ 2) +
              ∫ x in u..v, (2 : ℝ) * ‖f x‖ * ‖g x‖) := by
            dsimp [F, B]
            field_simp [hvu.ne']
  exact le_of_mul_le_mul_left hmul hvu

private lemma wu738_local_norm_sq_right_le_average_add_cross
    {f g : ℝ → ℂ} {u v : ℝ} (huv : u < v)
    (hf : Continuous f) (hg : Continuous g)
    (hderiv : ∀ x ∈ Set.Ioo u v, HasDerivAt f (Complex.I * g x) x) :
    ‖f v‖ ^ 2 ≤
      (v - u)⁻¹ * (∫ x in u..v, ‖f x‖ ^ 2) +
        ∫ x in u..v, (2 : ℝ) * ‖f x‖ * ‖g x‖ := by
  let F : ℝ → ℝ := fun x => ‖f x‖ ^ 2
  let B : ℝ → ℝ := fun x => (2 : ℝ) * ‖f x‖ * ‖g x‖
  have hFcont : Continuous F := by
    dsimp [F]
    fun_prop
  have hBcont : Continuous B := by
    dsimp [B]
    fun_prop
  have hpoint : ∀ y ∈ Set.Icc u v, F v ≤ F y + ∫ x in u..v, B x := by
    intro y hy
    have huy : u ≤ y := hy.1
    have hyv : y ≤ v := hy.2
    have hFcontOn : ContinuousOn F (Set.Icc y v) := hFcont.continuousOn
    have hFdiffOn : DifferentiableOn ℝ F (Set.Ioo y v) := by
      intro t ht
      exact ((hderiv t ⟨lt_of_le_of_lt huy ht.1, ht.2⟩).norm_sq.differentiableAt).differentiableWithinAt
    have hByv : IntervalIntegrable B volume y v := hBcont.intervalIntegrable _ _
    have hBuv : IntervalIntegrable B volume u v := hBcont.intervalIntegrable _ _
    have hFB : ∀ᵐ t, t ∈ Set.Ioo y v → ‖deriv F t‖ ≤ B t := by
      refine Filter.Eventually.of_forall ?_
      intro t ht
      have htuv : t ∈ Set.Ioo u v := ⟨lt_of_le_of_lt huy ht.1, ht.2⟩
      have hsq := (hderiv t htuv).norm_sq
      rw [show deriv F t = 2 * inner ℝ (f t) (Complex.I * g t) by
          dsimp [F]
          simpa using hsq.deriv]
      calc
        ‖(2 : ℝ) * inner ℝ (f t) (Complex.I * g t)‖ ≤
            ‖(2 : ℝ)‖ * (‖f t‖ * ‖Complex.I * g t‖) := by
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_left (norm_inner_le_norm _ _) (norm_nonneg _)
        _ = B t := by simp [B, mul_assoc]
    have hdisp :=
      norm_sub_le_integral_of_norm_deriv_le_of_le hyv hFcontOn hFdiffOn hFB hByv
    have hmono :
        ∫ x in y..v, B x ≤ ∫ x in u..v, B x := by
      rw [intervalIntegral.integral_of_le hyv, intervalIntegral.integral_of_le huv.le]
      apply MeasureTheory.integral_mono_measure
      · exact volume.restrict_mono_set (show Set.Ioc y v ⊆ Set.Ioc u v by
          intro t ht
          exact ⟨huy.trans_lt ht.1, ht.2⟩)
      · exact Filter.Eventually.of_forall fun t => by
          dsimp [B]
          positivity
      · exact (intervalIntegrable_iff_integrableOn_Ioc_of_le huv.le).mp hBuv
    have hbase : F v ≤ F y + ∫ x in y..v, B x := by
      have habs : |F v - F y| ≤ ∫ x in y..v, B x := by
        simpa [Real.norm_eq_abs] using hdisp
      have hparts := abs_le.mp habs
      linarith
    linarith
  have hconst : IntervalIntegrable (fun _ : ℝ => F v) volume u v := intervalIntegrable_const
  have hsumInt : IntervalIntegrable (fun y : ℝ => F y + ∫ x in u..v, B x) volume u v := by
    exact (hFcont.intervalIntegrable _ _).add intervalIntegrable_const
  have hint :
      ∫ y in u..v, F v ≤ ∫ y in u..v, (F y + ∫ x in u..v, B x) := by
    apply intervalIntegral.integral_mono_on huv.le hconst hsumInt
    intro y hy
    exact hpoint y hy
  have hmain :
      (v - u) * F v ≤ (∫ y in u..v, F y) + (v - u) * ∫ x in u..v, B x := by
    calc
      (v - u) * F v = ∫ y in u..v, F v := by
        simp [intervalIntegral.integral_const]
      _ ≤ ∫ y in u..v, (F y + ∫ x in u..v, B x) := hint
      _ = (∫ y in u..v, F y) + (v - u) * ∫ x in u..v, B x := by
        rw [intervalIntegral.integral_add]
        · simp [intervalIntegral.integral_const]
        · exact hFcont.intervalIntegrable _ _
        · exact intervalIntegrable_const
  have hvu : 0 < v - u := sub_pos.mpr huv
  have hmul :
      (v - u) * ‖f v‖ ^ 2 ≤
        (v - u) *
          ((v - u)⁻¹ * (∫ x in u..v, ‖f x‖ ^ 2) +
            ∫ x in u..v, (2 : ℝ) * ‖f x‖ * ‖g x‖) := by
    calc
      (v - u) * ‖f v‖ ^ 2 = (v - u) * F v := by rfl
      _ ≤ (∫ y in u..v, F y) + (v - u) * ∫ x in u..v, B x := hmain
      _ = (v - u) *
            ((v - u)⁻¹ * (∫ x in u..v, ‖f x‖ ^ 2) +
              ∫ x in u..v, (2 : ℝ) * ‖f x‖ * ‖g x‖) := by
            dsimp [F, B]
            field_simp [hvu.ne']
  exact le_of_mul_le_mul_left hmul hvu

private lemma wu738_local_norm_sq_center_le_average_add_cross
    {f g : ℝ → ℂ} {c h : ℝ} (hh : 0 < h)
    (hf : Continuous f) (hg : Continuous g)
    (hderiv : ∀ x ∈ Set.Ioo (c - h) (c + h),
      HasDerivAt f (Complex.I * g x) x) :
    ‖f c‖ ^ 2 ≤
      (2 * h)⁻¹ * (∫ x in c - h..c + h, ‖f x‖ ^ 2) +
        ∫ x in c - h..c + h, ‖f x‖ * ‖g x‖ := by
  have hleft : c - h < c := by linarith
  have hright : c < c + h := by linarith
  have hL := wu738_local_norm_sq_right_le_average_add_cross hleft hf hg
    (fun x hx => hderiv x ⟨hx.1, hx.2.trans hright⟩)
  have hR := wu738_local_norm_sq_le_average_add_cross hright hf hg
    (fun x hx => hderiv x ⟨hleft.trans hx.1, hx.2⟩)
  have hsqL : IntervalIntegrable (fun x => ‖f x‖ ^ 2) volume (c - h) c := by
    exact (hf.norm.pow 2).intervalIntegrable _ _
  have hsqR : IntervalIntegrable (fun x => ‖f x‖ ^ 2) volume c (c + h) := by
    exact (hf.norm.pow 2).intervalIntegrable _ _
  have hcrossL : IntervalIntegrable (fun x => ‖f x‖ * ‖g x‖) volume (c - h) c := by
    exact (hf.norm.mul hg.norm).intervalIntegrable _ _
  have hcrossR : IntervalIntegrable (fun x => ‖f x‖ * ‖g x‖) volume c (c + h) := by
    exact (hf.norm.mul hg.norm).intervalIntegrable _ _
  have htwoL :
      (∫ x in c - h..c, (2 : ℝ) * ‖f x‖ * ‖g x‖) =
        2 * ∫ x in c - h..c, ‖f x‖ * ‖g x‖ := by
    rw [show (fun x => (2 : ℝ) * ‖f x‖ * ‖g x‖) =
        (fun x => (2 : ℝ) * (‖f x‖ * ‖g x‖)) by funext x; ring,
      intervalIntegral.integral_const_mul]
  have htwoR :
      (∫ x in c..c + h, (2 : ℝ) * ‖f x‖ * ‖g x‖) =
        2 * ∫ x in c..c + h, ‖f x‖ * ‖g x‖ := by
    rw [show (fun x => (2 : ℝ) * ‖f x‖ * ‖g x‖) =
        (fun x => (2 : ℝ) * (‖f x‖ * ‖g x‖)) by funext x; ring,
      intervalIntegral.integral_const_mul]
  calc
    ‖f c‖ ^ 2 ≤
        (1 / 2 : ℝ) *
          ((h⁻¹ * (∫ x in c - h..c, ‖f x‖ ^ 2) +
              (∫ x in c - h..c, (2 : ℝ) * ‖f x‖ * ‖g x‖)) +
            (h⁻¹ * (∫ x in c..c + h, ‖f x‖ ^ 2) +
              (∫ x in c..c + h, (2 : ℝ) * ‖f x‖ * ‖g x‖))) := by
          have hsubL : (c - (c - h))⁻¹ = h⁻¹ := by congr 1; ring
          have hsubR : (c + h - c)⁻¹ = h⁻¹ := by congr 1; ring
          rw [hsubL] at hL
          rw [hsubR] at hR
          nlinarith
    _ = (2 * h)⁻¹ *
          ((∫ x in c - h..c, ‖f x‖ ^ 2) +
            ∫ x in c..c + h, ‖f x‖ ^ 2) +
        ((∫ x in c - h..c, ‖f x‖ * ‖g x‖) +
          ∫ x in c..c + h, ‖f x‖ * ‖g x‖) := by
            rw [htwoL, htwoR]
            field_simp [hh.ne']
            ring
    _ = (2 * h)⁻¹ * (∫ x in c - h..c + h, ‖f x‖ ^ 2) +
        ∫ x in c - h..c + h, ‖f x‖ * ‖g x‖ := by
          rw [intervalIntegral.integral_add_adjacent_intervals hsqL hsqR,
            intervalIntegral.integral_add_adjacent_intervals hcrossL hcrossR]

private def wu738_chen1973FareyRadius (X : ℕ) : ℝ :=
  1 / (2 * (X : ℝ) ^ 2)

private def wu738_chen1973FareyArc (X : ℕ) (qa : ℕ × ℕ) : Set ℝ :=
  Set.Ioc (reducedFareyPoint qa - wu738_chen1973FareyRadius X)
    (reducedFareyPoint qa + wu738_chen1973FareyRadius X)

private lemma wu738_two_mul_chen1973FareyRadius {X : ℕ} (hX : 0 < X) :
    2 * wu738_chen1973FareyRadius X = 1 / (X : ℝ) ^ 2 := by
  have hXR : (X : ℝ) ≠ 0 := by exact_mod_cast hX.ne'
  simp only [wu738_chen1973FareyRadius]
  field_simp

private lemma wu738_reducedFareyPoint_bounds_for_arc {X : ℕ} (hX : 0 < X)
    {qa : ℕ × ℕ} (hqa : qa ∈ reducedFareyIndices X) :
    0 ≤ reducedFareyPoint qa ∧
      reducedFareyPoint qa ≤ 1 - 1 / (X : ℝ) ^ 2 := by
  rcases qa with ⟨q, r⟩
  rw [mem_reducedFareyIndices] at hqa
  rw [reducedFareyPoint_pair]
  have hqR : (0 : ℝ) < q := by exact_mod_cast hqa.1
  have hXR : (0 : ℝ) < X := by exact_mod_cast hX
  have hrq : (r : ℝ) ≤ (q : ℝ) - 1 := by
    have hrqNat : r + 1 ≤ q := by omega
    have hrqR : (r : ℝ) + 1 ≤ (q : ℝ) := by exact_mod_cast hrqNat
    linarith
  have hqXsq : (q : ℝ) ≤ (X : ℝ) ^ 2 := by
    have hqX : q ≤ X := hqa.2.1
    have hXX : X ≤ X ^ 2 := by nlinarith
    exact_mod_cast hqX.trans hXX
  constructor
  · positivity
  · rw [div_le_iff₀ hqR]
    have hdiv : (q : ℝ) / (X : ℝ) ^ 2 ≤ 1 := by
      rw [div_le_one (sq_pos_of_pos hXR)]
      exact hqXsq
    calc
      (r : ℝ) ≤ (q : ℝ) - 1 := hrq
      _ ≤ (1 - 1 / (X : ℝ) ^ 2) * (q : ℝ) := by
        rw [sub_mul, one_mul, div_mul_eq_mul_div]
        ring_nf at hdiv ⊢
        linarith

private lemma wu738_distToInt_le_abs_of_abs_lt_one {z : ℝ} (hz : |z| < 1) :
    distToInt z ≤ |z| := by
  by_cases hz0 : 0 ≤ z
  · have hz1 : z < 1 := by simpa [abs_of_nonneg hz0] using hz
    have hfract : Int.fract z = z := Int.fract_eq_self.mpr ⟨hz0, hz1⟩
    rw [distToInt, hfract, abs_of_nonneg hz0]
    exact min_le_left _ _
  · have hzneg : z < 0 := lt_of_not_ge hz0
    have hzm1 : (-1 : ℝ) < z := by
      rw [abs_of_neg hzneg] at hz
      linarith
    have hfloor : ⌊z⌋ = (-1 : ℤ) :=
      Int.floor_eq_on_Ico (-1) z ⟨by simpa using hzm1.le, by simpa using hzneg⟩
    rw [distToInt, Int.fract, hfloor, abs_of_neg hzneg]
    norm_num

private lemma wu738_chen1973FareyArc_disjoint {X : ℕ} (hX : 0 < X)
    {qa qb : ℕ × ℕ} (hqa : qa ∈ reducedFareyIndices X)
    (hqb : qb ∈ reducedFareyIndices X) (hne : qa ≠ qb) :
    Disjoint (wu738_chen1973FareyArc X qa) (wu738_chen1973FareyArc X qb) := by
  rw [Set.disjoint_left]
  intro x hxa hxb
  rw [wu738_chen1973FareyArc, Set.mem_Ioc] at hxa hxb
  let p := reducedFareyPoint qa
  let q := reducedFareyPoint qb
  let h := wu738_chen1973FareyRadius X
  have hp := wu738_reducedFareyPoint_bounds_for_arc hX hqa
  have hq := wu738_reducedFareyPoint_bounds_for_arc hX hqb
  have hδpos : 0 < 1 / (X : ℝ) ^ 2 := by positivity
  have htwo : 2 * h = 1 / (X : ℝ) ^ 2 := by
    simpa [h] using wu738_two_mul_chen1973FareyRadius hX
  have hpq_ne : p ≠ q := by
    intro hpq
    apply hne
    exact reducedFareyPoint_injOn X hqa hqb hpq
  have hp_mem : p ∈ reducedFareyPoints X := by
    exact Finset.mem_image.mpr ⟨qa, hqa, rfl⟩
  have hq_mem : q ∈ reducedFareyPoints X := by
    exact Finset.mem_image.mpr ⟨qb, hqb, rfl⟩
  have hspace : 1 / (X : ℝ) ^ 2 ≤ distToInt (p - q) :=
    reducedFareyPoints_wellSpaced X hX hp_mem hq_mem hpq_ne
  have habslt : |p - q| < 1 := by
    rw [abs_lt]
    constructor <;> dsimp [p, q] at * <;> linarith [hδpos]
  have hsep : 1 / (X : ℝ) ^ 2 ≤ |p - q| :=
    hspace.trans (wu738_distToInt_le_abs_of_abs_lt_one habslt)
  have hoverlap : |p - q| < 2 * h := by
    rw [abs_lt]
    constructor
    · dsimp [p, q, h] at hxa hxb ⊢
      linarith
    · dsimp [p, q, h] at hxa hxb ⊢
      linarith
  rw [htwo] at hoverlap
  exact (not_lt_of_ge hsep) hoverlap

private lemma wu738_chen1973FareyArcs_pairwiseDisjoint {X : ℕ} (hX : 0 < X) :
    Set.Pairwise (↑(reducedFareyIndices X) : Set (ℕ × ℕ))
      (fun qa qb => Disjoint (wu738_chen1973FareyArc X qa) (wu738_chen1973FareyArc X qb)) := by
  intro qa hqa qb hqb hne
  exact wu738_chen1973FareyArc_disjoint hX hqa hqb hne

private lemma wu738_chen1973FareyArc_subset_unitInterval {X : ℕ} (hX : 0 < X)
    {qa : ℕ × ℕ} (hqa : qa ∈ reducedFareyIndices X) :
    wu738_chen1973FareyArc X qa ⊆
      Set.Ioc (-wu738_chen1973FareyRadius X) (1 - wu738_chen1973FareyRadius X) := by
  intro x hx
  rw [wu738_chen1973FareyArc, Set.mem_Ioc] at hx
  rw [Set.mem_Ioc]
  have hp := wu738_reducedFareyPoint_bounds_for_arc hX hqa
  have htwo := wu738_two_mul_chen1973FareyRadius hX
  constructor
  · linarith
  · linarith

private lemma wu738_sum_fareyArc_integrals_le_unitInterval
    {X : ℕ} (hX : 0 < X) (φ : ℝ → ℝ) (hφ : Continuous φ)
    (hφ_nonneg : ∀ x, 0 ≤ φ x) :
    (∑ qa ∈ reducedFareyIndices X,
        ∫ x in reducedFareyPoint qa - wu738_chen1973FareyRadius X..
          reducedFareyPoint qa + wu738_chen1973FareyRadius X, φ x) ≤
      ∫ x in -wu738_chen1973FareyRadius X..1 - wu738_chen1973FareyRadius X, φ x := by
  let s := reducedFareyIndices X
  let A : ℕ × ℕ → Set ℝ := fun qa => wu738_chen1973FareyArc X qa
  let U : Set ℝ := ⋃ qa ∈ s, A qa
  let J : Set ℝ := Set.Ioc (-wu738_chen1973FareyRadius X) (1 - wu738_chen1973FareyRadius X)
  have hh : 0 < wu738_chen1973FareyRadius X := by
    dsimp [wu738_chen1973FareyRadius]
    positivity
  have hA_meas : ∀ qa ∈ s, MeasurableSet (A qa) := by
    intro qa hqa
    exact measurableSet_Ioc
  have hA_int : ∀ qa ∈ s, IntegrableOn φ (A qa) volume := by
    intro qa hqa
    dsimp [A, wu738_chen1973FareyArc]
    rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith :
      reducedFareyPoint qa - wu738_chen1973FareyRadius X ≤
        reducedFareyPoint qa + wu738_chen1973FareyRadius X)]
    exact hφ.intervalIntegrable _ _
  have hpair : Set.Pairwise (↑s : Set (ℕ × ℕ))
      (fun qa qb => Disjoint (A qa) (A qb)) := by
    simpa [s, A] using wu738_chen1973FareyArcs_pairwiseDisjoint hX
  have hUJ : U ⊆ J := by
    intro x hx
    change x ∈ ⋃ qa ∈ s, A qa at hx
    simp only [Set.mem_iUnion] at hx
    obtain ⟨qa, hqa, hxA⟩ := hx
    exact wu738_chen1973FareyArc_subset_unitInterval hX hqa hxA
  have hJ_int : IntegrableOn φ J volume := by
    dsimp [J]
    rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith :
      -wu738_chen1973FareyRadius X ≤ 1 - wu738_chen1973FareyRadius X)]
    exact hφ.intervalIntegrable _ _
  calc
    (∑ qa ∈ reducedFareyIndices X,
        ∫ x in reducedFareyPoint qa - wu738_chen1973FareyRadius X..
          reducedFareyPoint qa + wu738_chen1973FareyRadius X, φ x) =
        ∑ qa ∈ s, ∫ x in A qa, φ x := by
          apply Finset.sum_congr rfl
          intro qa hqa
          rw [intervalIntegral.integral_of_le (by linarith :
            reducedFareyPoint qa - wu738_chen1973FareyRadius X ≤
              reducedFareyPoint qa + wu738_chen1973FareyRadius X)]
          rfl
    _ = ∫ x in U, φ x := by
          exact (MeasureTheory.integral_biUnion_finset s hA_meas hpair hA_int).symm
    _ ≤ ∫ x in J, φ x := by
          exact MeasureTheory.setIntegral_mono_set hJ_int
            (Filter.Eventually.of_forall hφ_nonneg)
            (Filter.Eventually.of_forall fun x =>
              show x ∈ U → x ∈ J from fun hx => hUJ hx)
    _ = ∫ x in -wu738_chen1973FareyRadius X..1 - wu738_chen1973FareyRadius X, φ x := by
          rw [intervalIntegral.integral_of_le (by linarith :
            -wu738_chen1973FareyRadius X ≤ 1 - wu738_chen1973FareyRadius X)]

private lemma wu738_chen1973_shifted_energy_eq
    (a : ℤ → ℝ) (M : ℤ) (N : ℕ) (u : ℝ) :
    (∫ x in u..u + 1,
        ‖wu738_chen1973ShiftedExponentialSum a M N (wu738_chen1973Center M N) x‖ ^ 2) =
      chen1973CoefficientEnergy a M N := by
  simpa [wu738_chen1973ShiftedExponentialSum, chen1973CoefficientEnergy,
    Real.norm_eq_abs] using
    chen1973_fourier_parseval_shift (Finset.Icc (M + 1) (M + N))
      (fun n => (a n : ℂ)) (wu738_chen1973Center M N) u

private lemma wu738_chen1973_cross_integral_le
    (a : ℤ → ℝ) (M : ℤ) {N : ℕ} (hN : 0 < N) (u : ℝ) :
    (∫ x in u..u + 1,
        ‖wu738_chen1973ShiftedExponentialSum a M N (wu738_chen1973Center M N) x‖ *
          ‖wu738_chen1973ShiftedDerivativeSum a M N (wu738_chen1973Center M N) x‖) ≤
      Real.pi * (N : ℝ) * chen1973CoefficientEnergy a M N := by
  let F := wu738_chen1973ShiftedExponentialSum a M N (wu738_chen1973Center M N)
  let G := wu738_chen1973ShiftedDerivativeSum a M N (wu738_chen1973Center M N)
  let P : ℝ := Real.pi * (N : ℝ)
  let E : ℝ := chen1973CoefficientEnergy a M N
  have hP : 0 < P := by
    dsimp [P]
    positivity
  have hFcont : Continuous F := wu738_continuous_chen1973ShiftedExponentialSum _ _ _ _
  have hGcont : Continuous G := wu738_continuous_chen1973ShiftedDerivativeSum _ _ _ _
  have hpoint : ∀ x : ℝ,
      ‖F x‖ * ‖G x‖ ≤
        (P / 2) * ‖F x‖ ^ 2 + (1 / (2 * P)) * ‖G x‖ ^ 2 := by
    intro x
    calc
      ‖F x‖ * ‖G x‖ ≤
          (P ^ 2 * ‖F x‖ ^ 2 + ‖G x‖ ^ 2) / (2 * P) := by
        rw [le_div_iff₀ (by positivity : 0 < 2 * P)]
        nlinarith [sq_nonneg (P * ‖F x‖ - ‖G x‖)]
      _ = (P / 2) * ‖F x‖ ^ 2 + (1 / (2 * P)) * ‖G x‖ ^ 2 := by
        field_simp [hP.ne']
  have hmono :
      (∫ x in u..u + 1, ‖F x‖ * ‖G x‖) ≤
        ∫ x in u..u + 1,
          ((P / 2) * ‖F x‖ ^ 2 + (1 / (2 * P)) * ‖G x‖ ^ 2) := by
    apply intervalIntegral.integral_mono_on (by linarith)
    · exact (hFcont.norm.mul hGcont.norm).intervalIntegrable _ _
    · exact ((hFcont.norm.pow 2).const_mul _ |>.add
        ((hGcont.norm.pow 2).const_mul _)).intervalIntegrable _ _
    · intro x hx
      exact hpoint x
  have hF2 : (∫ x in u..u + 1, ‖F x‖ ^ 2) = E := by
    simpa [F, E] using wu738_chen1973_shifted_energy_eq a M N u
  have hG2 : (∫ x in u..u + 1, ‖G x‖ ^ 2) ≤ P ^ 2 * E := by
    simpa [G, P, E] using wu738_chen1973_shiftedDerivative_energy_le a M N u
  calc
    (∫ x in u..u + 1, ‖F x‖ * ‖G x‖) ≤
        ∫ x in u..u + 1,
          ((P / 2) * ‖F x‖ ^ 2 + (1 / (2 * P)) * ‖G x‖ ^ 2) := hmono
    _ = (P / 2) * (∫ x in u..u + 1, ‖F x‖ ^ 2) +
          (1 / (2 * P)) * (∫ x in u..u + 1, ‖G x‖ ^ 2) := by
        rw [intervalIntegral.integral_add]
        · rw [intervalIntegral.integral_const_mul,
            intervalIntegral.integral_const_mul]
        · exact (hFcont.norm.pow 2).const_mul _ |>.intervalIntegrable _ _
        · exact (hGcont.norm.pow 2).const_mul _ |>.intervalIntegrable _ _
    _ ≤ (P / 2) * E + (1 / (2 * P)) * (P ^ 2 * E) := by
        rw [hF2]
        gcongr
    _ = P * E := by
        field_simp [hP.ne']
        ring

def chen1973PrimitiveAmplitude (a : ℤ → ℝ) (M : ℤ) (N q : ℕ)
    (χ : PrimitiveCharacter q) : ℂ :=
  ∑ n ∈ Finset.Icc (M + 1) (M + N),
    (a n : ℂ) * χ.1 (n : ZMod q)

def Chen1973FareyEquationFour : Prop :=
  ∀ (a : ℤ → ℝ) (M : ℤ) (N X : ℕ),
    (∑ qa ∈ reducedFareyIndices X,
        ‖chen1973ExponentialSum a M N (reducedFareyPoint qa)‖ ^ 2) ≤
      ((X : ℝ) ^ 2 + Real.pi * (N : ℝ)) *
        chen1973CoefficientEnergy a M N

theorem chen1973FareyEquationFour : Chen1973FareyEquationFour := by
  intro a M N X
  by_cases hX0 : X = 0
  · subst X
    simp [reducedFareyIndices, chen1973CoefficientEnergy]
    exact mul_nonneg (mul_nonneg Real.pi_pos.le (Nat.cast_nonneg _))
      (Finset.sum_nonneg fun n hn => sq_nonneg _)
  by_cases hN0 : N = 0
  · subst N
    simp [chen1973ExponentialSum, chen1973CoefficientEnergy]
  have hX : 0 < X := Nat.pos_of_ne_zero hX0
  have hN : 0 < N := Nat.pos_of_ne_zero hN0
  let h := wu738_chen1973FareyRadius X
  let τ := wu738_chen1973Center M N
  let F := wu738_chen1973ShiftedExponentialSum a M N τ
  let G := wu738_chen1973ShiftedDerivativeSum a M N τ
  let E := chen1973CoefficientEnergy a M N
  have hh : 0 < h := by
    dsimp [h, wu738_chen1973FareyRadius]
    positivity
  have htwo : 2 * h = 1 / (X : ℝ) ^ 2 := by
    simpa [h] using wu738_two_mul_chen1973FareyRadius hX
  have hinv : (2 * h)⁻¹ = (X : ℝ) ^ 2 := by
    rw [htwo]
    have hXR : (X : ℝ) ≠ 0 := by exact_mod_cast hX.ne'
    field_simp
  have hFcont : Continuous F := by
    simpa [F, τ] using wu738_continuous_chen1973ShiftedExponentialSum a M N τ
  have hGcont : Continuous G := by
    simpa [G, τ] using wu738_continuous_chen1973ShiftedDerivativeSum a M N τ
  have hlocal : ∀ qa ∈ reducedFareyIndices X,
      ‖chen1973ExponentialSum a M N (reducedFareyPoint qa)‖ ^ 2 ≤
        (X : ℝ) ^ 2 *
          (∫ x in reducedFareyPoint qa - h..reducedFareyPoint qa + h,
            ‖F x‖ ^ 2) +
        ∫ x in reducedFareyPoint qa - h..reducedFareyPoint qa + h,
          ‖F x‖ * ‖G x‖ := by
    intro qa hqa
    have hc := wu738_local_norm_sq_center_le_average_add_cross hh hFcont hGcont
      (fun x hx => by
        simpa [F, G, τ] using
          wu738_hasDerivAt_chen1973ShiftedExponentialSum a M N τ x)
      (c := reducedFareyPoint qa)
    rw [hinv] at hc
    simpa [F, G, τ, wu738_norm_chen1973ShiftedExponentialSum_eq, h] using hc
  have hsum := Finset.sum_le_sum hlocal
  have hFpay :
      (∑ qa ∈ reducedFareyIndices X,
          ∫ x in reducedFareyPoint qa - h..reducedFareyPoint qa + h,
            ‖F x‖ ^ 2) ≤ E := by
    calc
      _ ≤ ∫ x in -h..1 - h, ‖F x‖ ^ 2 := by
        simpa [h] using wu738_sum_fareyArc_integrals_le_unitInterval hX
          (fun x => ‖F x‖ ^ 2) (hFcont.norm.pow 2) (fun x => sq_nonneg _)
      _ = E := by
        convert wu738_chen1973_shifted_energy_eq a M N (-h) using 1;
          simp [F, τ]; ring
  have hCpay :
      (∑ qa ∈ reducedFareyIndices X,
          ∫ x in reducedFareyPoint qa - h..reducedFareyPoint qa + h,
            ‖F x‖ * ‖G x‖) ≤ Real.pi * (N : ℝ) * E := by
    calc
      _ ≤ ∫ x in -h..1 - h, ‖F x‖ * ‖G x‖ := by
        simpa [h] using wu738_sum_fareyArc_integrals_le_unitInterval hX
          (fun x => ‖F x‖ * ‖G x‖) (hFcont.norm.mul hGcont.norm)
          (fun x => mul_nonneg (norm_nonneg _) (norm_nonneg _))
      _ ≤ Real.pi * (N : ℝ) * E := by
        convert wu738_chen1973_cross_integral_le a M hN (-h) using 1;
          simp [F, G, τ]; ring
  calc
    (∑ qa ∈ reducedFareyIndices X,
        ‖chen1973ExponentialSum a M N (reducedFareyPoint qa)‖ ^ 2) ≤
      ∑ qa ∈ reducedFareyIndices X,
        ((X : ℝ) ^ 2 *
          (∫ x in reducedFareyPoint qa - h..reducedFareyPoint qa + h,
            ‖F x‖ ^ 2) +
        ∫ x in reducedFareyPoint qa - h..reducedFareyPoint qa + h,
          ‖F x‖ * ‖G x‖) := hsum
    _ = (X : ℝ) ^ 2 *
          (∑ qa ∈ reducedFareyIndices X,
            ∫ x in reducedFareyPoint qa - h..reducedFareyPoint qa + h,
              ‖F x‖ ^ 2) +
        (∑ qa ∈ reducedFareyIndices X,
          ∫ x in reducedFareyPoint qa - h..reducedFareyPoint qa + h,
            ‖F x‖ * ‖G x‖) := by
      rw [Finset.sum_add_distrib, Finset.mul_sum]
    _ ≤ (X : ℝ) ^ 2 * E + Real.pi * (N : ℝ) * E := by
      gcongr
    _ = ((X : ℝ) ^ 2 + Real.pi * (N : ℝ)) *
        chen1973CoefficientEnergy a M N := by
      dsimp [E]
      ring

def Chen1973Lemma2EquationTwo : Prop :=
  ∀ (a : ℤ → ℝ) (M : ℤ) (N X : ℕ),
    (∑ q ∈ Finset.Icc 1 X,
        ((q : ℝ) / (q.totient : ℝ)) *
          ∑ χ : PrimitiveCharacter q,
            ‖chen1973PrimitiveAmplitude a M N q χ‖ ^ 2) ≤
      ((X : ℝ) ^ 2 + Real.pi * (N : ℝ)) *
        chen1973CoefficientEnergy a M N

def Chen1973Lemma2EquationThree : Prop :=
  ∃ C : ℝ, 0 < C ∧
    ∀ (a : ℤ → ℝ) (M : ℤ) (N D Q : ℕ), 0 < D →
      (∑ q ∈ Finset.Ioc D Q,
          (1 / (q.totient : ℝ)) *
            ∑ χ : PrimitiveCharacter q,
              ‖chen1973PrimitiveAmplitude a M N q χ‖ ^ 2) ≤
        C * ((Q : ℝ) + (N : ℝ) / (D : ℝ)) *
          chen1973CoefficientEnergy a M N

@[simp]
theorem chen1973PrimitiveAmplitude_eq_intervalAmplitude
    (a : ℤ → ℝ) (M : ℤ) (N q : ℕ) (χ : PrimitiveCharacter q) :
    chen1973PrimitiveAmplitude a M N q χ =
      primitiveIntervalAmplitude (fun n => (a n : ℂ)) M N χ := by
  rfl

@[simp]
theorem chen1973CoefficientEnergy_eq_norm_energy
    (a : ℤ → ℝ) (M : ℤ) (N : ℕ) :
    chen1973CoefficientEnergy a M N =
      ∑ n ∈ Finset.Icc (M + 1) (M + N), ‖(a n : ℂ)‖ ^ 2 := by
  unfold chen1973CoefficientEnergy
  apply Finset.sum_congr rfl
  intro n hn
  simp [Real.norm_eq_abs]

theorem chen1973Lemma2_equationTwo_of_fareyEquationFour
    (h4 : Chen1973FareyEquationFour) : Chen1973Lemma2EquationTwo := by
  intro a M N X
  by_cases hX : X = 0
  · subst X
    simp [chen1973CoefficientEnergy]
    positivity
  · have hXpos : 0 < X := Nat.pos_of_ne_zero hX
    calc
      (∑ q ∈ Finset.Icc 1 X,
          ((q : ℝ) / (q.totient : ℝ)) *
            ∑ χ : PrimitiveCharacter q,
              ‖chen1973PrimitiveAmplitude a M N q χ‖ ^ 2) ≤
        ∑ qa ∈ reducedFareyIndices X,
          ‖chen1973ExponentialSum a M N (reducedFareyPoint qa)‖ ^ 2 := by
            calc
              _ ≤ ∑ q ∈ Finset.Icc 1 X, ∑ r ∈ reducedResidues q,
                  ‖reducedAdditiveAmplitude q (fun n => (a n : ℂ)) M N r‖ ^ 2 := by
                    apply Finset.sum_le_sum
                    intro q hq
                    let : NeZero q :=
                      ⟨Nat.ne_of_gt (Finset.mem_Icc.mp hq).1⟩
                    simpa only [chen1973PrimitiveAmplitude, primitiveIntervalAmplitude] using
                      (weightedPrimitiveSquareLedger_le_reducedAdditive_of_directBessel
                        (primitiveReducedBesselDirect q)
                        (fun n => (a n : ℂ)) M N)
              _ = ∑ qa ∈ reducedFareyIndices X,
                  ‖∑ n ∈ Finset.Icc (M + 1) (M + N),
                    (charReal ((n : ℝ) * reducedFareyPoint qa) : ℂ) *
                      (a n : ℂ)‖ ^ 2 :=
                    reducedAdditiveEnergy_reindex_exact
                      (fun n => (a n : ℂ)) M N X
              _ = _ := by
                    apply Finset.sum_congr rfl
                    intro qa hqa
                    congr 2
                    rw [chen1973ExponentialSum]
                    apply Finset.sum_congr rfl
                    intro n hn
                    ring
      _ ≤ ((X : ℝ) ^ 2 + Real.pi * (N : ℝ)) *
          chen1973CoefficientEnergy a M N := h4 a M N X

def chen1973ModulusCell (D Q k : ℕ) : Finset ℕ :=
  (Finset.Ioc D Q).filter fun q =>
    Nat.log2 ((q - 1) / D) = k

@[simp]
theorem mem_chen1973ModulusCell {D Q k q : ℕ} :
    q ∈ chen1973ModulusCell D Q k ↔
      D < q ∧ q ≤ Q ∧ Nat.log2 ((q - 1) / D) = k := by
  simp [chen1973ModulusCell, and_assoc]

theorem chen1973ModulusCell_bounds {D Q k q : ℕ} (hD : 0 < D)
    (hq : q ∈ chen1973ModulusCell D Q k) :
    2 ^ k * D < q ∧ q ≤ 2 ^ (k + 1) * D := by
  rw [mem_chen1973ModulusCell] at hq
  let r := (q - 1) / D
  have hqpos : 0 < q := hD.trans hq.1
  have hqsub : D ≤ q - 1 := by omega
  have hrpos : 0 < r := by
    dsimp [r]
    exact Nat.div_pos hqsub hD
  have hk : Nat.log2 r = k := hq.2.2
  have hlo : 2 ^ k ≤ r := by
    rw [← hk]
    exact Nat.log2_self_le (Nat.ne_of_gt hrpos)
  have hrmul : r * D ≤ q - 1 := by
    dsimp [r]
    exact Nat.div_mul_le_self (q - 1) D
  have hlower : 2 ^ k * D ≤ q - 1 :=
    (Nat.mul_le_mul_right D hlo).trans hrmul
  have hrlt : r < 2 ^ (k + 1) := by
    rw [← hk]
    exact Nat.lt_log2_self
  have hdivlt : q - 1 < (r + 1) * D := by
    dsimp [r]
    exact Nat.lt_mul_of_div_lt (Nat.lt_succ_self _) hD
  have hupper : q ≤ 2 ^ (k + 1) * D := by
    have hrsucc : r + 1 ≤ 2 ^ (k + 1) := by omega
    have := (Nat.mul_le_mul_right D hrsucc)
    omega
  exact ⟨by omega, hupper⟩

theorem chen1973ModulusCell_index_lt {D Q k q : ℕ} (hD : 0 < D)
    (hq : q ∈ chen1973ModulusCell D Q k) :
    k < Nat.log2 ((Q - 1) / D) + 1 := by
  rw [mem_chen1973ModulusCell] at hq
  have hqsub : q - 1 ≤ Q - 1 := by omega
  have hdiv : (q - 1) / D ≤ (Q - 1) / D := Nat.div_le_div_right hqsub
  have hrpos : 0 < (q - 1) / D := by
    exact Nat.div_pos (by omega) hD
  have hlog : Nat.log2 ((q - 1) / D) ≤ Nat.log2 ((Q - 1) / D) := by
    simpa only [Nat.log2_eq_log_two] using Nat.log_mono_right (b := 2) hdiv
  omega

theorem sum_chen1973ModulusCell
    {R : Type*} [AddCommMonoid R] (D Q : ℕ) (hD : 0 < D) (f : ℕ → R) :
    (∑ k ∈ Finset.range (Nat.log2 ((Q - 1) / D) + 1),
        ∑ q ∈ chen1973ModulusCell D Q k, f q) =
      ∑ q ∈ Finset.Ioc D Q, f q := by

  simp_rw [chen1973ModulusCell, Finset.sum_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro q hq
  have hown : q ∈ chen1973ModulusCell D Q (Nat.log2 ((q - 1) / D)) := by
    simp [chen1973ModulusCell, hq]
  have hidx := chen1973ModulusCell_index_lt hD hown
  simp only [Finset.sum_ite_eq, Finset.mem_range, ite_eq_left hidx]

theorem chen1973EquationThree_cell_le
    (h2 : Chen1973Lemma2EquationTwo) (a : ℤ → ℝ) (M : ℤ)
    (N D Q k : ℕ) (hD : 0 < D) :
    (∑ q ∈ chen1973ModulusCell D Q k,
        (1 / (q.totient : ℝ)) *
          ∑ χ : PrimitiveCharacter q,
            ‖chen1973PrimitiveAmplitude a M N q χ‖ ^ 2) ≤
      (4 * ((2 ^ k * D : ℕ) : ℝ) +
          Real.pi * (N : ℝ) / ((2 ^ k * D : ℕ) : ℝ)) *
        chen1973CoefficientEnergy a M N := by
  let A : ℕ := 2 ^ k * D
  let B : ℕ := 2 ^ (k + 1) * D
  let E : ℕ → ℝ := fun q =>
    ∑ χ : PrimitiveCharacter q,
      ‖chen1973PrimitiveAmplitude a M N q χ‖ ^ 2
  have hA : 0 < A := by dsimp [A]; positivity
  have hsubset : chen1973ModulusCell D Q k ⊆ Finset.Icc 1 B := by
    intro q hq
    have hb := chen1973ModulusCell_bounds hD hq
    exact Finset.mem_Icc.mpr ⟨by omega, by simpa [B] using hb.2⟩
  have hpoint : ∀ q ∈ chen1973ModulusCell D Q k,
      (1 / (q.totient : ℝ)) * E q ≤
        (1 / (A : ℝ)) * (((q : ℝ) / (q.totient : ℝ)) * E q) := by
    intro q hq
    have hqA := (chen1973ModulusCell_bounds hD hq).1
    have hqpos : (0 : ℝ) < q := by exact_mod_cast hA.trans hqA
    have hφpos : (0 : ℝ) < q.totient := by
      exact_mod_cast Nat.totient_pos.mpr (by omega)
    have hE : 0 ≤ E q := Finset.sum_nonneg fun χ hχ => sq_nonneg _
    rw [show (1 / (q.totient : ℝ)) * E q =
      (1 / (q : ℝ)) * (((q : ℝ) / (q.totient : ℝ)) * E q) by
        field_simp]
    have hAr : (0 : ℝ) < A := by exact_mod_cast hA
    have hAq : (A : ℝ) ≤ q := by exact_mod_cast hqA.le
    exact mul_le_mul_of_nonneg_right
      (one_div_le_one_div_of_le hAr hAq)
      (mul_nonneg (div_nonneg hqpos.le hφpos.le) hE)
  calc
    (∑ q ∈ chen1973ModulusCell D Q k,
        (1 / (q.totient : ℝ)) * E q) ≤
      ∑ q ∈ chen1973ModulusCell D Q k,
        (1 / (A : ℝ)) * (((q : ℝ) / (q.totient : ℝ)) * E q) :=
          Finset.sum_le_sum hpoint
    _ = (1 / (A : ℝ)) *
        ∑ q ∈ chen1973ModulusCell D Q k,
          ((q : ℝ) / (q.totient : ℝ)) * E q := by rw [Finset.mul_sum]
    _ ≤ (1 / (A : ℝ)) *
        ∑ q ∈ Finset.Icc 1 B,
          ((q : ℝ) / (q.totient : ℝ)) * E q := by
      apply mul_le_mul_of_nonneg_left
      · apply Finset.sum_le_sum_of_subset_of_nonneg hsubset
        intro q hq hnot
        exact mul_nonneg (by positivity) (Finset.sum_nonneg fun χ hχ => sq_nonneg _)
      · positivity
    _ ≤ (1 / (A : ℝ)) *
        (((B : ℝ) ^ 2 + Real.pi * (N : ℝ)) *
          chen1973CoefficientEnergy a M N) := by
      apply mul_le_mul_of_nonneg_left (h2 a M N B)
      positivity
    _ = (4 * ((2 ^ k * D : ℕ) : ℝ) +
          Real.pi * (N : ℝ) / ((2 ^ k * D : ℕ) : ℝ)) *
        chen1973CoefficientEnergy a M N := by
      dsimp [A, B]
      have hden : ((2 ^ k * D : ℕ) : ℝ) ≠ 0 := by positivity
      rw [show ((2 ^ (k + 1) * D : ℕ) : ℝ) =
        2 * ((2 ^ k * D : ℕ) : ℝ) by
          norm_cast
          rw [pow_succ]
          ring]
      field_simp
      ring

theorem sum_range_two_pow (K : ℕ) :
    (∑ k ∈ Finset.range K, ((2 ^ k : ℕ) : ℝ)) = (2 : ℝ) ^ K - 1 := by
  simpa [show (2 : ℝ) - 1 = 1 by norm_num] using
    geom_sum_eq (show (2 : ℝ) ≠ 1 by norm_num) K

theorem sum_range_inv_two_pow_le_two (K : ℕ) :
    (∑ k ∈ Finset.range K, (1 / (2 : ℝ)) ^ k) ≤ 2 := by
  have hid : (∑ k ∈ Finset.range K, (1 / (2 : ℝ)) ^ k) +
      2 * (1 / (2 : ℝ)) ^ K = 2 := by
    induction K with
    | zero => norm_num
    | succ K ih =>
        rw [Finset.sum_range_succ, pow_succ]
        nlinarith
  have hnonneg : 0 ≤ 2 * (1 / (2 : ℝ)) ^ K := by positivity
  linarith

theorem chen1973_dyadic_scalar_sum_le (N D Q : ℕ) (hD : 0 < D) (hDQ : D < Q) :
    let K := Nat.log2 ((Q - 1) / D) + 1
    (∑ k ∈ Finset.range K,
      (4 * ((2 ^ k * D : ℕ) : ℝ) +
        Real.pi * (N : ℝ) / ((2 ^ k * D : ℕ) : ℝ))) ≤
      8 * (Q : ℝ) + 2 * Real.pi * (N : ℝ) / (D : ℝ) := by
  dsimp only
  let K := Nat.log2 ((Q - 1) / D) + 1
  let r := (Q - 1) / D
  have hr : 0 < r := by
    dsimp [r]
    exact Nat.div_pos (by omega) hD
  have hlo : 2 ^ Nat.log2 r ≤ r := Nat.log2_self_le (Nat.ne_of_gt hr)
  have hrmul : r * D ≤ Q - 1 := by
    dsimp [r]
    exact Nat.div_mul_le_self (Q - 1) D
  have hpNat : 2 ^ K * D ≤ 2 * Q := by
    have hbase : 2 ^ Nat.log2 r * D ≤ Q - 1 :=
      (Nat.mul_le_mul_right D hlo).trans hrmul
    calc
      2 ^ K * D = 2 * (2 ^ Nat.log2 r * D) := by
        dsimp [K]
        rw [pow_succ]
        ring
      _ ≤ 2 * (Q - 1) := Nat.mul_le_mul_left 2 hbase
      _ ≤ 2 * Q := by omega
  have hp : (((2 : ℝ) ^ K) * (D : ℝ)) ≤ 2 * (Q : ℝ) := by
    exact_mod_cast hpNat
  have hfirst :
      (∑ k ∈ Finset.range K, 4 * ((2 ^ k * D : ℕ) : ℝ)) ≤
        8 * (Q : ℝ) := by
    calc
      _ = 4 * (D : ℝ) *
          (∑ k ∈ Finset.range K, ((2 ^ k : ℕ) : ℝ)) := by
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro k hk
            push_cast
            ring
      _ = 4 * (D : ℝ) * ((2 : ℝ) ^ K - 1) := by
            rw [sum_range_two_pow]
      _ ≤ 4 * (D : ℝ) * (2 : ℝ) ^ K := by
            have hDr : (0 : ℝ) ≤ D := by positivity
            nlinarith
      _ ≤ 8 * (Q : ℝ) := by nlinarith
  have hsecond :
      (∑ k ∈ Finset.range K,
        Real.pi * (N : ℝ) / ((2 ^ k * D : ℕ) : ℝ)) ≤
        2 * Real.pi * (N : ℝ) / (D : ℝ) := by
    have hDr : (0 : ℝ) < D := by exact_mod_cast hD
    calc
      _ = (Real.pi * (N : ℝ) / (D : ℝ)) *
          ∑ k ∈ Finset.range K, (1 / (2 : ℝ)) ^ k := by
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro k hk
            push_cast
            rw [one_div, inv_pow]
            field_simp
      _ ≤ (Real.pi * (N : ℝ) / (D : ℝ)) * 2 := by
            apply mul_le_mul_of_nonneg_left (sum_range_inv_two_pow_le_two K)
            positivity
      _ = _ := by ring
  rw [Finset.sum_add_distrib]
  exact add_le_add hfirst hsecond

theorem chen1973Lemma2_equationThree_of_equationTwo
    (h2 : Chen1973Lemma2EquationTwo) : Chen1973Lemma2EquationThree := by
  refine ⟨8 + 2 * Real.pi, by positivity, ?_⟩
  intro a M N D Q hD
  by_cases hDQ : D < Q
  · let K := Nat.log2 ((Q - 1) / D) + 1
    let E : ℕ → ℝ := fun q =>
      ∑ χ : PrimitiveCharacter q,
        ‖chen1973PrimitiveAmplitude a M N q χ‖ ^ 2
    have henergy : 0 ≤ chen1973CoefficientEnergy a M N := by
      unfold chen1973CoefficientEnergy
      positivity
    rw [← sum_chen1973ModulusCell D Q hD
      (fun q => (1 / (q.totient : ℝ)) * E q)]
    calc
      (∑ k ∈ Finset.range K,
          ∑ q ∈ chen1973ModulusCell D Q k,
            (1 / (q.totient : ℝ)) * E q) ≤
        ∑ k ∈ Finset.range K,
          (4 * ((2 ^ k * D : ℕ) : ℝ) +
            Real.pi * (N : ℝ) / ((2 ^ k * D : ℕ) : ℝ)) *
              chen1973CoefficientEnergy a M N := by
        apply Finset.sum_le_sum
        intro k hk
        exact chen1973EquationThree_cell_le h2 a M N D Q k hD
      _ = (∑ k ∈ Finset.range K,
          (4 * ((2 ^ k * D : ℕ) : ℝ) +
            Real.pi * (N : ℝ) / ((2 ^ k * D : ℕ) : ℝ))) *
              chen1973CoefficientEnergy a M N := by
        rw [Finset.sum_mul]
      _ ≤ (8 * (Q : ℝ) + 2 * Real.pi * (N : ℝ) / (D : ℝ)) *
          chen1973CoefficientEnergy a M N := by
        apply mul_le_mul_of_nonneg_right _ henergy
        exact chen1973_dyadic_scalar_sum_le N D Q hD hDQ
      _ ≤ (8 + 2 * Real.pi) * ((Q : ℝ) + (N : ℝ) / (D : ℝ)) *
          chen1973CoefficientEnergy a M N := by
        apply mul_le_mul_of_nonneg_right _ henergy
        have hid :
            (8 + 2 * Real.pi) * ((Q : ℝ) + (N : ℝ) / (D : ℝ)) =
              (8 * (Q : ℝ) + 2 * Real.pi * (N : ℝ) / (D : ℝ)) +
                (2 * Real.pi * (Q : ℝ) + 8 * ((N : ℝ) / (D : ℝ))) := by ring
        rw [hid]
        exact le_add_of_nonneg_right (add_nonneg (by positivity) (by positivity))
  · have hQD : Q ≤ D := Nat.le_of_not_gt hDQ
    have hempty : Finset.Ioc D Q = ∅ := by
      ext q
      simp
      omega
    rw [hempty]
    simp
    exact mul_nonneg (mul_nonneg (by positivity) (by positivity)) (Finset.sum_nonneg fun _ _ => sq_nonneg _)

end

end AnalyticNumberTheory.LargeSieve

end

section

-- Source: MathlibNt.AnalyticNumberTheory.LargeSieve.PanWangDingEarlySourceReduction

namespace AnalyticNumberTheory.LargeSieve

open scoped BigOperators

open Classical

noncomputable section

def panSourceCharacterAmplitude {q : ℕ}
    (g d : ℕ → ℂ) (y A₁ A₂ : ℕ) (χ : PrimitiveCharacter q) : ℂ :=
  ∑ a ∈ Finset.Ioc A₁ A₂,
    g a * χ.1 (a : ZMod q) *
      ∑ n ∈ Finset.Icc 1 (y / a), d n * χ.1 (n : ZMod q)

end

end AnalyticNumberTheory.LargeSieve

end

section

-- Source: MathlibNt.AnalyticNumberTheory.LargeSieve.PanWangDingTheoremADyadicCoverage

namespace AnalyticNumberTheory.LargeSieve

open scoped BigOperators

open Classical

noncomputable section

def panDyadicDepth (R Q : ℕ) : ℕ := Nat.log 2 (Q / R) + 1

def panDyadicCell (R Q j : ℕ) : Finset ℕ :=
  Finset.Ioc (R * 2 ^ j) (min (2 * (R * 2 ^ j)) Q)

theorem mem_panDyadicCell_of_mem_Ioc
    {R Q x : ℕ} (hR : 0 < R) (hx : x ∈ Finset.Ioc R Q) :
    ∃ j ∈ Finset.range (panDyadicDepth R Q), x ∈ panDyadicCell R Q j := by
  rcases Finset.mem_Ioc.mp hx with ⟨hRx, hxQ⟩
  let t := (x - 1) / R
  have ht : 0 < t := by
    dsimp [t]
    exact Nat.div_pos (by omega) hR
  let j := Nat.log 2 t
  have hlo : R * 2 ^ j < x := by
    have hp : 2 ^ j ≤ t := Nat.pow_log_le_self 2 (Nat.ne_of_gt ht)
    have hmul : R * 2 ^ j ≤ x - 1 := by
      calc
        R * 2 ^ j ≤ R * t := Nat.mul_le_mul_left R hp
        _ ≤ x - 1 := Nat.mul_div_le _ _
    omega
  have hhi : x ≤ 2 * (R * 2 ^ j) := by
    have htlt : t < 2 ^ (j + 1) := by
      simpa [j] using Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) t
    have hdiv : x - 1 < R * 2 ^ (j + 1) := by
      have := Nat.lt_mul_of_div_lt htlt hR
      simpa [t, mul_comm] using this
    rw [pow_succ] at hdiv
    calc
      x ≤ R * (2 ^ j * 2) := by omega
      _ = 2 * (R * 2 ^ j) := by ring
  have hj : j < panDyadicDepth R Q := by
    have htQ : t ≤ Q / R := Nat.div_le_div_right (by omega)
    have hlog := Nat.log_mono_right (b := 2) htQ
    dsimp [panDyadicDepth]
    omega
  refine ⟨j, Finset.mem_range.mpr hj, ?_⟩
  exact Finset.mem_Ioc.mpr ⟨hlo, le_min hhi hxQ⟩

theorem panDyadicCells_cover (R Q : ℕ) (hR : 0 < R) :
    (Finset.range (panDyadicDepth R Q)).biUnion (panDyadicCell R Q) =
      Finset.Ioc R Q := by
  ext x
  constructor
  · intro hx
    rcases Finset.mem_biUnion.mp hx with ⟨j, hj, hxj⟩
    rcases Finset.mem_Ioc.mp hxj with ⟨hlow, hhigh⟩
    have hRlower : R ≤ R * 2 ^ j := by
      exact Nat.le_mul_of_pos_right R (pow_pos (by omega) j)
    exact Finset.mem_Ioc.mpr ⟨hRlower.trans_lt hlow,
      hhigh.trans (min_le_right _ _)⟩
  · intro hx
    rcases mem_panDyadicCell_of_mem_Ioc hR hx with ⟨j, hj, hxj⟩
    exact Finset.mem_biUnion.mpr ⟨j, hj, hxj⟩

theorem panDyadicCells_pairwise (R Q : ℕ) (_hR : 0 < R) :
    (↑(Finset.range (panDyadicDepth R Q)) : Set ℕ).PairwiseDisjoint
      (panDyadicCell R Q) := by
  intro i hi j hj hij
  change Disjoint (panDyadicCell R Q i) (panDyadicCell R Q j)
  rw [Finset.disjoint_left]
  intro x hxi hxj
  rcases Finset.mem_Ioc.mp hxi with ⟨hilo, hihi⟩
  rcases Finset.mem_Ioc.mp hxj with ⟨hjlo, hjhi⟩
  rcases lt_or_gt_of_ne hij with hijlt | hjilt
  · have hp : 2 ^ (i + 1) ≤ 2 ^ j :=
      (pow_right_strictMono₀ (by norm_num : (1 : ℕ) < 2)).monotone (by omega)
    rw [pow_succ] at hp
    have : 2 * (R * 2 ^ i) ≤ R * 2 ^ j := by nlinarith
    omega
  · have hp : 2 ^ (j + 1) ≤ 2 ^ i :=
      (pow_right_strictMono₀ (by norm_num : (1 : ℕ) < 2)).monotone (by omega)
    rw [pow_succ] at hp
    have : 2 * (R * 2 ^ j) ≤ R * 2 ^ i := by nlinarith
    omega

end

end AnalyticNumberTheory.LargeSieve

end

section

-- Source: MathlibNt.SieveTheory.LiLiuPrereqBuchstabUniform

open Filter

open scoped Topology

namespace LiLiuPrereqBuchstab

theorem rpow_cutoff_bounds_fixed (M : ℕ) {x u : ℝ} (hx : 1 < x) (hu : 1 ≤ u) (huM : u ≤ (M : ℝ)) :
    1 < x ^ (1 / u) ∧ x ^ (1 / (M : ℝ) : ℝ) ≤ x ^ (1 / u) ∧
      x ^ (1 / u) ≤ x ∧ x ≤ (x ^ (1 / u)) ^ M ∧
      Real.log x / Real.log (x ^ (1 / u)) = u := by
  have hx0 : 0 < x := by linarith
  have hu0 : 0 < u := by linarith
  have hpow : 1 < x ^ (1 / u) := Real.one_lt_rpow hx (one_div_pos.mpr hu0)
  refine ⟨hpow, Real.rpow_le_rpow_of_exponent_le hx.le
    (one_div_le_one_div_of_le hu0 huM), ?_, ?_, ?_⟩
  · calc
      _ ≤ x ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx.le
        (by simpa using one_div_le_one_div_of_le zero_lt_one hu)
      _ = x := Real.rpow_one x
  · rw [← Real.rpow_natCast, ← Real.rpow_mul hx0.le]
    calc
      x = x ^ (1 : ℝ) := (Real.rpow_one x).symm
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hx.le (by
        have h : 1 ≤ (M : ℝ) / u := (le_div_iff₀ hu0).2 (by linarith)
        convert h using 1
        ring)
  · rw [Real.log_rpow hx0]
    have hlx := (Real.log_pos hx).ne'
    field_simp

theorem rpow_buchstab_main_eq {x u : ℝ} (hx : 1 < x) (hu : 0 < u) :
    x * buchstab u / Real.log (x ^ (1 / u)) =
      u * buchstab u * x / Real.log x := by
  rw [Real.log_rpow (by linarith : 0 < x)]
  field_simp

theorem buchstab_normalization_pos {x u : ℝ} (hx : 1 < x) (hu : 1 ≤ u) :
    0 < u * buchstab u * x / Real.log x := by
  have hw := buchstab_pos hu
  have hl := Real.log_pos hx
  have hu0 : 0 < u := by linarith
  have hx0 : 0 < x := by linarith
  positivity

theorem roughCount_relative_band_error_fixed (M : ℕ) {x y : ℝ}
    (hy : primeErrorStart ≤ y) (hyx : y ≤ x) (hxy : x ≤ y ^ M) :
    |(roughCount x y : ℝ) /
        (x * buchstab (Real.log x / Real.log y) / Real.log y) - 1| ≤
      2 * buchstabBandConstant M * (buchstabRemainder y + y / x) := by
  have hy1 : 1 < y := by linarith [primeErrorStart_spec.1]
  have hx1 : 1 < x := hy1.trans_le hyx
  have hx0 : 0 < x := by linarith
  have hly : 0 < Real.log y := Real.log_pos hy1
  have hu : 1 ≤ Real.log x / Real.log y := by
    apply (le_div_iff₀ hly).2
    simpa using Real.log_le_log (by linarith : 0 < y) hyx
  have hw := one_half_le_buchstab hu
  have hw0 := buchstab_pos hu
  have hmain : 0 < x * buchstab (Real.log x / Real.log y) / Real.log y := by
    positivity
  have hC : 0 < buchstabBandConstant M := by linarith [buchstabBandConstant_ge M]
  have hr := buchstabRemainder_nonneg hy
  have hA : 0 ≤ buchstabRemainder y + y / x := by positivity
  have he : (roughCount x y : ℝ) /
      (x * buchstab (Real.log x / Real.log y) / Real.log y) - 1 =
      ((roughCount x y : ℝ) -
        x * buchstab (Real.log x / Real.log y) / Real.log y) /
          (x * buchstab (Real.log x / Real.log y) / Real.log y) := by
    field_simp
  rw [he, abs_div, abs_of_pos hmain]
  apply (div_le_iff₀ hmain).2
  apply (roughCount_buchstab_band_error_unrestricted M hy hyx hxy).trans
  have hb : 0 ≤ buchstabBandConstant M *
      (buchstabRemainder y + y / x) * (x / Real.log y) := by positivity
  have hm := mul_le_mul_of_nonneg_left hw hb
  have heq : buchstabBandConstant M *
      (buchstabRemainder y * (x / Real.log y) + y / Real.log y) =
      buchstabBandConstant M * (buchstabRemainder y + y / x) * (x / Real.log y) := by
    field_simp
  rw [heq]
  calc
    _ ≤ 2 * (buchstabBandConstant M * (buchstabRemainder y + y / x) *
        (x / Real.log y) * buchstab (Real.log x / Real.log y)) := by linarith only [hm]
    _ = _ := by ring

theorem roughCount_uniform_error_bound_fixed (M : ℕ) {x u u₀ : ℝ}
    (hx : 1 < x) (hu₀ : 1 < u₀) (hlo : u₀ ≤ u) (hhi : u ≤ (M : ℝ))
    (hstart : primeErrorStart ≤ x ^ (1 / (M : ℝ) : ℝ)) :
    |(roughCount x (x ^ (1 / u)) : ℝ) /
        (u * buchstab u * x / Real.log x) - 1| ≤
      2 * buchstabBandConstant M *
        (buchstabRemainder (x ^ (1 / (M : ℝ) : ℝ)) + x ^ (1 / u₀ - 1)) := by
  have hu : 1 ≤ u := (hu₀.trans_le hlo).le
  have hu0 : 0 < u := by linarith
  have hu₀0 : 0 < u₀ := by linarith
  have hx0 : 0 < x := by linarith
  obtain ⟨_, hlower, hyx, hxy, hlog⟩ := rpow_cutoff_bounds_fixed M hx hu hhi
  have h := roughCount_relative_band_error_fixed M (hstart.trans hlower) hyx hxy
  rw [hlog, rpow_buchstab_main_eq hx hu0] at h
  apply h.trans
  apply mul_le_mul_of_nonneg_left _ (by
    have hC : 0 < buchstabBandConstant M := by linarith [buchstabBandConstant_ge M]
    positivity)
  apply add_le_add
  · exact antitoneOn_buchstabRemainder hstart (hstart.trans hlower) hlower
  · rw [Real.rpow_sub hx0, Real.rpow_one]
    apply div_le_div_of_nonneg_right _ hx0.le
    exact Real.rpow_le_rpow_of_exponent_le hx.le (one_div_le_one_div_of_le hu₀0 hlo)

theorem tendsto_uniform_buchstab_majorant_fixed (M : ℕ) (hM : 2 ≤ M) {u₀ : ℝ} (hu₀ : 1 < u₀) :
    Tendsto (fun x : ℝ => 2 * buchstabBandConstant M *
      (buchstabRemainder (x ^ (1 / (M : ℝ) : ℝ)) + x ^ (1 / u₀ - 1)))
      atTop (𝓝 0) := by
  have hroot : Tendsto (fun x : ℝ => x ^ (1 / (M : ℝ) : ℝ)) atTop atTop :=
    tendsto_rpow_atTop (one_div_pos.mpr (by exact_mod_cast (show 0 < M by omega)))
  have hexp : 0 < 1 - 1 / u₀ := by
    have hu₀0 : 0 < u₀ := by linarith
    have h := (div_lt_one hu₀0).2 hu₀
    linarith
  have hp : Tendsto (fun x : ℝ => x ^ (1 / u₀ - 1)) atTop (𝓝 0) := by
    rw [show 1 / u₀ - 1 = -(1 - 1 / u₀) by ring]
    exact tendsto_rpow_neg_atTop hexp
  simpa only [Function.comp_apply, add_zero, mul_zero] using
    (tendsto_const_nhds.mul ((tendsto_buchstabRemainder.comp hroot).add hp))

theorem roughCount_uniform_buchstab_fixed (M : ℕ) (hM : 2 ≤ M) {u₀ : ℝ} (hu₀ : 1 < u₀)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ X : ℝ, 1 < X ∧ ∀ x ≥ X, ∀ u ∈ Set.Icc u₀ (M : ℝ),
      0 < u * buchstab u * x / Real.log x ∧
      |(roughCount x (x ^ (1 / u)) : ℝ) /
        (u * buchstab u * x / Real.log x) - 1| < ε := by
  have hroot : Tendsto (fun x : ℝ => x ^ (1 / (M : ℝ) : ℝ)) atTop atTop :=
    tendsto_rpow_atTop (one_div_pos.mpr (by exact_mod_cast (show 0 < M by omega)))
  have hsmall := (tendsto_uniform_buchstab_majorant_fixed M hM hu₀).eventually (gt_mem_nhds hε)
  have hlarge := hroot.eventually (eventually_ge_atTop primeErrorStart)
  obtain ⟨X, hX⟩ := eventually_atTop.1 (hsmall.and hlarge)
  refine ⟨max 2 X, lt_of_lt_of_le (by norm_num) (le_max_left _ _), ?_⟩
  intro x hx u hu
  have hx1 : 1 < x := lt_of_lt_of_le (by norm_num) ((le_max_left _ _).trans hx)
  obtain ⟨hεx, hstart⟩ := hX x ((le_max_right _ _).trans hx)
  exact ⟨buchstab_normalization_pos hx1 ((hu₀.trans_le hu.1).le),
    (roughCount_uniform_error_bound_fixed M hx1 hu₀ hu.1 hu.2 hstart).trans_lt hεx⟩

end LiLiuPrereqBuchstab

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.SecondFunctionalContinuousSlab

namespace Wu2008DoubleSieve

open Set MeasureTheory

open scoped BigOperators

def continuousBand {n : ℕ} (c : Fin n → ℝ) (γ η : ℝ) : Set (Fin n → ℝ) :=
  {t | |∑ i, c i * t i - γ| ≤ η}

theorem continuousBand_measurable {n : ℕ} (c : Fin n → ℝ) (γ η : ℝ) :
    MeasurableSet (continuousBand c γ η) := by
  apply measurableSet_le _ measurable_const
  fun_prop

theorem continuousSlice_subset {c d η : ℝ} (hc : 1 ≤ |c|) :
    {x : ℝ | |c * x - d| ≤ η} ⊆ Icc (d / c - η) (d / c + η) := by
  intro x hx
  have hc0 : c ≠ 0 := by intro h; norm_num [h] at hc
  have hmul : c * (x - d / c) = c * x - d := by field_simp
  have habs : |x - d / c| ≤ η := by
    calc
      _ ≤ |c| * |x - d / c| := le_mul_of_one_le_left (abs_nonneg _) hc
      _ = |c * x - d| := by rw [← abs_mul, hmul]
      _ ≤ η := hx
  constructor <;> linarith [(abs_le.mp habs).1, (abs_le.mp habs).2]

theorem continuousSlice_bound {c d η : ℝ} (hc : 1 ≤ |c|) (hη : 0 ≤ η) :
    (∫ x in Icc (1 / 10 : ℝ) (1 / 2) ∩ {x | |c * x - d| ≤ η}, 1 / x) ≤ 20 * η := by
  let s := Icc (1 / 10 : ℝ) (1 / 2) ∩ {x : ℝ | |c * x - d| ≤ η}
  have hs : MeasurableSet s := measurableSet_Icc.inter (measurableSet_le (by fun_prop) measurable_const)
  have hsub : s ⊆ Icc (1 / 10 : ℝ) (1 / 2) := inter_subset_left
  have hgeom : s ⊆ Icc (d / c - η) (d / c + η) :=
    fun _ hx => continuousSlice_subset hc hx.2
  calc
    _ ≤ ∫ _x in s, (10 : ℝ) := by
      apply setIntegral_mono_on ((continuousReciprocal_integrable (le_refl _)).mono_set hsub)
        (continuousOn_const.integrableOn_Icc.mono_set hsub) hs
      intro x hx
      have hx0 := (hsub hx).1
      apply (div_le_iff₀ (by linarith : 0 < x)).mpr
      linarith
    _ = 10 * volume.real s := by rw [setIntegral_const]; simp [mul_comm]
    _ ≤ 10 * volume.real (Icc (d / c - η) (d / c + η)) :=
      mul_le_mul_of_nonneg_left (measureReal_mono hgeom (by simp only [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)) (by norm_num)
    _ = 20 * η := by rw [Real.volume_real_Icc_of_le (by linarith)]; ring

theorem continuousCube_fubini {n : ℕ} (j : Fin (n + 1))
    (f : (Fin (n + 1) → ℝ) → ℝ) (hf : IntegrableOn f (continuousCube (n + 1))) :
    (∫ t in continuousCube (n + 1), f t) =
      ∫ s in continuousCube n, ∫ x in Icc (1 / 10 : ℝ) (1 / 2), f (j.insertNth x s) := by
  let μ : Measure ℝ := volume.restrict (Icc (1 / 10 : ℝ) (1 / 2))
  have hf' : Integrable f (Measure.pi fun _ : Fin (n + 1) => μ) := by
    simpa only [IntegrableOn, continuousCube, volume_pi, Measure.restrict_pi_pi] using hf
  have e := (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => μ) j).symm
  have he := (e.integrable_comp_emb (MeasurableEquiv.measurableEmbedding _)).mpr hf'
  have hi := e.integral_comp' f
  have he' : Integrable (fun p : ℝ × (Fin n → ℝ) => f (j.insertNth p.1 p.2))
      (μ.prod (Measure.pi fun _ : Fin n => μ)) := by
    simpa only [Function.comp_def, MeasurableEquiv.piFinSuccAbove_symm_apply,
      Fin.insertNthEquiv, Equiv.coe_fn_mk] using he
  have hi' : (∫ p : ℝ × (Fin n → ℝ), f (j.insertNth p.1 p.2)
      ∂(μ.prod (Measure.pi fun _ : Fin n => μ))) =
      ∫ t, f t ∂(Measure.pi fun _ : Fin (n + 1) => μ) := by
    simpa only [Function.comp_def, MeasurableEquiv.piFinSuccAbove_symm_apply,
      Fin.insertNthEquiv, Equiv.coe_fn_mk] using hi
  rw [integral_prod_symm _ he'] at hi'
  simpa only [continuousCube, volume_pi, Measure.restrict_pi_pi] using hi'.symm

theorem continuousDensity_insertNth {n : ℕ} (j : Fin (n + 1)) (x : ℝ) (s : Fin n → ℝ) :
    continuousDensity (j.insertNth x s) = (1 / x) * continuousDensity s := by
  unfold continuousDensity
  rw [Fin.prod_univ_succAbove _ j]
  simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]

theorem continuousAffine_insertNth {n : ℕ} (j : Fin (n + 1))
    (c : Fin (n + 1) → ℝ) (x : ℝ) (s : Fin n → ℝ) (γ : ℝ) :
    (∑ i, c i * (j.insertNth x s : Fin (n + 1) → ℝ) i) - γ =
      c j * x - (γ - ∑ i, c (j.succAbove i) * s i) := by
  rw [Fin.sum_univ_succAbove _ j]
  simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
  ring

theorem continuousSlab_factorization {n : ℕ} (j : Fin (n + 1))
    (c : Fin (n + 1) → ℝ) (γ η : ℝ) :
    (∫ t in continuousCube (n + 1) ∩ continuousBand c γ η, continuousDensity t) =
      ∫ s in continuousCube n, continuousDensity s *
        ∫ x in Icc (1 / 10 : ℝ) (1 / 2) ∩
          {x | |c j * x - (γ - ∑ i, c (j.succAbove i) * s i)| ≤ η}, 1 / x := by
  classical
  have hb := continuousBand_measurable c γ η
  rw [← setIntegral_indicator hb, continuousCube_fubini j _
    ((continuousDensity_integrable (n + 1)).indicator hb)]
  apply integral_congr_ae
  filter_upwards [] with s
  have hi (x : ℝ) : (continuousBand c γ η).indicator continuousDensity (j.insertNth x s) =
      {x : ℝ | |c j * x - (γ - ∑ i, c (j.succAbove i) * s i)| ≤ η}.indicator
        (fun x => 1 / x) x * continuousDensity s := by
    simp only [Set.indicator_apply, continuousBand, mem_ofPred_eq,
      continuousAffine_insertNth, continuousDensity_insertNth]
    split_ifs <;> simp
  simp_rw [hi]
  rw [integral_mul_const, setIntegral_indicator (measurableSet_le (by fun_prop) measurable_const),
    mul_comm]

theorem continuousSlab_bound_succ {n : ℕ} (j : Fin (n + 1))
    (c : Fin (n + 1) → ℝ) (γ η : ℝ) (hc : 1 ≤ |c j|) (hη : 0 ≤ η) :
    (∫ t in continuousCube (n + 1) ∩ continuousBand c γ η, continuousDensity t) ≤
      (4 : ℝ) ^ n * (20 * η) := by
  rw [continuousSlab_factorization j]
  calc
    _ ≤ ∫ s in continuousCube n, continuousDensity s * (20 * η) := by
      refine integral_mono_of_nonneg ?_ ((continuousDensity_integrable n).mul_const (20 * η)) ?_
      · filter_upwards [ae_restrict_mem (continuousCube_measurable n)] with s hs
        apply mul_nonneg (continuousDensity_nonneg hs)
        apply setIntegral_nonneg (measurableSet_Icc.inter (measurableSet_le (by fun_prop) measurable_const))
        intro x hx
        exact div_nonneg zero_le_one (by linarith [hx.1.1])
      · filter_upwards [ae_restrict_mem (continuousCube_measurable n)] with s hs
        exact mul_le_mul_of_nonneg_left (continuousSlice_bound hc hη) (continuousDensity_nonneg hs)
    _ = (∫ s in continuousCube n, continuousDensity s) * (20 * η) := integral_mul_const _ _
    _ ≤ _ := mul_le_mul_of_nonneg_right (continuousCube_integral_bounds n).2 (by positivity)

theorem continuousSlab_bounds {n : ℕ} (j : Fin n) (c : Fin n → ℝ)
    (γ η : ℝ) (hc : 1 ≤ |c j|) (hη : 0 ≤ η) :
    0 ≤ (∫ t in continuousCube n ∩ continuousBand c γ η, continuousDensity t) ∧
      (∫ t in continuousCube n ∩ continuousBand c γ η, continuousDensity t) ≤
        (4 : ℝ) ^ (n - 1) * (20 * η) := by
  constructor
  · apply setIntegral_nonneg ((continuousCube_measurable n).inter (continuousBand_measurable c γ η))
    intro t ht
    exact continuousDensity_nonneg ht.1
  · cases n with
    | zero => exact Fin.elim0 j
    | succ n => simpa only [Nat.add_sub_cancel] using continuousSlab_bound_succ j c γ η hc hη

theorem continuousHyperplane_integral_zero {n : ℕ} (j : Fin n) (c : Fin n → ℝ)
    (γ : ℝ) (hc : 1 ≤ |c j|) :
    (∫ t in continuousCube n ∩ {t | ∑ i, c i * t i = γ}, continuousDensity t) = 0 := by
  have h := continuousSlab_bounds j c γ 0 hc (le_refl _)
  have hz : (∫ t in continuousCube n ∩ continuousBand c γ 0, continuousDensity t) = 0 :=
    le_antisymm (by simpa only [mul_zero] using h.2) h.1
  simpa [continuousBand, sub_eq_zero] using hz

theorem continuousHyperplane_null {n : ℕ} (j : Fin n) (c : Fin n → ℝ)
    (γ : ℝ) (hc : 1 ≤ |c j|) :
    volume (continuousCube n ∩ {t | ∑ i, c i * t i = γ}) = 0 := by
  let s := continuousCube n ∩ {t | ∑ i, c i * t i = γ}
  have hs : MeasurableSet s := (continuousCube_measurable n).inter
    (measurableSet_eq_fun (by fun_prop) measurable_const)
  have hf : IntegrableOn continuousDensity s :=
    (continuousDensity_integrable n).mono_set inter_subset_left
  have hpos : ∀ᵐ t ∂volume.restrict s, 0 < continuousDensity t :=
    (ae_restrict_mem hs).mono (fun _ ht => continuousDensity_pos ht.1)
  have hz := (integral_eq_zero_iff_of_nonneg_ae (hpos.mono (fun _ ht => ht.le)) hf).mp
    (continuousHyperplane_integral_zero j c γ hc)
  have hfalse : ∀ᵐ t ∂volume.restrict s, False := by
    filter_upwards [hpos, hz] with t ht hz
    exact (ne_of_gt ht) hz
  simpa only [ae_iff, not_false_eq_true, Set.ofPred_true, Measure.restrict_apply_univ] using hfalse

def continuousLowerCoefficients (n : ℕ) (i : Fin (n + 1)) : ℝ :=
  if i = Fin.last n then 2 else 1

theorem continuousLower_sum {n : ℕ} (t : Fin (n + 1) → ℝ) :
    (∑ i, continuousLowerCoefficients n i * t i) = (∑ i, t i) + t (Fin.last n) := by
  classical
  calc
    _ = ∑ i, (t i + if i = Fin.last n then t i else 0) := by
      apply Finset.sum_congr rfl
      intro i _
      unfold continuousLowerCoefficients
      split_ifs <;> ring
    _ = _ := by rw [Finset.sum_add_distrib]; simp

def continuousLowerFace {n : ℕ} (φ η : ℝ) : Set (Fin (n + 1) → ℝ) :=
  {t | |φ - (∑ i, t i) - t (Fin.last n)| ≤ η}

def continuousCapFace {n : ℕ} (φ b η : ℝ) : Set (Fin n → ℝ) :=
  {t | |φ - (∑ i, t i) - b| ≤ η}

theorem continuousLowerFace_eq {n : ℕ} (φ η : ℝ) :
    continuousLowerFace (n := n) φ η = continuousBand (continuousLowerCoefficients n) φ η := by
  ext t
  simp only [continuousLowerFace, continuousBand, mem_ofPred_eq, continuousLower_sum]
  rw [show (∑ i, t i) + t (Fin.last n) - φ = -(φ - (∑ i, t i) - t (Fin.last n)) by ring, abs_neg]

theorem continuousCapFace_eq {n : ℕ} (φ b η : ℝ) :
    continuousCapFace (n := n) φ b η = continuousBand (fun _ => 1) (φ - b) η := by
  ext t
  simp only [continuousCapFace, continuousBand, mem_ofPred_eq, one_mul]
  rw [show (∑ i, t i) - (φ - b) = -(φ - (∑ i, t i) - b) by ring, abs_neg]

theorem continuousLowerFace_bounds {n : ℕ} (φ η : ℝ) (hη : 0 ≤ η) :
    0 ≤ (∫ t in continuousCube (n + 1) ∩ continuousLowerFace φ η, continuousDensity t) ∧
      (∫ t in continuousCube (n + 1) ∩ continuousLowerFace φ η, continuousDensity t) ≤
        (4 : ℝ) ^ n * (20 * η) := by
  rw [continuousLowerFace_eq]
  simpa only [Nat.add_sub_cancel] using
    continuousSlab_bounds (Fin.last n) (continuousLowerCoefficients n) φ η
      (by norm_num [continuousLowerCoefficients]) hη

theorem continuousCapFace_bounds {n : ℕ} (j : Fin n) (φ b η : ℝ) (hη : 0 ≤ η) :
    0 ≤ (∫ t in continuousCube n ∩ continuousCapFace φ b η, continuousDensity t) ∧
      (∫ t in continuousCube n ∩ continuousCapFace φ b η, continuousDensity t) ≤
        (4 : ℝ) ^ (n - 1) * (20 * η) := by
  rw [continuousCapFace_eq]
  exact continuousSlab_bounds j (fun _ => 1) (φ - b) η (by norm_num) hη

theorem continuousLowerFace_null {n : ℕ} (φ : ℝ) :
    volume (continuousCube (n + 1) ∩ continuousLowerFace (n := n) φ 0) = 0 := by
  rw [continuousLowerFace_eq]
  simpa [continuousBand, sub_eq_zero] using
    continuousHyperplane_null (Fin.last n) (continuousLowerCoefficients n) φ
      (by norm_num [continuousLowerCoefficients])

theorem continuousCapFace_null {n : ℕ} (j : Fin n) (φ b : ℝ) :
    volume (continuousCube n ∩ continuousCapFace (n := n) φ b 0) = 0 := by
  rw [continuousCapFace_eq]
  simpa [continuousBand, sub_eq_zero] using
    continuousHyperplane_null j (fun _ => 1) (φ - b) (by norm_num)

end Wu2008DoubleSieve

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.SecondFunctionalReciprocalGrid

namespace Wu2008DoubleSieve

open Set MeasureTheory

open scoped BigOperators

noncomputable def gridWidth (k : ℕ) : ℝ := (2 / 5 : ℝ) / (k + 1)

noncomputable def gridNode (k j : ℕ) : ℝ := 1 / 10 + j * gridWidth k

abbrev GridIndex (n k : ℕ) := Fin n → Fin (k + 1)

def gridInterval (k : ℕ) (j : Fin (k + 1)) : Set ℝ :=
  {x | gridNode k j ≤ x ∧ x ≤ gridNode k (j.val + 1) ∧
    (j.val = 0 ∨ gridNode k j < x)}

def gridCell {n k : ℕ} (a : GridIndex n k) : Set (Fin n → ℝ) :=
  Set.pi Set.univ (fun i => gridInterval k (a i))

noncomputable def gridLower {n k : ℕ} (a : GridIndex n k) (i : Fin n) : ℝ :=
  gridNode k (a i)

noncomputable def gridUpper {n k : ℕ} (a : GridIndex n k) (i : Fin n) : ℝ :=
  gridNode k ((a i).val + 1)

noncomputable def gridCenter {n k : ℕ} (a : GridIndex n k) (i : Fin n) : ℝ :=
  (gridLower a i + gridUpper a i) / 2

theorem gridWidth_pos (k : ℕ) : 0 < gridWidth k := by
  unfold gridWidth
  positivity

theorem gridNode_zero (k : ℕ) : gridNode k 0 = 1 / 10 := by simp [gridNode]

theorem gridNode_last (k : ℕ) : gridNode k (k + 1) = 1 / 2 := by
  have h : (k : ℝ) + 1 ≠ 0 := by positivity
  simp only [gridNode, gridWidth, Nat.cast_add, Nat.cast_one]
  field_simp
  ring

theorem gridNode_strictMono (k : ℕ) : StrictMono (gridNode k) := by
  intro i j hij
  exact add_lt_add_right (mul_lt_mul_of_pos_right (show (i : ℝ) < (j : ℝ) by exact_mod_cast hij)
    (gridWidth_pos k)) _

theorem gridNode_step (k j : ℕ) : gridNode k (j + 1) = gridNode k j + gridWidth k := by
  simp only [gridNode, Nat.cast_add, Nat.cast_one]
  ring

theorem gridLower_bounds {n k : ℕ} (a : GridIndex n k) (i : Fin n) :
    1 / 10 ≤ gridLower a i ∧ gridLower a i < gridUpper a i ∧ gridUpper a i ≤ 1 / 2 := by
  refine ⟨?_, ?_, ?_⟩
  · simpa [gridLower, gridNode_zero] using (gridNode_strictMono k).monotone (Nat.zero_le (a i).val)
  · exact gridNode_strictMono k (Nat.lt_succ_self _)
  · simpa [gridUpper, gridNode_last] using (gridNode_strictMono k).monotone (a i).isLt

theorem gridInterval_measurable (k : ℕ) (j : Fin (k + 1)) : MeasurableSet (gridInterval k j) := by
  by_cases hj : j.val = 0
  · have : gridInterval k j = Icc (gridNode k j) (gridNode k (j.val + 1)) := by
      ext x; simp [gridInterval, hj]
    rw [this]; exact measurableSet_Icc
  · have : gridInterval k j = Ioc (gridNode k j) (gridNode k (j.val + 1)) := by
      ext x; simp only [gridInterval, mem_ofPred_eq, hj, false_or, mem_Ioc]
      exact ⟨fun h => ⟨h.2.2, h.2.1⟩, fun h => ⟨h.1.le, h.2, h.1⟩⟩
    rw [this]; exact measurableSet_Ioc

theorem gridCell_measurable {n k : ℕ} (a : GridIndex n k) : MeasurableSet (gridCell a) :=
  MeasurableSet.pi Set.countable_univ (fun i _ => gridInterval_measurable k (a i))

theorem gridCell_subset_closed {n k : ℕ} (a : GridIndex n k) :
    gridCell a ⊆ continuousRectangle (gridLower a) (gridUpper a) := by
  intro t ht i hi
  exact ⟨(ht i hi).1, (ht i hi).2.1⟩

theorem gridClosed_subset_cube {n k : ℕ} (a : GridIndex n k) :
    continuousRectangle (gridLower a) (gridUpper a) ⊆ continuousCube n := by
  intro t ht i hi
  exact ⟨(gridLower_bounds a i).1.trans (ht i hi).1,
    (ht i hi).2.trans (gridLower_bounds a i).2.2⟩

theorem gridInterval_exists (k : ℕ) {x : ℝ} (hx : x ∈ Icc (1 / 10 : ℝ) (1 / 2)) :
    ∃ j : Fin (k + 1), x ∈ gridInterval k j := by
  have he : ∃ j : ℕ, x ≤ gridNode k (j + 1) := ⟨k, by simpa [gridNode_last] using hx.2⟩
  let j := Nat.find he
  have hu : x ≤ gridNode k (j + 1) := Nat.find_spec he
  have hj : j ≤ k := Nat.find_min' he (by simpa [gridNode_last] using hx.2)
  refine ⟨⟨j, by omega⟩, ?_⟩
  change gridNode k j ≤ x ∧ x ≤ gridNode k (j + 1) ∧ (j = 0 ∨ gridNode k j < x)
  by_cases hz : j = 0
  · exact ⟨by simpa [hz, gridNode_zero] using hx.1, hu, Or.inl hz⟩
  · have hl : gridNode k j < x := by
      have hm := Nat.find_min he (show j - 1 < j by omega)
      have hjj : j - 1 + 1 = j := by omega
      rw [hjj] at hm
      exact lt_of_not_ge hm
    exact ⟨hl.le, hu, Or.inr hl⟩

theorem gridInterval_unique {k : ℕ} {a b : Fin (k + 1)} {x : ℝ}
    (ha : x ∈ gridInterval k a) (hb : x ∈ gridInterval k b) : a = b := by
  suffices h : ¬ a.val < b.val by
    have h' : ¬ b.val < a.val := by
      intro hba
      have hnode := (gridNode_strictMono k).monotone (show b.val + 1 ≤ a.val by omega)
      have hstrict : gridNode k a < x := ha.2.2.resolve_left (by omega)
      linarith [hb.2.1]
    exact Fin.ext (by omega)
  intro hab
  have hnode := (gridNode_strictMono k).monotone (show a.val + 1 ≤ b.val by omega)
  have hstrict : gridNode k b < x := hb.2.2.resolve_left (by omega)
  linarith [ha.2.1]

theorem gridCell_partition {n k : ℕ} {t : Fin n → ℝ} :
    t ∈ continuousCube n ↔ ∃! a : GridIndex n k, t ∈ gridCell a := by
  constructor
  · intro ht
    choose a ha using fun i => gridInterval_exists k (ht i (mem_univ i))
    refine ⟨a, fun i _ => ha i, ?_⟩
    intro b hb
    funext i
    exact gridInterval_unique (hb i (mem_univ i)) (ha i)
  · rintro ⟨a, ha, _⟩
    exact gridClosed_subset_cube a (gridCell_subset_closed a ha)

theorem gridCell_disjoint {n k : ℕ} {a b : GridIndex n k} (hab : a ≠ b) :
    Disjoint (gridCell a) (gridCell b) := by
  rw [Set.disjoint_left]
  intro t ha hb
  apply hab
  funext i
  exact gridInterval_unique (ha i (mem_univ i)) (hb i (mem_univ i))

theorem gridCenter_mem {n k : ℕ} (a : GridIndex n k) : gridCenter a ∈ gridCell a := by
  intro i _
  have h := (gridLower_bounds a i).2.1
  change gridLower a i ≤ (gridLower a i + gridUpper a i) / 2 ∧
    (gridLower a i + gridUpper a i) / 2 ≤ gridUpper a i ∧
    ((a i).val = 0 ∨ gridLower a i < (gridLower a i + gridUpper a i) / 2)
  exact ⟨by linarith, by linarith, Or.inr (by linarith)⟩

theorem gridCell_oscillation {n k : ℕ} {a : GridIndex n k} {s t : Fin n → ℝ}
    (hs : s ∈ gridCell a) (ht : t ∈ gridCell a) (i : Fin n) : |s i - t i| ≤ gridWidth k := by
  have hsi := hs i (mem_univ i)
  have hti := ht i (mem_univ i)
  have hw := gridNode_step k (a i).val
  rw [abs_le]
  constructor <;> linarith [hsi.1, hsi.2.1, hti.1, hti.2.1]

theorem gridWidth_arbitrarily_small {ε : ℝ} (hε : 0 < ε) :
    ∃ k : ℕ, gridWidth k < ε := by
  obtain ⟨k, hk⟩ := exists_nat_gt ((2 / 5 : ℝ) / ε)
  refine ⟨k, ?_⟩
  unfold gridWidth
  apply (div_lt_iff₀ (by positivity : (0 : ℝ) < k + 1)).mpr
  have hh := (div_lt_iff₀ hε).mp hk
  nlinarith

end Wu2008DoubleSieve

end
