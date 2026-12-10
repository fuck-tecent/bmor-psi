import Mathlib
import Conjectures.Goldbach.GouRatiosQuadraticPrimes.AngularWindow
import Conjectures.Goldbach.GouRatiosQuadraticPrimes.Detector
import Conjectures.Goldbach.GouRatiosQuadraticPrimes.DifferentiatedRatios
import Conjectures.Goldbach.GouRatiosQuadraticPrimes.SingularSeries
import Conjectures.Goldbach.GouRatiosQuadraticPrimes.MellinSmooth

/-!
# Sharp short-interval cutoff and geometric telescoping for `Λ(n^2 + 1)`

Converts the smooth asymptotic `MellinSmooth.quadratic_smooth` into:
1. `integral_smoothBump_bounds`: `(b - a) - 2v ≤ ∫_0^∞ smoothBump a b v ≤ b - a`.
2. `sum_vonMangoldt_Ioc_le`: trivial upper bound on any interval `(A, B]`.
3. `sharp_short_interval`: sharp asymptotic on `(⌊(1 - ρ) Y⌋₊, ⌊(1 + ρ) Y⌋₊]`
   by bounding the two `v * Y`-wide transition strips trivially with `v = Y ^ (-ω)`.
4. `quadratic_primes_asymptotic`: exact geometric telescoping down to a constant
   threshold `2 * Y₀`, proving Theorem 1.4 (`Conjectures.Goldbach.GouRatiosQuadraticPrimes`).
-/

open Complex Real Set Filter Topology MeasureTheory
open scoped BigOperators

namespace GouQuadPrimes

noncomputable section

/-- Mass bounds for the smooth bump `smoothBump a b v` on `(0, ∞)`. -/
lemma integral_smoothBump_bounds {a b v : ℝ} (ha : 0 < a) (hab : a < b)
    (hv : 0 < v) (hgap : 4 * v ≤ b - a) :
    (b - a) - 2 * v ≤ (∫ u in Set.Ioi (0 : ℝ), smoothBump a b v u) ∧
    (∫ u in Set.Ioi (0 : ℝ), smoothBump a b v u) ≤ b - a := by
  have hcont : Continuous (smoothBump a b v) := (smoothBump_contDiff a b v).continuous
  have hint_Ioc : IntegrableOn (smoothBump a b v) (Set.Ioc a b) volume :=
    hcont.continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have heq : (∫ u in Set.Ioi (0 : ℝ), smoothBump a b v u) =
      ∫ u in Set.Ioc a b, smoothBump a b v u := by
    rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioc]
    congr 1; ext u
    by_cases hmem : u ∈ Set.Ioo a b
    · simp [Set.mem_Ioi.mpr (lt_trans ha hmem.1), Set.mem_Ioc.mpr ⟨hmem.1, hmem.2.le⟩]
    · simp [Set.indicator, smoothBump_eq_zero_of_not_mem hv hmem]
  rw [heq]
  constructor
  · have hsub : Set.Ioc (a + v) (b - v) ⊆ Set.Ioc a b := fun u hu => ⟨by linarith [hu.1], by linarith [hu.2]⟩
    have hlow1 : (∫ u in Set.Ioc (a + v) (b - v), smoothBump a b v u) ≤
        ∫ u in Set.Ioc a b, smoothBump a b v u :=
      MeasureTheory.setIntegral_mono_set hint_Ioc
        (Filter.Eventually.of_forall fun u => smoothBump_nonneg a b v u)
        (Filter.Eventually.of_forall hsub)
    have hlow2 : ∫ u in Set.Ioc (a + v) (b - v), smoothBump a b v u = (b - a) - 2 * v := by
      have h1 : ∀ u ∈ Set.Ioc (a + v) (b - v), smoothBump a b v u = 1 := fun u hu =>
        smoothBump_eq_one_of_mem hv hu.1.le hu.2
      rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioc h1,
        MeasureTheory.setIntegral_const, Measure.real_def, Real.volume_Ioc,
        ENNReal.toReal_ofReal (by linarith), smul_eq_mul, mul_one]
      ring
    linarith
  · have hup : (∫ u in Set.Ioc a b, smoothBump a b v u) ≤ ∫ _ in Set.Ioc a b, (1 : ℝ) :=
      MeasureTheory.setIntegral_mono_on hint_Ioc
        (integrableOn_const (hs := measure_Ioc_lt_top.ne)) measurableSet_Ioc
        fun u _ => smoothBump_le_one a b v u
    rw [MeasureTheory.setIntegral_const, Measure.real_def, Real.volume_Ioc,
      ENNReal.toReal_ofReal (by linarith), smul_eq_mul, mul_one] at hup
    exact hup

/-- Trivial upper bound for `∑_{n ∈ (⌊A⌋₊, ⌊B⌋₊]} Λ(n^2 + 1)`. -/
lemma sum_vonMangoldt_Ioc_le {A B : ℝ} (hA : 0 ≤ A) (hAB : A ≤ B) (hB : 2 ≤ B) :
    (∑ n ∈ Finset.Ioc (Nat.floor A) (Nat.floor B),
      ArithmeticFunction.vonMangoldt (n ^ 2 + 1)) ≤
    (B - A + 1) * (3 * Real.log B) := by
  have hB_pos : 0 < B := by linarith
  have hterm : ∀ n ∈ Finset.Ioc (Nat.floor A) (Nat.floor B),
      ArithmeticFunction.vonMangoldt (n ^ 2 + 1) ≤ 3 * Real.log B := by
    intro n hn
    have hn_le : (n : ℝ) ≤ B := (Nat.le_floor_iff hB_pos.le).mp (Finset.mem_Ioc.mp hn).2
    have hsq_le : ((n ^ 2 + 1 : ℕ) : ℝ) ≤ B ^ 3 := by
      push_cast
      have hn_nn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      have h1 : (n : ℝ) ^ 2 ≤ B ^ 2 := by nlinarith
      nlinarith
    calc
      ArithmeticFunction.vonMangoldt (n ^ 2 + 1) ≤ Real.log ((n ^ 2 + 1 : ℕ) : ℝ) :=
        ArithmeticFunction.vonMangoldt_le_log
      _ ≤ Real.log (B ^ 3) := Real.log_le_log (by positivity) hsq_le
      _ = 3 * Real.log B := by rw [Real.log_pow]; norm_num
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [Finset.sum_const, Nat.card_Ioc, nsmul_eq_mul]
  have hfl_le : Nat.floor A ≤ Nat.floor B := Nat.floor_mono hAB
  have hcard : ((Nat.floor B - Nat.floor A : ℕ) : ℝ) ≤ B - A + 1 := by
    rw [Nat.cast_sub hfl_le]
    have h1 : (Nat.floor B : ℝ) ≤ B := Nat.floor_le hB_pos.le
    have h2 : A < (Nat.floor A : ℝ) + 1 := Nat.lt_floor_add_one A
    linarith
  have hlog_nn : 0 ≤ 3 * Real.log B := mul_nonneg (by norm_num) (Real.log_nonneg (by linarith))
  exact mul_le_mul_of_nonneg_right hcard hlog_nn

private lemma sum_Ioc_split {f : ℕ → ℝ} {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c) :
    (∑ n ∈ Finset.Ioc a b, f n) + (∑ n ∈ Finset.Ioc b c, f n) = ∑ n ∈ Finset.Ioc a c, f n := by
  rw [← Finset.sum_union (Finset.disjoint_left.mpr fun x hx1 hx2 => by
    rw [Finset.mem_Ioc] at hx1 hx2; omega)]
  congr 1; ext x; simp only [Finset.mem_union, Finset.mem_Ioc]; omega

set_option maxHeartbeats 400000 in
/-- Sharp short-interval asymptotic on `(⌊(1 - ρ) Y⌋₊, ⌊(1 + ρ) Y⌋₊]` with `ρ = w.r₀ / 4`. -/
lemma sharp_short_interval {L : ℕ → ℂ → ℂ} {B : ℂ → ℂ} {ω : ℝ}
    (hω0 : 0 < ω) (hω_le : ω ≤ 1 / 2)
    (hL : AngleCond L) (hB : BetaCond B) (hRC : RatiosCond L B ω)
    (hGRH : ∀ k : ℕ, 0 < k → ∀ s : ℂ, 0 < s.re → s.re < 1 → L k s = 0 → s.re = 1 / 2)
    (w : AngularWindowData 15 (1 / 16)) {ε : ℝ} (hε : 0 < ε) :
    ∃ C Y₀ : ℝ, 0 < C ∧ 4 ≤ Y₀ ∧
      ∀ Y : ℝ, Y₀ ≤ Y →
        |(∑ n ∈ Finset.Ioc (Nat.floor ((1 - w.r₀ / 4) * Y)) (Nat.floor ((1 + w.r₀ / 4) * Y)),
            ArithmeticFunction.vonMangoldt (n ^ 2 + 1)) -
          (2 * (w.r₀ / 4) * Y) * SConst| ≤ C * Y ^ (1 - ω + ε) := by
  let ρ : ℝ := w.r₀ / 4
  have hρ_pos : 0 < ρ := by dsimp [ρ]; linarith [w.hr₀_pos]
  have hρ_le : ρ ≤ 1 / 256 := by dsimp [ρ]; linarith [w.hr₀_le]
  let a : ℝ := 1 - ρ
  let b : ℝ := 1 + ρ
  have ha_pos : 0 < a := by dsimp [a]; linarith
  have hab : a < b := by dsimp [a, b]; linarith
  obtain ⟨C_sm, X_sm, hC_sm, hX_sm, hsm⟩ := quadratic_smooth hω0 hω_le hL hB hRC hGRH w
    (a := a) (b := b) (by dsimp [a, ρ]; linarith) hab (by dsimp [b, ρ]; linarith) hε
  let Y₀ : ℝ := max (max 4 X_sm) ((4 / (2 * ρ)) ^ (1 / ω))
  have hY₀_ge4 : 4 ≤ Y₀ := le_trans (le_max_left _ _) (le_max_left _ _)
  let C_edge : ℝ := 12 * (1 / ε) * 2 ^ ε
  let C_tot : ℝ := C_sm + 2 * SConst + 2 * C_edge + 1
  have hS_pos : 0 < SConst := SConst_hasProd_and_pos.2
  refine ⟨C_tot, Y₀, by dsimp [C_tot, C_edge]; positivity, hY₀_ge4, fun Y hY => ?_⟩
  have hY4 : 4 ≤ Y := le_trans hY₀_ge4 hY
  have hY1 : 1 ≤ Y := by linarith
  have hY_pos : 0 < Y := by linarith
  have hY_sm : X_sm ≤ Y := le_trans (le_trans (le_max_right 4 X_sm) (le_max_left _ _)) hY
  let v : ℝ := Y ^ (-ω)
  have hv_pos : 0 < v := Real.rpow_pos_of_pos hY_pos (-ω)
  have hgap : 4 * v ≤ b - a := by
    have hpow : (4 / (2 * ρ)) ^ (1 / ω) ≤ Y := le_trans (le_max_right _ _) hY
    have h1 := Real.rpow_le_rpow (by positivity) hpow hω0.le
    rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hω0.ne', Real.rpow_one] at h1
    have hv_inv : v⁻¹ = Y ^ ω := by dsimp [v]; rw [Real.rpow_neg hY_pos.le, inv_inv]
    rw [← hv_inv, div_le_iff₀ (by positivity), inv_mul_eq_div, le_div_iff₀ hv_pos] at h1
    have hba : b - a = 2 * ρ := by dsimp [a, b]; ring
    linarith
  have hsm_Y := hsm Y hY_sm
  change |∑ n ∈ Finset.Icc 1 (Nat.floor (2 * Y)),
      ArithmeticFunction.vonMangoldt (n ^ 2 + 1) * smoothBump a b v ((n : ℝ) / Y) -
      Y * SConst * ∫ u in Set.Ioi (0 : ℝ), smoothBump a b v u| ≤
    C_sm * Y ^ (1 - ω + ε) at hsm_Y
  have hmass := integral_smoothBump_bounds ha_pos hab hv_pos hgap
  have hba : b - a = 2 * ρ := by dsimp [a, b]; ring
  rw [hba] at hmass
  have hYv : Y * v = Y ^ (1 - ω) := by
    dsimp only [v]
    calc
      Y * Y ^ (-ω) = Y ^ (1 : ℝ) * Y ^ (-ω) := by rw [Real.rpow_one]
      _ = Y ^ ((1 : ℝ) + -ω) := (Real.rpow_add hY_pos _ _).symm
      _ = Y ^ (1 - ω) := by rw [sub_eq_add_neg]
  have hY1w_le : Y ^ (1 - ω) ≤ Y ^ (1 - ω + ε) :=
    Real.rpow_le_rpow_of_exponent_le hY1 (by linarith)
  have h1_le_Y1w : (1 : ℝ) ≤ Y ^ (1 - ω) := Real.one_le_rpow hY1 (by linarith)
  have hlog2Y : 3 * Real.log (2 * Y) ≤ 6 * (1 / ε) * 2 ^ ε * Y ^ ε := by
    have h1 : Real.log (2 * Y) ≤ (1 / ε) * (2 * Y) ^ ε := by
      have h := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos (show 0 < 2 * Y by positivity) ε)
      rw [Real.log_rpow (by positivity)] at h
      rw [one_div, inv_mul_eq_div, le_div_iff₀ hε]; linarith
    rw [Real.mul_rpow (by norm_num) hY_pos.le] at h1
    have hnn : 0 ≤ (1 / ε) * (2 ^ ε * Y ^ ε) := by positivity
    nlinarith
  have hedge_val : (v * Y + 1) * (3 * Real.log (2 * Y)) ≤ C_edge * Y ^ (1 - ω + ε) := by
    have hvY_eq : v * Y = Y ^ (1 - ω) := by rw [mul_comm, hYv]
    rw [hvY_eq]
    have hsum2 : Y ^ (1 - ω) + 1 ≤ 2 * Y ^ (1 - ω) := by linarith
    have hpow_add : Y ^ (1 - ω) * Y ^ ε = Y ^ (1 - ω + ε) := (Real.rpow_add hY_pos _ _).symm
    calc
      (Y ^ (1 - ω) + 1) * (3 * Real.log (2 * Y))
        ≤ (2 * Y ^ (1 - ω)) * (6 * (1 / ε) * 2 ^ ε * Y ^ ε) :=
          mul_le_mul hsum2 hlog2Y (mul_nonneg (by norm_num) (Real.log_nonneg (by linarith))) (by positivity)
      _ = C_edge * (Y ^ (1 - ω) * Y ^ ε) := by dsimp [C_edge]; ring
      _ = C_edge * Y ^ (1 - ω + ε) := by rw [hpow_add]
  -- Lower bound: `smoothBump a b v (n / Y)` is supported in `Ioc ⌊a Y⌋₊ ⌊b Y⌋₊` and `≤ 1`
  have hlow_sum : (∑ n ∈ Finset.Icc 1 (Nat.floor (2 * Y)),
        ArithmeticFunction.vonMangoldt (n ^ 2 + 1) * smoothBump a b v ((n : ℝ) / Y)) ≤
      ∑ n ∈ Finset.Ioc (Nat.floor (a * Y)) (Nat.floor (b * Y)),
        ArithmeticFunction.vonMangoldt (n ^ 2 + 1) := by
    have hsub : Finset.Ioc (Nat.floor (a * Y)) (Nat.floor (b * Y)) ⊆ Finset.Icc 1 (Nat.floor (2 * Y)) := by
      intro n hn
      rw [Finset.mem_Ioc] at hn
      rw [Finset.mem_Icc]
      have ha1 : 1 ≤ Nat.floor (a * Y) := Nat.le_floor (by
        have h1 : (1 : ℝ) ≤ a * Y := by dsimp [a]; nlinarith [hρ_le, hY4]
        simpa using h1)
      have hb2 : Nat.floor (b * Y) ≤ Nat.floor (2 * Y) := Nat.floor_mono (by dsimp [b]; nlinarith [hρ_le, hY4])
      omega
    have hsplit_sum : (∑ n ∈ Finset.Icc 1 (Nat.floor (2 * Y)),
          ArithmeticFunction.vonMangoldt (n ^ 2 + 1) * smoothBump a b v ((n : ℝ) / Y)) =
        ∑ n ∈ Finset.Ioc (Nat.floor (a * Y)) (Nat.floor (b * Y)),
          ArithmeticFunction.vonMangoldt (n ^ 2 + 1) * smoothBump a b v ((n : ℝ) / Y) := by
      refine (Finset.sum_subset hsub fun n _ hnot => ?_).symm
      rw [Finset.mem_Ioc, not_and_or, not_lt, not_le] at hnot
      have hnot_Ioo : (n : ℝ) / Y ∉ Set.Ioo a b := by
        rintro ⟨h1, h2⟩
        rcases hnot with hle | hgt
        · have hn_le : (n : ℝ) ≤ a * Y := by
            have := (Nat.le_floor_iff (by positivity : 0 ≤ a * Y)).mp hle
            exact this
          have := (lt_div_iff₀ hY_pos).mp h1
          linarith
        · have hlt : b * Y < (n : ℝ) := by
            have h1' : (Nat.floor (b * Y) + 1 : ℕ) ≤ n := hgt
            have h2' : b * Y < (Nat.floor (b * Y) : ℝ) + 1 := Nat.lt_floor_add_one (b * Y)
            have h3' : ((Nat.floor (b * Y) : ℝ) + 1) ≤ (n : ℝ) := by exact_mod_cast h1'
            linarith
          have := (div_lt_iff₀ hY_pos).mp h2
          linarith
      rw [smoothBump_eq_zero_of_not_mem hv_pos hnot_Ioo, mul_zero]
    rw [hsplit_sum]
    refine Finset.sum_le_sum fun n _ => ?_
    have h1 := smoothBump_le_one a b v ((n : ℝ) / Y)
    have h2 : 0 ≤ ArithmeticFunction.vonMangoldt (n ^ 2 + 1) := ArithmeticFunction.vonMangoldt_nonneg
    nlinarith
  have hlower : (2 * ρ * Y) * SConst - C_tot * Y ^ (1 - ω + ε) ≤
      ∑ n ∈ Finset.Ioc (Nat.floor (a * Y)) (Nat.floor (b * Y)),
        ArithmeticFunction.vonMangoldt (n ^ 2 + 1) := by
    have h1 := (abs_le.mp hsm_Y).1
    have h2 : Y * SConst * (2 * ρ - 2 * v) ≤
        Y * SConst * ∫ u in Set.Ioi (0 : ℝ), smoothBump a b v u :=
      mul_le_mul_of_nonneg_left hmass.1 (by positivity)
    have h3 : Y * SConst * (2 * ρ - 2 * v) = (2 * ρ * Y) * SConst - 2 * SConst * Y ^ (1 - ω) := by
      calc
        Y * SConst * (2 * ρ - 2 * v) = (2 * ρ * Y) * SConst - 2 * SConst * (Y * v) := by ring
        _ = (2 * ρ * Y) * SConst - 2 * SConst * Y ^ (1 - ω) := by rw [hYv]
    have hnn : 0 ≤ Y ^ (1 - ω + ε) := Real.rpow_nonneg hY_pos.le _
    have hC_edge_nn : 0 ≤ C_edge := by dsimp [C_edge]; positivity
    have h2S : 2 * SConst * Y ^ (1 - ω) ≤ 2 * SConst * Y ^ (1 - ω + ε) :=
      mul_le_mul_of_nonneg_left hY1w_le (by linarith)
    have hrem : 0 ≤ (2 * C_edge + 1) * Y ^ (1 - ω + ε) := mul_nonneg (by linarith) hnn
    dsimp only [C_tot]
    linarith
  -- Upper bound: split `Ioc ⌊a Y⌋₊ ⌊b Y⌋₊` into left edge, middle (`smoothBump = 1`), right edge
  have hfl1 : Nat.floor (a * Y) ≤ Nat.floor ((a + v) * Y) :=
    Nat.floor_mono (mul_le_mul_of_nonneg_right (by linarith) hY_pos.le)
  have hfl2 : Nat.floor ((a + v) * Y) ≤ Nat.floor ((b - v) * Y) :=
    Nat.floor_mono (mul_le_mul_of_nonneg_right (by linarith) hY_pos.le)
  have hfl3 : Nat.floor ((b - v) * Y) ≤ Nat.floor (b * Y) :=
    Nat.floor_mono (mul_le_mul_of_nonneg_right (by linarith) hY_pos.le)
  have hsplit3 : (∑ n ∈ Finset.Ioc (Nat.floor (a * Y)) (Nat.floor (b * Y)),
        ArithmeticFunction.vonMangoldt (n ^ 2 + 1)) =
      (∑ n ∈ Finset.Ioc (Nat.floor (a * Y)) (Nat.floor ((a + v) * Y)),
        ArithmeticFunction.vonMangoldt (n ^ 2 + 1)) +
      (∑ n ∈ Finset.Ioc (Nat.floor ((a + v) * Y)) (Nat.floor ((b - v) * Y)),
        ArithmeticFunction.vonMangoldt (n ^ 2 + 1)) +
      (∑ n ∈ Finset.Ioc (Nat.floor ((b - v) * Y)) (Nat.floor (b * Y)),
        ArithmeticFunction.vonMangoldt (n ^ 2 + 1)) := by
    rw [sum_Ioc_split hfl1 hfl2, sum_Ioc_split (le_trans hfl1 hfl2) hfl3]
  have haY_ge2 : 2 ≤ a * Y := by dsimp [a]; nlinarith [hρ_le, hY4]
  have hleft_le : (∑ n ∈ Finset.Ioc (Nat.floor (a * Y)) (Nat.floor ((a + v) * Y)),
        ArithmeticFunction.vonMangoldt (n ^ 2 + 1)) ≤ C_edge * Y ^ (1 - ω + ε) := by
    have hvY_nn : 0 ≤ v * Y := mul_nonneg hv_pos.le hY_pos.le
    have h1 := sum_vonMangoldt_Ioc_le (A := a * Y) (B := (a + v) * Y)
      (by positivity) (mul_le_mul_of_nonneg_right (by linarith) hY_pos.le) (by linarith [add_mul a v Y])
    have hdiff : (a + v) * Y - a * Y + 1 = v * Y + 1 := by ring
    rw [hdiff] at h1
    have hlog_le : Real.log ((a + v) * Y) ≤ Real.log (2 * Y) :=
      Real.log_le_log (by positivity) (mul_le_mul_of_nonneg_right (by dsimp [a, b] at hgap ⊢; linarith) hY_pos.le)
    have h2 : (v * Y + 1) * (3 * Real.log ((a + v) * Y)) ≤ (v * Y + 1) * (3 * Real.log (2 * Y)) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    exact (h1.trans h2).trans hedge_val
  have hright_le : (∑ n ∈ Finset.Ioc (Nat.floor ((b - v) * Y)) (Nat.floor (b * Y)),
        ArithmeticFunction.vonMangoldt (n ^ 2 + 1)) ≤ C_edge * Y ^ (1 - ω + ε) := by
    have hbv_nn : 0 ≤ b - v := by linarith
    have h1 := sum_vonMangoldt_Ioc_le (A := (b - v) * Y) (B := b * Y)
      (mul_nonneg hbv_nn hY_pos.le) (mul_le_mul_of_nonneg_right (by linarith) hY_pos.le)
      (le_trans haY_ge2 (mul_le_mul_of_nonneg_right hab.le hY_pos.le))
    have hdiff : b * Y - (b - v) * Y + 1 = v * Y + 1 := by ring
    rw [hdiff] at h1
    have hlog_le : Real.log (b * Y) ≤ Real.log (2 * Y) :=
      Real.log_le_log (by positivity) (mul_le_mul_of_nonneg_right (by dsimp [b]; linarith) hY_pos.le)
    have h2 : (v * Y + 1) * (3 * Real.log (b * Y)) ≤ (v * Y + 1) * (3 * Real.log (2 * Y)) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    exact (h1.trans h2).trans hedge_val
  have hmid_le : (∑ n ∈ Finset.Ioc (Nat.floor ((a + v) * Y)) (Nat.floor ((b - v) * Y)),
        ArithmeticFunction.vonMangoldt (n ^ 2 + 1)) ≤
      ∑ n ∈ Finset.Icc 1 (Nat.floor (2 * Y)),
        ArithmeticFunction.vonMangoldt (n ^ 2 + 1) * smoothBump a b v ((n : ℝ) / Y) := by
    have hsub : Finset.Ioc (Nat.floor ((a + v) * Y)) (Nat.floor ((b - v) * Y)) ⊆
        Finset.Icc 1 (Nat.floor (2 * Y)) := by
      intro n hn
      rw [Finset.mem_Ioc] at hn
      rw [Finset.mem_Icc]
      have ha1 : 1 ≤ Nat.floor ((a + v) * Y) := Nat.le_floor (by
        have h1 : (1 : ℝ) ≤ (a + v) * Y := by linarith [add_mul a v Y, mul_nonneg hv_pos.le hY_pos.le]
        simpa using h1)
      have hb2 : Nat.floor ((b - v) * Y) ≤ Nat.floor (2 * Y) :=
        Nat.floor_mono (mul_le_mul_of_nonneg_right (by dsimp [b]; linarith) hY_pos.le)
      omega
    have heq_mid : (∑ n ∈ Finset.Ioc (Nat.floor ((a + v) * Y)) (Nat.floor ((b - v) * Y)),
          ArithmeticFunction.vonMangoldt (n ^ 2 + 1)) =
        ∑ n ∈ Finset.Ioc (Nat.floor ((a + v) * Y)) (Nat.floor ((b - v) * Y)),
          ArithmeticFunction.vonMangoldt (n ^ 2 + 1) * smoothBump a b v ((n : ℝ) / Y) := by
      refine Finset.sum_congr rfl fun n hn => ?_
      rw [Finset.mem_Ioc] at hn
      have hlow_n : a + v ≤ (n : ℝ) / Y := by
        rw [le_div_iff₀ hY_pos]
        have h1 : (a + v) * Y < (Nat.floor ((a + v) * Y) : ℝ) + 1 := Nat.lt_floor_add_one _
        have h2 : ((Nat.floor ((a + v) * Y) : ℝ) + 1) ≤ (n : ℝ) := by exact_mod_cast (show Nat.floor ((a + v) * Y) + 1 ≤ n by omega)
        linarith
      have hhigh_n : (n : ℝ) / Y ≤ b - v := by
        rw [div_le_iff₀ hY_pos]
        exact (Nat.le_floor_iff (mul_nonneg (by linarith) hY_pos.le)).mp hn.2
      rw [smoothBump_eq_one_of_mem hv_pos hlow_n hhigh_n, mul_one]
    rw [heq_mid]
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun n _ _ =>
      mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (smoothBump_nonneg a b v _)
  have hupper : (∑ n ∈ Finset.Ioc (Nat.floor (a * Y)) (Nat.floor (b * Y)),
        ArithmeticFunction.vonMangoldt (n ^ 2 + 1)) ≤
      (2 * ρ * Y) * SConst + C_tot * Y ^ (1 - ω + ε) := by
    have h1 := (abs_le.mp hsm_Y).2
    have h2 : Y * SConst * ∫ u in Set.Ioi (0 : ℝ), smoothBump a b v u ≤ Y * SConst * (2 * ρ) :=
      mul_le_mul_of_nonneg_left hmass.2 (by positivity)
    have hnn : 0 ≤ Y ^ (1 - ω + ε) := Real.rpow_nonneg hY_pos.le _
    have hrem : 0 ≤ (2 * SConst + 1) * Y ^ (1 - ω + ε) := mul_nonneg (by linarith) hnn
    rw [hsplit3]
    dsimp only [C_tot]
    linarith
  dsimp only [a, b, ρ] at hlower hupper
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private lemma sum_Ioc_telescope {f : ℕ → ℝ} {N : ℕ → ℕ} (hmono : ∀ j : ℕ, N (j + 1) ≤ N j) :
    ∀ m : ℕ, (∑ j ∈ Finset.range m, ∑ n ∈ Finset.Ioc (N (j + 1)) (N j), f n) =
      ∑ n ∈ Finset.Ioc (N m) (N 0), f n := by
  intro m
  induction m with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    have hk0 : N k ≤ N 0 := by
      clear ih
      induction k with
      | zero => exact le_rfl
      | succ j ihj => exact le_trans (hmono j) ihj
    rw [add_comm]
    exact sum_Ioc_split (hmono k) hk0

/-- Main theorem (Theorem 1.4 of Gou-Wang-Xu): asymptotic for `∑_{n ≤ X} Λ(n^2 + 1)`. -/
theorem quadratic_primes_asymptotic {ω : ℝ} (hω0 : 0 < ω) (hω_le : ω ≤ 1 / 2)
    {L : ℕ → ℂ → ℂ} {B : ℂ → ℂ}
    (hL : AngleCond L) (hB : BetaCond B) (hRC : RatiosCond L B ω)
    (hGRH : ∀ k : ℕ, 0 < k → ∀ s : ℂ, 0 < s.re → s.re < 1 → L k s = 0 → s.re = 1 / 2)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ C X₀ : ℝ, 0 < C ∧ 2 ≤ X₀ ∧
      ∀ X : ℝ, X₀ ≤ X →
        |(∑ n ∈ Finset.Icc 1 (Nat.floor X),
            (ArithmeticFunction.vonMangoldt (n ^ 2 + 1) : ℝ)) - X * SConst| ≤
        C * X ^ (1 - ω + ε) := by
  obtain ⟨w⟩ := exists_angular_window 15 (δ := 1 / 16) (by norm_num) (by norm_num)
  obtain ⟨C_sh, Y₀, hC_sh, hY₀, hsh⟩ := sharp_short_interval hω0 hω_le hL hB hRC hGRH w hε
  let ρ : ℝ := w.r₀ / 4
  have hρ_pos : 0 < ρ := by dsimp [ρ]; linarith [w.hr₀_pos]
  have hρ_le : ρ ≤ 1 / 256 := by dsimp [ρ]; linarith [w.hr₀_le]
  let q : ℝ := (1 - ρ) / (1 + ρ)
  have hq_pos : 0 < q := by dsimp [q]; exact div_pos (by linarith) (by linarith)
  have hq_lt1 : q < 1 := by dsimp [q]; rw [div_lt_one (by linarith)]; linarith
  let α : ℝ := 1 - ω + ε
  have hα_pos : 0 < α := by dsimp [α]; linarith
  let r : ℝ := q ^ α
  have hr_pos : 0 < r := Real.rpow_pos_of_pos hq_pos α
  have hr_lt1 : r < 1 := Real.rpow_lt_one hq_pos.le hq_lt1 hα_pos
  have hS_pos : 0 < SConst := SConst_hasProd_and_pos.2
  let C_bot : ℝ := (2 * Y₀ + 1) * (3 * Real.log (2 * Y₀)) + 2 * Y₀ * SConst
  let C_tot : ℝ := C_sh / (1 - r) + C_bot + 1
  let X₀ : ℝ := max 4 (2 * Y₀)
  have hX₀_ge2 : 2 ≤ X₀ := le_trans (by norm_num) (le_max_left _ _)
  have hC_bot_nn : 0 ≤ C_bot := by
    dsimp [C_bot]
    have hlog : 0 ≤ Real.log (2 * Y₀) := Real.log_nonneg (by linarith)
    positivity
  refine ⟨C_tot, X₀, by dsimp [C_tot]; exact add_pos_of_nonneg_of_pos (add_nonneg (div_nonneg hC_sh.le (by linarith)) hC_bot_nn) one_pos,
    hX₀_ge2, fun X hX => ?_⟩
  have hX4 : 4 ≤ X := le_trans (le_max_left _ _) hX
  have hX_ge_2Y0 : 2 * Y₀ ≤ X := le_trans (le_max_right _ _) hX
  have hX1 : 1 ≤ X := by linarith
  have hX_pos : 0 < X := by linarith
  let E : ℕ → ℝ := fun j => X * q ^ j
  have hE0 : E 0 = X := by simp [E]
  have hE_pos : ∀ j : ℕ, 0 < E j := fun j => mul_pos hX_pos (pow_pos hq_pos j)
  have hE_anti : ∀ j : ℕ, E (j + 1) ≤ E j := fun j => by
    dsimp only [E]
    rw [pow_succ]
    have h1 : q ^ j * q ≤ q ^ j * 1 := mul_le_mul_of_nonneg_left hq_lt1.le (pow_nonneg hq_pos.le j)
    nlinarith
  have hex_m : ∃ m : ℕ, E m < (1 + ρ) * Y₀ := by
    have hlim : Tendsto (fun j : ℕ => X * q ^ j) atTop (𝓝 (X * 0)) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one hq_pos.le hq_lt1).const_mul X
    rw [mul_zero] at hlim
    have hmem : Set.Iio ((1 + ρ) * Y₀) ∈ 𝓝 (0 : ℝ) := Iio_mem_nhds (by positivity)
    obtain ⟨m, hm⟩ := (hlim.eventually hmem).exists
    exact ⟨m, hm⟩
  classical
  let m : ℕ := Nat.find hex_m
  have hm_lt : E m < (1 + ρ) * Y₀ := Nat.find_spec hex_m
  have hm_min : ∀ j : ℕ, j < m → (1 + ρ) * Y₀ ≤ E j := fun j hj =>
    le_of_not_gt (Nat.find_min hex_m hj)
  have hEm_le_2Y0 : E m ≤ 2 * Y₀ := by nlinarith
  -- Split `Icc 1 ⌊X⌋₊ = Ioc 0 ⌊E m⌋₊ ∪ Ioc ⌊E m⌋₊ ⌊E 0⌋₊`
  have hEm_le_X : E m ≤ X := by linarith
  have hIcc_eq : (∑ n ∈ Finset.Icc 1 (Nat.floor X), ArithmeticFunction.vonMangoldt (n ^ 2 + 1)) =
      (∑ n ∈ Finset.Ioc 0 (Nat.floor (E m)), ArithmeticFunction.vonMangoldt (n ^ 2 + 1)) +
      (∑ n ∈ Finset.Ioc (Nat.floor (E m)) (Nat.floor (E 0)), ArithmeticFunction.vonMangoldt (n ^ 2 + 1)) := by
    have h1 : Finset.Icc 1 (Nat.floor X) = Finset.Ioc 0 (Nat.floor (E 0)) := by
      ext n; rw [hE0, Finset.mem_Icc, Finset.mem_Ioc]; omega
    rw [h1]
    exact (sum_Ioc_split (Nat.zero_le _) (by rw [hE0]; exact Nat.floor_mono hEm_le_X)).symm
  -- Telescope top part over `j ∈ Finset.range m`
  have htop_sum : (∑ n ∈ Finset.Ioc (Nat.floor (E m)) (Nat.floor (E 0)),
        ArithmeticFunction.vonMangoldt (n ^ 2 + 1)) =
      ∑ j ∈ Finset.range m, ∑ n ∈ Finset.Ioc (Nat.floor (E (j + 1))) (Nat.floor (E j)),
        ArithmeticFunction.vonMangoldt (n ^ 2 + 1) :=
    (sum_Ioc_telescope (N := fun j => Nat.floor (E j)) (fun j => Nat.floor_mono (hE_anti j)) m).symm
  have htop_main : (X - E m) * SConst = ∑ j ∈ Finset.range m, (E j - E (j + 1)) * SConst := by
    rw [← Finset.sum_mul, Finset.sum_range_sub' E m, hE0]
  have htop_bd : |(∑ n ∈ Finset.Ioc (Nat.floor (E m)) (Nat.floor (E 0)),
        ArithmeticFunction.vonMangoldt (n ^ 2 + 1)) - (X - E m) * SConst| ≤
      (C_sh / (1 - r)) * X ^ α := by
    rw [htop_sum, htop_main, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hterm_le : ∀ j ∈ Finset.range m,
        |(∑ n ∈ Finset.Ioc (Nat.floor (E (j + 1))) (Nat.floor (E j)),
            ArithmeticFunction.vonMangoldt (n ^ 2 + 1)) - (E j - E (j + 1)) * SConst| ≤
          (C_sh * X ^ α) * r ^ j := by
      intro j hj
      have hj_lt : j < m := Finset.mem_range.mp hj
      let Yj : ℝ := E j / (1 + ρ)
      have hYj_ge : Y₀ ≤ Yj := by
        dsimp only [Yj]; rw [le_div_iff₀ (by linarith)]; linarith [hm_min j hj_lt]
      have hYj_pos : 0 < Yj := by linarith
      have h1p : (1 + ρ) * Yj = E j := by dsimp [Yj]; field_simp [show 1 + ρ ≠ 0 by linarith]
      have h1m : (1 - ρ) * Yj = E (j + 1) := by
        dsimp [Yj, E, q]; rw [pow_succ]; field_simp [show 1 + ρ ≠ 0 by linarith]
      have hdiff_E : 2 * ρ * Yj = E j - E (j + 1) := by linarith
      have h1 := hsh Yj hYj_ge
      change |(∑ n ∈ Finset.Ioc (Nat.floor ((1 - ρ) * Yj)) (Nat.floor ((1 + ρ) * Yj)),
          ArithmeticFunction.vonMangoldt (n ^ 2 + 1)) - (2 * ρ * Yj) * SConst| ≤ C_sh * Yj ^ α at h1
      rw [h1m, h1p, hdiff_E] at h1
      refine h1.trans ?_
      have hYj_le : Yj ≤ E j := by
        dsimp only [Yj]; exact div_le_self (hE_pos j).le (by linarith)
      have hpow_le : Yj ^ α ≤ X ^ α * r ^ j := by
        calc
          Yj ^ α ≤ (E j) ^ α := Real.rpow_le_rpow hYj_pos.le hYj_le hα_pos.le
          _ = (X * q ^ j) ^ α := rfl
          _ = X ^ α * (q ^ j) ^ α := Real.mul_rpow hX_pos.le (pow_nonneg hq_pos.le j)
          _ = X ^ α * r ^ j := by
              congr 1
              rw [← Real.rpow_natCast q j, ← Real.rpow_mul hq_pos.le, mul_comm,
                Real.rpow_mul hq_pos.le, Real.rpow_natCast]
      calc
        C_sh * Yj ^ α ≤ C_sh * (X ^ α * r ^ j) := mul_le_mul_of_nonneg_left hpow_le hC_sh.le
        _ = (C_sh * X ^ α) * r ^ j := by ring
    refine (Finset.sum_le_sum hterm_le).trans ?_
    rw [← Finset.mul_sum]
    have hgeom : (∑ j ∈ Finset.range m, r ^ j) ≤ 1 / (1 - r) := by
      rw [geom_sum_eq hr_lt1.ne]
      have hnum : 1 - r ^ m ≤ 1 := by linarith [pow_nonneg hr_pos.le m]
      have hrw : (r ^ m - 1) / (r - 1) = (1 - r ^ m) / (1 - r) := by
        have hne : 1 - r ≠ 0 := by linarith
        have hne' : r - 1 ≠ 0 := by linarith
        field_simp [hne, hne']; ring
      rw [hrw]
      exact div_le_div_of_nonneg_right hnum (by linarith)
    calc
      C_sh * X ^ α * ∑ j ∈ Finset.range m, r ^ j
        ≤ C_sh * X ^ α * (1 / (1 - r)) := mul_le_mul_of_nonneg_left hgeom (by positivity)
      _ = (C_sh / (1 - r)) * X ^ α := by ring
  -- Bound the bottom part `Ioc 0 ⌊E m⌋₊` by the constant `C_bot`
  have hbot_bd : |(∑ n ∈ Finset.Ioc 0 (Nat.floor (E m)), ArithmeticFunction.vonMangoldt (n ^ 2 + 1)) -
        E m * SConst| ≤ C_bot * X ^ α := by
    have hsub_bot : Finset.Ioc 0 (Nat.floor (E m)) ⊆ Finset.Ioc (Nat.floor (0 : ℝ)) (Nat.floor (2 * Y₀)) := by
      intro n hn
      rw [Finset.mem_Ioc] at hn ⊢
      simp only [Nat.floor_zero]
      exact ⟨hn.1, le_trans hn.2 (Nat.floor_mono hEm_le_2Y0)⟩
    have hsum_nn : 0 ≤ ∑ n ∈ Finset.Ioc 0 (Nat.floor (E m)), ArithmeticFunction.vonMangoldt (n ^ 2 + 1) :=
      Finset.sum_nonneg fun _ _ => ArithmeticFunction.vonMangoldt_nonneg
    have hsum_le : (∑ n ∈ Finset.Ioc 0 (Nat.floor (E m)), ArithmeticFunction.vonMangoldt (n ^ 2 + 1)) ≤
        (2 * Y₀ + 1) * (3 * Real.log (2 * Y₀)) := by
      have h1 := Finset.sum_le_sum_of_subset_of_nonneg
        (f := fun n : ℕ => (ArithmeticFunction.vonMangoldt (n ^ 2 + 1) : ℝ)) hsub_bot fun _ _ _ =>
        ArithmeticFunction.vonMangoldt_nonneg
      have h2 := sum_vonMangoldt_Ioc_le (A := 0) (B := 2 * Y₀) le_rfl (by linarith) (by linarith)
      rw [sub_zero] at h2
      exact h1.trans h2
    have hmain_le : E m * SConst ≤ 2 * Y₀ * SConst :=
      mul_le_mul_of_nonneg_right hEm_le_2Y0 hS_pos.le
    have habs_le_Cbot : |(∑ n ∈ Finset.Ioc 0 (Nat.floor (E m)), ArithmeticFunction.vonMangoldt (n ^ 2 + 1)) -
        E m * SConst| ≤ C_bot := by
      dsimp only [C_bot]
      rw [abs_le]
      have h1 : 0 ≤ E m * SConst := mul_nonneg (hE_pos m).le hS_pos.le
      have h2 : 0 ≤ (2 * Y₀ + 1) * (3 * Real.log (2 * Y₀)) :=
        mul_nonneg (by linarith) (mul_nonneg (by norm_num) (Real.log_nonneg (by linarith)))
      constructor <;> linarith
    have hXα_ge1 : 1 ≤ X ^ α := Real.one_le_rpow hX1 hα_pos.le
    calc
      |(∑ n ∈ Finset.Ioc 0 (Nat.floor (E m)), ArithmeticFunction.vonMangoldt (n ^ 2 + 1)) - E m * SConst|
        ≤ C_bot := habs_le_Cbot
      _ = C_bot * 1 := (mul_one C_bot).symm
      _ ≤ C_bot * X ^ α := mul_le_mul_of_nonneg_left hXα_ge1 hC_bot_nn
  -- Combine top and bottom
  have hcomb_eq : (∑ n ∈ Finset.Icc 1 (Nat.floor X), ArithmeticFunction.vonMangoldt (n ^ 2 + 1)) - X * SConst =
      ((∑ n ∈ Finset.Ioc (Nat.floor (E m)) (Nat.floor (E 0)), ArithmeticFunction.vonMangoldt (n ^ 2 + 1)) -
        (X - E m) * SConst) +
      ((∑ n ∈ Finset.Ioc 0 (Nat.floor (E m)), ArithmeticFunction.vonMangoldt (n ^ 2 + 1)) - E m * SConst) := by
    rw [hIcc_eq]; ring
  rw [hcomb_eq]
  change |_ + _| ≤ C_tot * X ^ α
  have hXα_nn : 0 ≤ X ^ α := Real.rpow_nonneg hX_pos.le α
  calc
    |_ + _| ≤ |(∑ n ∈ Finset.Ioc (Nat.floor (E m)) (Nat.floor (E 0)),
          ArithmeticFunction.vonMangoldt (n ^ 2 + 1)) - (X - E m) * SConst| +
        |(∑ n ∈ Finset.Ioc 0 (Nat.floor (E m)), ArithmeticFunction.vonMangoldt (n ^ 2 + 1)) - E m * SConst| :=
      abs_add_le _ _
    _ ≤ (C_sh / (1 - r)) * X ^ α + C_bot * X ^ α := add_le_add htop_bd hbot_bd
    _ ≤ C_tot * X ^ α := by dsimp [C_tot]; nlinarith

end

end GouQuadPrimes
