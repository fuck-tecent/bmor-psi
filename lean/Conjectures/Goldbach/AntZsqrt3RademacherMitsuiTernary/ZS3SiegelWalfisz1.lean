import Mathlib
import Conjectures.Goldbach.CosetLograngeAp
import Conjectures.Goldbach.AntZsqrt3RademacherMitsuiTernary.ZS3Arithmetic
import Conjectures.Goldbach.AntZsqrt3RademacherMitsuiTernary.ZS3Characters
import Conjectures.Goldbach.AntZsqrt3RademacherMitsuiTernary.ZS3HeckeL1a
import Conjectures.Goldbach.AntZsqrt3RademacherMitsuiTernary.ZS3HeckeL1b
import Conjectures.Goldbach.AntZsqrt3RademacherMitsuiTernary.ZS3HeckeL2

/-!
# ZS3SiegelWalfisz1: Hecke-character Siegel-Walfisz theorem for `ZS3 = ℤ[√3]`

Port of the template file QGold5SiegelWalfisz1 (HECKE_DESIGN 3.7), plus the totally positive
projections consumed by ZS3SectorSW. Namespace `ZS3Mitsui`; one `noncomputable section`.
Depends on Mathlib, CosetLograngeAp (`OAI.LargePrimeGaps`), ZS3Arithmetic, ZS3Characters,
ZS3HeckeL1a, ZS3HeckeL1b, ZS3HeckeL2. By RECONCILE item 10 this file does NOT depend on
ZS3Siegel1a / ZS3Siegel1b / ZS3Siegel2 / ZS3Kappa: the Siegel bound is the explicit hypothesis
`(hSiegel : QuadraticSiegelProp)`, always the FIRST argument of the declarations that need it.
The only fact the template takes from QGold5Siegel2 is that final Siegel bound, so no further
hypothesis is introduced.

## The Siegel hypothesis (verbatim definition)

```
def QuadraticSiegelProp : Prop :=
  ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
    ∃ c : ℝ, 0 < c ∧ ∀ (d : ZS3), IsRep d → ∀ (χ : QChar d) (a : Bool),
      qIsPrimitive χ → qCharEval χ eta = 1 → (χ ≠ 1 ∨ a = true) → χ ^ 2 = 1 →
        c * ((qnorm d : ℝ) + 1) ^ (-ε) ≤ ‖qLFunction χ a 0 1‖
```
This is the statement of `qLFunction_quadratic_siegel` (HECKE_DESIGN 3.6); the only difference
is that `ε` is an EXPLICIT bound variable here (the theorem has `{ε : ℝ} (hε : 0 < ε)
(hε1 : ε ≤ 1)`), so ZS3Siegel2 discharges it by
`fun _ hε hε1 => qLFunction_quadratic_siegel hε hε1`.

## PUBLIC DECLARATIONS (exact statements)

[S] = takes `(hSiegel : QuadraticSiegelProp)` as first argument (the only difference from
HECKE_DESIGN 3.7 unless flagged otherwise).

* [S] `qLFunction_line_lower (hSiegel : QuadraticSiegelProp) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ c : ℝ, 0 < c ∧ ∀ (d : ZS3), IsRep d → ∀ (χ : QChar d) (a : Bool) (m : ℤ),
      qIsPrimitive χ → (χ ≠ 1 ∨ a = true ∨ m ≠ 0) → ∀ t : ℝ,
        c * (((qnorm d : ℝ) + 2) * (|(m : ℝ)| + 2) * (|t| + 2)) ^ (-ε) ≤
          ‖qLFunction χ a m (1 + I * t)‖`
* [S] `qLFunction_strip_lower (hSiegel : QuadraticSiegelProp) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ c : ℝ, 0 < c ∧ ∀ (d : ZS3), IsRep d → ∀ (χ : QChar d) (a : Bool) (m : ℤ),
      qIsPrimitive χ → (χ ≠ 1 ∨ a = true ∨ m ≠ 0) → ∀ σ t : ℝ, 1 ≤ σ → σ ≤ 2 →
        c * (((qnorm d : ℝ) + 2) * (|(m : ℝ)| + 2) * (|t| + 2)) ^ (-ε) ≤
          ‖qLFunction χ a m ((σ : ℂ) + I * t)‖`
* [S] `qLFunction_ne_zero_of_one_le_re (hSiegel : QuadraticSiegelProp) {d : ZS3} (hp : IsRep d)
    {χ : QChar d} {a : Bool} {m : ℤ} (hprim : qIsPrimitive χ) (hχm : χ ≠ 1 ∨ a = true ∨ m ≠ 0)
    {s : ℂ} (hs : 1 ≤ s.re) : qLFunction χ a m s ≠ 0`
* [S] `qLogRiesz_analyticAt (hSiegel : QuadraticSiegelProp) {d : ZS3} (hp : IsRep d)
    {χ : QChar d} {a : Bool} {m : ℤ} (hprim : qIsPrimitive χ) (hχm : χ ≠ 1 ∨ a = true ∨ m ≠ 0)
    {s : ℂ} (hs : 1 ≤ s.re) : AnalyticAt ℂ (OAI.LargePrimeGaps.logRiesz (qLFunction χ a m)) s`
* [S] `qLogRiesz_bound (hSiegel : QuadraticSiegelProp) (n : ℕ) :
    ∃ D : ℝ, 0 < D ∧ ∀ (d : ZS3), IsRep d → ∀ (χ : QChar d) (a : Bool) (m : ℤ),
      qIsPrimitive χ → (χ ≠ 1 ∨ a = true ∨ m ≠ 0) → ∀ σ t : ℝ, 1 ≤ σ → σ ≤ 2 →
        ‖iteratedDeriv n (OAI.LargePrimeGaps.logRiesz (qLFunction χ a m)) ((σ : ℂ) + I * t)‖ ≤
          D * (((qnorm d : ℝ) + 2) * (|(m : ℝ)| + 2)) ^ (1 / 2 : ℝ) * (|t| + 2) ^ (-(3 / 2 : ℝ))`
* [S] `zs3_siegel_walfisz_psi_primitive (hSiegel : QuadraticSiegelProp) (A B : ℝ) (hA : 0 < A)
    (hB : 0 < B) :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 2 ≤ X →
      ∀ (d : ZS3), IsRep d → (qnorm d : ℝ) ≤ (Real.log (X : ℝ)) ^ A →
        ∀ (χ : QChar d) (a : Bool) (m : ℤ), qIsPrimitive χ → (χ ≠ 1 ∨ a = true ∨ m ≠ 0) →
          |(m : ℝ)| ≤ (Real.log (X : ℝ)) ^ A →
          ‖∑ z ∈ qRepBall X, (qLambda z : ℂ) * psiChar χ a m z‖ ≤
            C * (X : ℝ) / (Real.log (X : ℝ)) ^ B`
* `sum_qRepBall_qLambda_not_coprime_le {d : ZS3} (hd : d ≠ 0) {X : ℕ} (hX : 2 ≤ X) :
    ∑ z ∈ (qRepBall X).filter (fun z => ¬ IsCoprime z d), qLambda z ≤
      4 * Real.log ((qnorm d : ℝ) + 1) * (Real.log (X : ℝ)) ^ 2`   (no Siegel hypothesis)
* [S] `zs3_siegel_walfisz_psi (hSiegel : QuadraticSiegelProp) (A B : ℝ) (hA : 0 < A)
    (hB : 0 < B) :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 2 ≤ X →
      ∀ (d : ZS3), d ≠ 0 → (qnorm d : ℝ) ≤ (Real.log (X : ℝ)) ^ A →
        ∀ (χ : QChar d) (a : Bool) (m : ℤ), (χ ≠ 1 ∨ a = true ∨ m ≠ 0) →
          |(m : ℝ)| ≤ (Real.log (X : ℝ)) ^ A →
          ‖∑ z ∈ qRepBall X, (qLambda z : ℂ) * psiChar χ a m z‖ ≤
            C * (X : ℝ) / (Real.log (X : ℝ)) ^ B`
* `zs3_siegel_walfisz_principal (A B : ℝ) (hA : 0 < A) (hB : 0 < B) :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 2 ≤ X →
      ∀ (d : ZS3), d ≠ 0 → (qnorm d : ℝ) ≤ (Real.log (X : ℝ)) ^ A →
        ‖(∑ z ∈ qRepBall X, (qLambda z : ℂ) * psiChar (1 : QChar d) false 0 z) - (X : ℂ)‖ ≤
          C * (X : ℝ) / (Real.log (X : ℝ)) ^ B`
  (no Siegel hypothesis: it follows from `zs3_prime_ideal_theorem`; exactly as in 3.7)

Totally positive projections (Part 5, the very end of the file; consumed by ZS3SectorSW):
* `sum_qPrimaryBall_eq_half_sum_qRepBall (X : ℕ) (f : ZS3 → ℂ) :
    ∑ z ∈ qPrimaryBall X, f z =
      (1 / 2 : ℂ) * ∑ z ∈ qRepBall X, (1 + ((sgnN z : ℤ) : ℂ)) * f z`
* [S] `zs3_siegel_walfisz_psi_tp (hSiegel : QuadraticSiegelProp) (A B : ℝ) (hA : 0 < A)
    (hB : 0 < B) :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 2 ≤ X →
      ∀ (d : ZS3), d ≠ 0 → (qnorm d : ℝ) ≤ (Real.log (X : ℝ)) ^ A →
        ∀ (χ : QChar d) (m : ℤ), (χ ≠ 1 ∨ m ≠ 0) → |(m : ℝ)| ≤ (Real.log (X : ℝ)) ^ A →
          ‖∑ z ∈ qPrimaryBall X, (qLambda z : ℂ) * psiChar χ false m z‖ ≤
            C * (X : ℝ) / (Real.log (X : ℝ)) ^ B`
* [S] `zs3_siegel_walfisz_principal_tp (hSiegel : QuadraticSiegelProp) (A B : ℝ) (hA : 0 < A)
    (hB : 0 < B) :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 2 ≤ X →
      ∀ (d : ZS3), d ≠ 0 → (qnorm d : ℝ) ≤ (Real.log (X : ℝ)) ^ A →
        ‖(∑ z ∈ qPrimaryBall X, (qLambda z : ℂ) * psiChar (1 : QChar d) false 0 z) -
            ((X : ℂ) / 2)‖ ≤ C * (X : ℝ) / (Real.log (X : ℝ)) ^ B`
  (the Siegel hypothesis is needed for the genus-character sum `(1, true, 0)`)
* `sum_qPrimaryBall_qLambda_le_linear :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 2 ≤ X → ∑ y ∈ qPrimaryBall X, qLambda y ≤ C * (X : ℝ)`

## DIFFERENCES FROM HECKE_DESIGN 3.7 AND FROM THE TEMPLATE

* The hypothesis `(hSiegel : QuadraticSiegelProp)` on the declarations marked [S]; `ε` explicit
  in `QuadraticSiegelProp`. No other statement differs from HECKE_DESIGN 3.7.
* Private (as in the template, not exported): `qLine_upper_bounds`, `qLine_lipschitz`,
  `qNonprincipal_line_lower_aux`, `qInterior_lower`, `qNonprincipal_strip_lower_aux`,
  `qLogRieszVertical` and its four lemmas, `qLogRiesz_mellinInv_bound`, `qPrimeRiesz_mellinInv`,
  `qPrimeWeighted_error_bound`, `sum_qRepBall_qLambda_eq_sum_qPrimeCoeff`,
  `not_coprime_error_le_log_saving`, `sum_qPrimaryBall_qLambda_psi_eq`.
* `qIsPrimitive_one` is NOT redeclared here (it lives in ZS3Characters).
* Template renamings: `qgold_siegel_walfisz_psi(_primitive) -> zs3_siegel_walfisz_psi(_primitive)`,
  `qgold_siegel_walfisz_principal -> zs3_siegel_walfisz_principal`,
  `sum_qPrimaryBall_qLambda_not_coprime_le -> sum_qRepBall_qLambda_not_coprime_le`; sums over
  `qRepBall` (all ideals), moduli `IsRep d`, sign index `a : Bool` threaded everywhere.
* Inline constants: the principal series bound uses `chi12` (`12 + 2 = 14`, `4 * 14 = 56`;
  template `7`, `28`). The non-coprime count only needs `2 ≤ qnorm p`
  (`two_le_qnorm_of_prime`), so its arithmetic and statement are unchanged.
* In the 3-4-1 arguments the squared character is `(χ ^ 2, false, sqFreq χ m)`; the principal
  case of the auxiliary bounds is `ψ = 1 ∧ b = false ∧ k = 0`.
-/

open scoped BigOperators Classical FourierTransform
open Complex Real MeasureTheory Filter Topology

namespace ZS3Mitsui

noncomputable section

/-- The Siegel bound for real primitive Hecke characters `(χ, a, 0)` of `ZS3`
(statement of `qLFunction_quadratic_siegel`, HECKE_DESIGN 3.6), taken as a hypothesis. -/
def QuadraticSiegelProp : Prop :=
  ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
    ∃ c : ℝ, 0 < c ∧ ∀ (d : ZS3), IsRep d → ∀ (χ : QChar d) (a : Bool),
      qIsPrimitive χ → qCharEval χ eta = 1 → (χ ≠ 1 ∨ a = true) → χ ^ 2 = 1 →
        c * ((qnorm d : ℝ) + 1) ^ (-ε) ≤ ‖qLFunction χ a 0 1‖

/-! ### Part 1: Small-power upper bounds along `Re(s) ≥ 1` -/

/-- Uniform small-power upper bounds for `qLFunction ψ b k`, `deriv (qLFunction ψ b k)`, and
the principal series `LSeries (qDirCoeff 1 0)` along `1 ≤ Re(s)` and `‖s‖ + 2 ≤ 4 * (|t| + 2)`,
uniformly for `|k| ≤ 2 * |m| + 1`. -/
private lemma qLine_upper_bounds {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ (d : ZS3), d ≠ 0 → ∀ (m : ℤ) (t : ℝ),
      (∀ (ψ : QChar d) (b : Bool) (k : ℤ), (ψ ≠ 1 ∨ b = true ∨ k ≠ 0) → |k| ≤ 2 * |m| + 1 →
        ∀ s : ℂ, 1 ≤ s.re → ‖s‖ + 2 ≤ 4 * (|t| + 2) →
          ‖qLFunction ψ b k s‖ ≤
            K * (((qnorm d : ℝ) + 2) * (|(m : ℝ)| + 2) * (|t| + 2)) ^ ε ∧
          ‖deriv (qLFunction ψ b k) s‖ ≤
            K * (((qnorm d : ℝ) + 2) * (|(m : ℝ)| + 2) * (|t| + 2)) ^ ε) ∧
      (∀ s : ℂ, 1 < s.re → ‖s‖ + 2 ≤ 4 * (|t| + 2) →
        ‖LSeries (qDirCoeff (1 : QChar d) false 0) s‖ ≤
          K * (((qnorm d : ℝ) + 2) * (|(m : ℝ)| + 2) * (|t| + 2)) ^ ε * (1 + 1 / ‖s - 1‖)) := by
  have hε8 : 0 < ε / 8 := by linarith only [hε]
  have hε8_le : ε / 8 ≤ 1 / 8 := by linarith only [hε1]
  have hε4 : 0 < ε / 4 := by linarith only [hε]
  obtain ⟨K1, hK1_pos, hK1⟩ := qLFunction_norm_small_power hε8 hε8_le
  obtain ⟨K2, hK2_pos, hK2⟩ := deriv_qLFunction_norm_small_power hε8 hε8_le
  obtain ⟨Ce, hCe_pos, hCe⟩ := norm_qEulerFactor_le_rpow (ε := ε / 2) (by linarith only [hε])
  obtain ⟨Kz, hKz_ge1, hKz⟩ := OAI.LargePrimeGaps.zetaRegular_bounds (ε := ε / 4) hε4 (by linarith only [hε1])
  obtain ⟨Kc, hKc_ge1, hKc⟩ := OAI.LargePrimeGaps.character_line_bounds (ε := ε / 4) hε4 (by linarith only [hε1])
  let K : ℝ := 1 + K1 * (1024 : ℝ) ^ (ε / 4) + K2 * (1024 : ℝ) ^ (ε / 4) +
    Ce * Kc * Kz * (56 : ℝ) ^ (ε / 2)
  have hK_ge1 : 1 ≤ K := by
    have h1 : 0 ≤ K1 * (1024 : ℝ) ^ (ε / 4) := by positivity
    have h2 : 0 ≤ K2 * (1024 : ℝ) ^ (ε / 4) := by positivity
    have h3 : 0 ≤ Ce * Kc * Kz * (56 : ℝ) ^ (ε / 2) := by positivity
    dsimp only [K]; linarith only [h1, h2, h3]
  refine ⟨K, hK_ge1, fun d hd m t => ⟨?_, ?_⟩⟩
  · intro ψ b k hψk hk_le s hs hnorm
    have hd_nn : (0 : ℝ) ≤ qnorm d := Nat.cast_nonneg _
    have hd2_ge1 : (1 : ℝ) ≤ (qnorm d : ℝ) + 2 := by linarith only [hd_nn]
    have hm2_ge1 : (1 : ℝ) ≤ |(m : ℝ)| + 2 := by linarith only [abs_nonneg (m : ℝ)]
    have ht2_ge1 : (1 : ℝ) ≤ |t| + 2 := by linarith only [abs_nonneg t]
    have hk_r : |(k : ℝ)| ≤ 2 * |(m : ℝ)| + 1 := by exact_mod_cast hk_le
    have hk1_le : (|(k : ℝ)| + 1) ^ 2 ≤ 4 * (|(m : ℝ)| + 2) ^ 2 := by
      have h1 : |(k : ℝ)| + 1 ≤ 2 * (|(m : ℝ)| + 2) := by linarith only [hk_r]
      have h2 := pow_le_pow_left₀ (by positivity) h1 2
      linarith only [h2, show (2 * (|(m : ℝ)| + 2)) ^ 2 = 4 * (|(m : ℝ)| + 2) ^ 2 by ring]
    have hs4_le : (‖s‖ + 2) ^ 4 ≤ 256 * (|t| + 2) ^ 4 := by
      have h1 := pow_le_pow_left₀ (by positivity) hnorm 4
      linarith only [h1, show (4 * (|t| + 2)) ^ 4 = 256 * (|t| + 2) ^ 4 by ring]
    have hbase_le : (qnorm d : ℝ) * (|(k : ℝ)| + 1) ^ 2 * (‖s‖ + 2) ^ 4 ≤
        1024 * (((qnorm d : ℝ) + 2) * (|(m : ℝ)| + 2) ^ 2 * (|t| + 2) ^ 4) := by
      have h1 : (qnorm d : ℝ) * (|(k : ℝ)| + 1) ^ 2 ≤
          ((qnorm d : ℝ) + 2) * (4 * (|(m : ℝ)| + 2) ^ 2) :=
        mul_le_mul (by linarith only) hk1_le (by positivity) (by positivity)
      have h2 := mul_le_mul h1 hs4_le (by positivity) (by positivity)
      linarith only [h2, show ((qnorm d : ℝ) + 2) * (4 * (|(m : ℝ)| + 2) ^ 2) * (256 * (|t| + 2) ^ 4) =
        1024 * (((qnorm d : ℝ) + 2) * (|(m : ℝ)| + 2) ^ 2 * (|t| + 2) ^ 4) by ring]
    have hpow_step : ((qnorm d : ℝ) * (|(k : ℝ)| + 1) ^ 2 * (‖s‖ + 2) ^ 4) ^ (2 * (ε / 8)) ≤
        (1024 : ℝ) ^ (ε / 4) * (((qnorm d : ℝ) + 2) * (|(m : ℝ)| + 2) * (|t| + 2)) ^ ε := by
      rw [show 2 * (ε / 8) = ε / 4 by ring]
      calc ((qnorm d : ℝ) * (|(k : ℝ)| + 1) ^ 2 * (‖s‖ + 2) ^ 4) ^ (ε / 4)
          ≤ (1024 * (((qnorm d : ℝ) + 2) * (|(m : ℝ)| + 2) ^ 2 * (|t| + 2) ^ 4)) ^ (ε / 4) :=
            Real.rpow_le_rpow (by positivity) hbase_le (by positivity)
        _ = (1024 : ℝ) ^ (ε / 4) *
              (((qnorm d : ℝ) + 2) ^ (ε / 4) * ((|(m : ℝ)| + 2) ^ 2) ^ (ε / 4) * ((|t| + 2) ^ 4) ^ (ε / 4)) := by
            rw [Real.mul_rpow (by norm_num) (by positivity),
              Real.mul_rpow (by positivity) (by positivity),
              Real.mul_rpow (by positivity) (by positivity)]
        _ = (1024 : ℝ) ^ (ε / 4) *
              (((qnorm d : ℝ) + 2) ^ (ε / 4) * (|(m : ℝ)| + 2) ^ (ε / 2) * (|t| + 2) ^ ε) := by
            have hm_p : ((|(m : ℝ)| + 2) ^ 2) ^ (ε / 4) = (|(m : ℝ)| + 2) ^ (ε / 2) := by
              rw [← Real.rpow_natCast (|(m : ℝ)| + 2) 2, ← Real.rpow_mul (by positivity)]
              congr 1; push_cast; ring
            have ht_p : ((|t| + 2) ^ 4) ^ (ε / 4) = (|t| + 2) ^ ε := by
              rw [← Real.rpow_natCast (|t| + 2) 4, ← Real.rpow_mul (by positivity)]
              congr 1; push_cast; ring
            rw [hm_p, ht_p]
        _ ≤ (1024 : ℝ) ^ (ε / 4) *
              (((qnorm d : ℝ) + 2) ^ ε * (|(m : ℝ)| + 2) ^ ε * (|t| + 2) ^ ε) := by
            have hd_e : ((qnorm d : ℝ) + 2) ^ (ε / 4) ≤ ((qnorm d : ℝ) + 2) ^ ε :=
              Real.rpow_le_rpow_of_exponent_le hd2_ge1 (by linarith only [hε])
            have hm_e : (|(m : ℝ)| + 2) ^ (ε / 2) ≤ (|(m : ℝ)| + 2) ^ ε :=
              Real.rpow_le_rpow_of_exponent_le hm2_ge1 (by linarith only [hε])
            gcongr
        _ = (1024 : ℝ) ^ (ε / 4) * (((qnorm d : ℝ) + 2) * (|(m : ℝ)| + 2) * (|t| + 2)) ^ ε := by
            rw [Real.mul_rpow (by positivity) (by positivity),
              Real.mul_rpow (by positivity) (by positivity)]
    constructor
    · have hb := hK1 d hd ψ b k hψk s (by linarith only [hs, hε8])
      have hK1_le : K1 * (1024 : ℝ) ^ (ε / 4) ≤ K := by
        have h2 : 0 ≤ K2 * (1024 : ℝ) ^ (ε / 4) := by positivity
        have h3 : 0 ≤ Ce * Kc * Kz * (56 : ℝ) ^ (ε / 2) := by positivity
        dsimp only [K]; linarith only [h2, h3]
      calc ‖qLFunction ψ b k s‖
          ≤ K1 * ((qnorm d : ℝ) * ((|k| : ℝ) + 1) ^ 2 * (‖s‖ + 2) ^ 4) ^ (2 * (ε / 8)) := hb
        _ ≤ K1 * ((1024 : ℝ) ^ (ε / 4) * (((qnorm d : ℝ) + 2) * (|(m : ℝ)| + 2) * (|t| + 2)) ^ ε) := by
            simpa only [Int.cast_abs] using mul_le_mul_of_nonneg_left hpow_step hK1_pos.le
        _ = (K1 * (1024 : ℝ) ^ (ε / 4)) * (((qnorm d : ℝ) + 2) * (|(m : ℝ)| + 2) * (|t| + 2)) ^ ε := by ring
        _ ≤ K * (((qnorm d : ℝ) + 2) * (|(m : ℝ)| + 2) * (|t| + 2)) ^ ε :=
            mul_le_mul_of_nonneg_right hK1_le (by positivity)
    · have hb := hK2 d hd ψ b k hψk s (by linarith only [hs, hε8])
      have hK2_le : K2 * (1024 : ℝ) ^ (ε / 4) ≤ K := by
        have h1 : 0 ≤ K1 * (1024 : ℝ) ^ (ε / 4) := by positivity
        have h3 : 0 ≤ Ce * Kc * Kz * (56 : ℝ) ^ (ε / 2) := by positivity
        dsimp only [K]; linarith only [h1, h3]
      calc ‖deriv (qLFunction ψ b k) s‖
          ≤ K2 * ((qnorm d : ℝ) * ((|k| : ℝ) + 1) ^ 2 * (‖s‖ + 2) ^ 4) ^ (2 * (ε / 8)) := hb
        _ ≤ K2 * ((1024 : ℝ) ^ (ε / 4) * (((qnorm d : ℝ) + 2) * (|(m : ℝ)| + 2) * (|t| + 2)) ^ ε) := by
            simpa only [Int.cast_abs] using mul_le_mul_of_nonneg_left hpow_step hK2_pos.le
        _ = (K2 * (1024 : ℝ) ^ (ε / 4)) * (((qnorm d : ℝ) + 2) * (|(m : ℝ)| + 2) * (|t| + 2)) ^ ε := by ring
        _ ≤ K * (((qnorm d : ℝ) + 2) * (|(m : ℝ)| + 2) * (|t| + 2)) ^ ε :=
            mul_le_mul_of_nonneg_right hK2_le (by positivity)
  · intro s hs hnorm
    have hd_nn : (0 : ℝ) ≤ qnorm d := Nat.cast_nonneg _
    have hd2_ge1 : (1 : ℝ) ≤ (qnorm d : ℝ) + 2 := by linarith only [hd_nn]
    have hm2_ge1 : (1 : ℝ) ≤ |(m : ℝ)| + 2 := by linarith only [abs_nonneg (m : ℝ)]
    have hs1 : s ≠ 1 := fun h => by rw [h] at hs; norm_num at hs
    have hs0 : 0 < s.re := by linarith only [hs]
    rw [LSeries_qDirCoeff_one_eq_eulerFactor_mul_qZeta hd hs, qZeta,
      show riemannZeta s = OAI.LargePrimeGaps.zetaRegular s + 1 / (s - 1) from by
        have h := OAI.LargePrimeGaps.zetaRegular_eq hs0 hs1
        linear_combination -h,
      norm_mul, norm_mul]
    have hE := hCe d hd s hs0.le
    have hC : ‖chi12.LFunction s‖ ≤ Kc * (14 * (|t| + 2)) ^ (ε / 2) := by
      have h := (hKc 12 chi12 t).1 s hs.le hnorm
      rw [OAI.LargePrimeGaps.characterRegular_eq_nonprincipal chi12_ne_one hs0] at h
      have h7 : ((12 : ℕ) : ℝ) + 2 = 14 := by norm_num
      rw [h7, show 2 * (ε / 4) = ε / 2 by ring] at h
      exact h
    have hZ : ‖OAI.LargePrimeGaps.zetaRegular s + 1 / (s - 1)‖ ≤
        Kz * (4 * (|t| + 2)) ^ (ε / 2) * (1 + 1 / ‖s - 1‖) := by
      have hz0 := (hKz s (by linarith only [hs, hε4])).1
      rw [show 2 * (ε / 4) = ε / 2 by ring] at hz0
      have hz1 : ‖OAI.LargePrimeGaps.zetaRegular s‖ ≤ Kz * (4 * (|t| + 2)) ^ (ε / 2) :=
        hz0.trans (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (by positivity) hnorm (by positivity)) (by linarith only [hKz_ge1]))
      have hge1 : 1 ≤ Kz * (4 * (|t| + 2)) ^ (ε / 2) :=
        one_le_mul_of_one_le_of_one_le hKz_ge1
          (Real.one_le_rpow (by linarith only [abs_nonneg t]) (by positivity))
      calc ‖OAI.LargePrimeGaps.zetaRegular s + 1 / (s - 1)‖
          ≤ ‖OAI.LargePrimeGaps.zetaRegular s‖ + ‖1 / (s - 1)‖ := norm_add_le _ _
        _ = ‖OAI.LargePrimeGaps.zetaRegular s‖ + 1 / ‖s - 1‖ := by rw [norm_div, norm_one]
        _ ≤ Kz * (4 * (|t| + 2)) ^ (ε / 2) + 1 / ‖s - 1‖ := (add_le_add hz1 le_rfl)
        _ ≤ Kz * (4 * (|t| + 2)) ^ (ε / 2) + Kz * (4 * (|t| + 2)) ^ (ε / 2) * (1 / ‖s - 1‖) := by
            have hinv : 0 ≤ 1 / ‖s - 1‖ := by positivity
            nlinarith only [hge1, hinv]
        _ = Kz * (4 * (|t| + 2)) ^ (ε / 2) * (1 + 1 / ‖s - 1‖) := by ring
    have hmul : ‖qEulerFactor d s‖ * (‖OAI.LargePrimeGaps.zetaRegular s + 1 / (s - 1)‖ * ‖chi12.LFunction s‖) ≤
        (Ce * (qnorm d : ℝ) ^ (ε / 2)) *
          ((Kz * (4 * (|t| + 2)) ^ (ε / 2) * (1 + 1 / ‖s - 1‖)) *
            (Kc * (14 * (|t| + 2)) ^ (ε / 2))) :=
      mul_le_mul hE (mul_le_mul hZ hC (norm_nonneg _) (by positivity)) (by positivity) (by positivity)
    have hK_le : Ce * Kc * Kz * (56 : ℝ) ^ (ε / 2) ≤ K := by
      have h1 : 0 ≤ K1 * (1024 : ℝ) ^ (ε / 4) := by positivity
      have h2 : 0 ≤ K2 * (1024 : ℝ) ^ (ε / 4) := by positivity
      dsimp only [K]; linarith only [h1, h2]
    have hpow_d : (qnorm d : ℝ) ^ (ε / 2) ≤ ((qnorm d : ℝ) + 2) ^ ε * (|(m : ℝ)| + 2) ^ ε := by
      have h1 : (qnorm d : ℝ) ^ (ε / 2) ≤ ((qnorm d : ℝ) + 2) ^ ε :=
        (Real.rpow_le_rpow hd_nn (by linarith only) (by positivity)).trans
          (Real.rpow_le_rpow_of_exponent_le hd2_ge1 (by linarith only [hε]))
      have h2 : 1 ≤ (|(m : ℝ)| + 2) ^ ε := Real.one_le_rpow hm2_ge1 hε.le
      nlinarith only [h1, h2, Real.rpow_nonneg (by positivity : (0 : ℝ) ≤ (qnorm d : ℝ) + 2) ε]
    have hpow_t : (4 * (|t| + 2)) ^ (ε / 2) * (14 * (|t| + 2)) ^ (ε / 2) =
        (56 : ℝ) ^ (ε / 2) * (|t| + 2) ^ ε := by
      rw [Real.mul_rpow (by norm_num) (by positivity), Real.mul_rpow (by norm_num) (by positivity),
        show (4 : ℝ) ^ (ε / 2) * (|t| + 2) ^ (ε / 2) * ((14 : ℝ) ^ (ε / 2) * (|t| + 2) ^ (ε / 2)) =
          ((4 : ℝ) ^ (ε / 2) * (14 : ℝ) ^ (ε / 2)) * ((|t| + 2) ^ (ε / 2) * (|t| + 2) ^ (ε / 2)) by ring,
        ← Real.mul_rpow (by norm_num) (by norm_num), ← Real.rpow_add (by positivity)]
      norm_num
    calc ‖qEulerFactor d s‖ * (‖OAI.LargePrimeGaps.zetaRegular s + 1 / (s - 1)‖ * ‖chi12.LFunction s‖)
        ≤ (Ce * (qnorm d : ℝ) ^ (ε / 2)) *
            ((Kz * (4 * (|t| + 2)) ^ (ε / 2) * (1 + 1 / ‖s - 1‖)) *
              (Kc * (14 * (|t| + 2)) ^ (ε / 2))) := hmul
      _ = (Ce * Kc * Kz) * ((4 * (|t| + 2)) ^ (ε / 2) * (14 * (|t| + 2)) ^ (ε / 2)) *
            (qnorm d : ℝ) ^ (ε / 2) * (1 + 1 / ‖s - 1‖) := by ring
      _ = (Ce * Kc * Kz * (56 : ℝ) ^ (ε / 2)) * ((qnorm d : ℝ) ^ (ε / 2) * (|t| + 2) ^ ε) *
            (1 + 1 / ‖s - 1‖) := by rw [hpow_t]; ring
      _ ≤ K * ((((qnorm d : ℝ) + 2) ^ ε * (|(m : ℝ)| + 2) ^ ε) * (|t| + 2) ^ ε) * (1 + 1 / ‖s - 1‖) := by
          have h1 : (Ce * Kc * Kz * (56 : ℝ) ^ (ε / 2)) * ((qnorm d : ℝ) ^ (ε / 2) * (|t| + 2) ^ ε) ≤
              K * ((((qnorm d : ℝ) + 2) ^ ε * (|(m : ℝ)| + 2) ^ ε) * (|t| + 2) ^ ε) :=
            mul_le_mul hK_le (mul_le_mul_of_nonneg_right hpow_d (by positivity))
              (by positivity) (by linarith only [hK_ge1])
          exact mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = K * (((qnorm d : ℝ) + 2) * (|(m : ℝ)| + 2) * (|t| + 2)) ^ ε * (1 + 1 / ‖s - 1‖) := by
          rw [Real.mul_rpow (by positivity) (by positivity),
            Real.mul_rpow (by positivity) (by positivity)]

/-! ### Part 2: Vertical line and strip lower bounds on `1 ≤ σ ≤ 2` -/

private lemma qLine_lipschitz {f : ℂ → ℂ} {t D : ℝ}
    (hf : ∀ s : ℂ, 1 ≤ s.re → DifferentiableAt ℂ f s)
    (hb : ∀ s : ℂ, 1 ≤ s.re → ‖s‖ + 2 ≤ 4 * (|t| + 2) → ‖deriv f s‖ ≤ D)
    {z w : ℂ} (hz : 1 ≤ z.re) (hw : 1 ≤ w.re)
    (hzn : ‖z‖ + 2 ≤ 4 * (|t| + 2)) (hwn : ‖w‖ + 2 ≤ 4 * (|t| + 2)) :
    ‖f z - f w‖ ≤ D * ‖z - w‖ := by
  let S : Set ℂ := {s : ℂ | 1 ≤ s.re} ∩ Metric.closedBall 0 (4 * (|t| + 2) - 2)
  have hS : Convex ℝ S := (convex_halfSpace_re_ge 1).inter (convex_closedBall 0 _)
  refine Convex.norm_image_sub_le_of_norm_deriv_le (s := S) (fun s hs => hf s hs.1) ?_ hS
    ⟨hw, by simp [Metric.mem_closedBall, dist_zero_right]; linarith only [hwn]⟩
    ⟨hz, by simp [Metric.mem_closedBall, dist_zero_right]; linarith only [hzn]⟩
  intro s hs
  exact hb s hs.1 (by have := hs.2; simp only [Metric.mem_closedBall, dist_zero_right] at this; linarith only [this])

private lemma qNonprincipal_line_lower_aux {d : ZS3} (hd : d ≠ 0) {χ : QChar d} {a : Bool} {m : ℤ}
    (hχm : χ ≠ 1 ∨ a = true ∨ m ≠ 0) {t c K P : ℝ} (hc : 0 < c) (_hc1 : c ≤ 1)
    (hK : 1 ≤ K) (hP : 1 ≤ P)
    (hnp : ∀ (ψ : QChar d) (b : Bool) (k : ℤ), (ψ ≠ 1 ∨ b = true ∨ k ≠ 0) → |k| ≤ 2 * |m| + 1 →
      ∀ s : ℂ, 1 ≤ s.re → ‖s‖ + 2 ≤ 4 * (|t| + 2) →
        ‖qLFunction ψ b k s‖ ≤ K * P ∧ ‖deriv (qLFunction ψ b k) s‖ ≤ K * P)
    (hpr : ∀ s : ℂ, 1 < s.re → ‖s‖ + 2 ≤ 4 * (|t| + 2) →
      ‖LSeries (qDirCoeff (1 : QChar d) false 0) s‖ ≤ K * P * (1 + 1 / ‖s - 1‖))
    (hsi : χ ^ 2 = 1 → qCharEval χ eta = 1 → m = 0 → c / P ≤ ‖qLFunction χ a 0 1‖) :
    min (c / 2) (1 / (256 * K ^ 6 * (K + K ^ 2 / c))) / P ^ 9 ≤ ‖qLFunction χ a m (1 + I * t)‖ := by
  have hK0 : 0 < K := by linarith only [hK]
  have hP0 : 0 < P := by linarith only [hP]
  have hKP : 1 ≤ K * P := one_le_mul_of_one_le_of_one_le hK hP
  have hm_le : |m| ≤ 2 * |m| + 1 := by linarith only [abs_nonneg m]
  have hf_diff : ∀ s : ℂ, 1 ≤ s.re → DifferentiableAt ℂ (qLFunction χ a m) s :=
    fun s hs => qLFunction_differentiableAt hd hχm (by linarith only [hs])
  have hf_deriv : ∀ s : ℂ, 1 ≤ s.re → ‖s‖ + 2 ≤ 4 * (|t| + 2) → ‖deriv (qLFunction χ a m) s‖ ≤ K * P :=
    fun s hs hn => (hnp χ a m hχm hm_le s hs hn).2
  have hn0 : ‖(1 : ℂ) + I * t‖ + 2 ≤ 4 * (|t| + 2) := by
    simpa using OAI.LargePrimeGaps.line_sample_norm (t := t) (u := t) (δ := 0) le_rfl zero_le_one
      (by linarith only [abs_nonneg t])
  have hn1 : ‖(1 : ℂ)‖ + 2 ≤ 4 * (|t| + 2) := by norm_num; linarith only [abs_nonneg t]
  by_cases hsmall : (χ ^ 2 = 1 ∧ sqFreq χ m = 0) ∧ |t| ≤ c / (2 * K * P ^ 2)
  · have htriv := (sq_trivial_iff hd χ m).mp hsmall.1
    have hdiff := qLine_lipschitz hf_diff hf_deriv (z := 1) (w := 1 + I * t)
      (by simp) (by simp) hn1 hn0
    have hnorm : ‖(1 : ℂ) - (1 + I * t)‖ = |t| := by
      rw [show (1 : ℂ) - (1 + I * t) = -(I * t) by ring, norm_neg, norm_mul, Complex.norm_I,
        one_mul, Complex.norm_real, Real.norm_eq_abs]
    rw [hnorm] at hdiff
    have hdiff' : ‖qLFunction χ a m 1 - qLFunction χ a m (1 + I * t)‖ ≤ c / (2 * P) := by
      calc ‖qLFunction χ a m 1 - qLFunction χ a m (1 + I * t)‖
          ≤ K * P * |t| := hdiff
        _ ≤ K * P * (c / (2 * K * P ^ 2)) := mul_le_mul_of_nonneg_left hsmall.2 (by positivity)
        _ = c / (2 * P) := by field_simp [hK0.ne', hP0.ne']
    have hval : c / (2 * P) ≤ ‖qLFunction χ a m (1 + I * t)‖ := by
      have htri := norm_add_le (qLFunction χ a m 1 - qLFunction χ a m (1 + I * t)) (qLFunction χ a m (1 + I * t))
      rw [sub_add_cancel] at htri
      have hsi' := hsi htriv.1 htriv.2.1 htriv.2.2
      rw [← htriv.2.2] at hsi'
      have heq : c / P = 2 * (c / (2 * P)) := by ring
      rw [heq] at hsi'
      linarith only [htri, hdiff', hsi']
    have hP9 : P ≤ P ^ 9 := by simpa using pow_le_pow_right₀ hP (show (1 : ℕ) ≤ 9 by norm_num)
    calc min (c / 2) (1 / (256 * K ^ 6 * (K + K ^ 2 / c))) / P ^ 9
        ≤ (c / 2) / P ^ 9 := div_le_div_of_nonneg_right (min_le_left _ _) (by positivity)
      _ ≤ (c / 2) / P := div_le_div_of_nonneg_left (by positivity) hP0 hP9
      _ = c / (2 * P) := by ring
      _ ≤ ‖qLFunction χ a m (1 + I * t)‖ := hval
  · have hE_ge1 : 1 ≤ (K + K ^ 2 / c) * P ^ 3 :=
      one_le_mul_of_one_le_of_one_le (by linarith only [hK, div_pos (pow_pos hK0 2) hc]) (one_le_pow₀ hP)
    have hLo : 1 / (256 * (K * P) ^ 6 * ((K + K ^ 2 / c) * P ^ 3)) ≤ ‖qLFunction χ a m (1 + I * t)‖ := by
      refine OAI.LargePrimeGaps.three_four_one_lower (norm_nonneg _) hKP hE_ge1 fun δ hδ hδ1 => ?_
      have hrδ : ((1 : ℂ) + δ + I * t).re = 1 + δ := by simp
      have hrδ2 : ((1 : ℂ) + δ + 2 * I * t).re = 1 + δ := by simp
      have hnδ := OAI.LargePrimeGaps.line_sample_norm hδ.le hδ1 (t := t) (u := t)
        (by linarith only [abs_nonneg t])
      have hnδ2 : ‖(1 : ℂ) + δ + 2 * I * t‖ + 2 ≤ 4 * (|t| + 2) := by
        simpa only [show I * ((2 * t : ℝ) : ℂ) = 2 * I * t by push_cast; ring] using
          OAI.LargePrimeGaps.line_sample_norm hδ.le hδ1 (t := t) (u := 2 * t) (by rw [abs_mul]; norm_num)
      have hL0 : ‖LSeries (qDirCoeff (1 : QChar d) false 0) ((1 + δ : ℝ) : ℂ)‖ ≤ 2 * (K * P) / δ := by
        have hn : ‖(1 : ℂ) + δ‖ + 2 ≤ 4 * (|t| + 2) := by
          simpa using OAI.LargePrimeGaps.line_sample_norm hδ.le hδ1 (t := t) (u := 0) (by simp)
        have h1 := hpr (1 + δ) (by simp; linarith only [hδ]) hn
        have hden : ‖(1 : ℂ) + δ - 1‖ = δ := by
          simp [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hδ]
        rw [hden] at h1
        have hcast : ((1 + δ : ℝ) : ℂ) = (1 : ℂ) + δ := by push_cast; ring
        rw [hcast]
        refine h1.trans ?_
        have h12 : 1 + 1 / δ ≤ 2 / δ := by
          rw [le_div_iff₀ hδ, add_mul, one_mul, one_div_mul_cancel hδ.ne']
          linarith only [hδ1]
        calc K * P * (1 + 1 / δ) ≤ K * P * (2 / δ) := mul_le_mul_of_nonneg_left h12 (by positivity)
          _ = 2 * (K * P) / δ := by ring
      have hLχ : ‖LSeries (qDirCoeff χ a m) (((1 + δ : ℝ) : ℂ) + I * t)‖ ≤
          ‖qLFunction χ a m (1 + I * t)‖ + (K * P) * δ := by
        have hcast : ((1 + δ : ℝ) : ℂ) + I * t = (1 : ℂ) + δ + I * t := by push_cast; ring
        rw [hcast, ← qLFunction_eq_LSeries hd χ a m (by rw [hrδ]; linarith only [hδ])]
        have hl := qLine_lipschitz hf_diff hf_deriv (z := 1 + δ + I * t) (w := 1 + I * t)
          (by rw [hrδ]; linarith only [hδ]) (by simp) hnδ hn0
        have hden : ‖(1 : ℂ) + δ + I * t - (1 + I * t)‖ = δ := by
          rw [show (1 : ℂ) + δ + I * t - (1 + I * t) = (δ : ℂ) by ring,
            Complex.norm_real, Real.norm_eq_abs, abs_of_pos hδ]
        rw [hden] at hl
        have ht := norm_add_le (qLFunction χ a m (1 + δ + I * t) - qLFunction χ a m (1 + I * t))
          (qLFunction χ a m (1 + I * t))
        rw [sub_add_cancel] at ht
        linarith only [ht, hl]
      have hL2 : ‖LSeries (qDirCoeff (χ ^ 2) false (sqFreq χ m)) (((1 + δ : ℝ) : ℂ) + 2 * I * t)‖ ≤
          (K + K ^ 2 / c) * P ^ 3 := by
        have hcast : ((1 + δ : ℝ) : ℂ) + 2 * I * t = (1 : ℂ) + δ + 2 * I * t := by push_cast; ring
        rw [hcast]
        have hP3 : P ≤ P ^ 3 := by simpa using pow_le_pow_right₀ hP (show (1 : ℕ) ≤ 3 by norm_num)
        by_cases hχ2 : χ ^ 2 = 1 ∧ sqFreq χ m = 0
        · rw [hχ2.1, hχ2.2]
          have ht : c / (2 * K * P ^ 2) < |t| := lt_of_not_ge fun ht => hsmall ⟨hχ2, ht⟩
          have ht0 : 0 < |t| := lt_trans (by positivity : 0 < c / (2 * K * P ^ 2)) ht
          have h1 := hpr (1 + δ + 2 * I * t) (by rw [hrδ2]; linarith only [hδ]) hnδ2
          have hn : 2 * |t| ≤ ‖(1 : ℂ) + δ + 2 * I * t - 1‖ := by
            have h := Complex.abs_im_le_norm ((1 : ℂ) + δ + 2 * I * t - 1)
            simpa [abs_mul] using h
          have hfrac : 1 / ‖(1 : ℂ) + δ + 2 * I * t - 1‖ ≤ K * P ^ 2 / c := by
            refine (div_le_div_of_nonneg_left zero_le_one (by positivity : 0 < 2 * |t|) hn).trans ?_
            rw [div_le_iff₀ (by positivity : 0 < 2 * |t|)]
            have ht' := (div_lt_iff₀ (by positivity : 0 < 2 * K * P ^ 2)).1 ht
            rw [div_mul_eq_mul_div, le_div_iff₀ hc]
            nlinarith only [ht', hc]
          calc ‖LSeries (qDirCoeff (1 : QChar d) false 0) (1 + δ + 2 * I * t)‖
              ≤ K * P * (1 + 1 / ‖(1 : ℂ) + δ + 2 * I * t - 1‖) := h1
            _ ≤ K * P * (1 + K * P ^ 2 / c) :=
                mul_le_mul_of_nonneg_left (add_le_add le_rfl hfrac) (by positivity)
            _ = K * P + (K ^ 2 / c) * P ^ 3 := by ring
            _ ≤ K * P ^ 3 + (K ^ 2 / c) * P ^ 3 :=
                (add_le_add (mul_le_mul_of_nonneg_left hP3 hK0.le) le_rfl)
            _ = (K + K ^ 2 / c) * P ^ 3 := by ring
        · have hne2 : χ ^ 2 ≠ 1 ∨ false = true ∨ sqFreq χ m ≠ 0 := by
            rcases not_and_or.mp hχ2 with h | h
            · exact Or.inl h
            · exact Or.inr (Or.inr h)
          rw [← qLFunction_eq_LSeries hd (χ ^ 2) false (sqFreq χ m) (by rw [hrδ2]; linarith only [hδ])]
          have h1 := (hnp (χ ^ 2) false (sqFreq χ m) hne2 (sqFreq_abs_le χ m) (1 + δ + 2 * I * t)
            (by rw [hrδ2]; linarith only [hδ]) hnδ2).1
          have hKc_nn : 0 ≤ (K ^ 2 / c) * P ^ 3 := by positivity
          have hKP3 : K * P ≤ K * P ^ 3 := mul_le_mul_of_nonneg_left hP3 hK0.le
          linarith only [h1, hKP3, hKc_nn]
      have hprod := qLSeries_three_four_one hd χ a m (by linarith only [hδ] : 1 < 1 + δ) t
      exact hprod.trans (by gcongr)
    calc min (c / 2) (1 / (256 * K ^ 6 * (K + K ^ 2 / c))) / P ^ 9
        ≤ (1 / (256 * K ^ 6 * (K + K ^ 2 / c))) / P ^ 9 :=
          div_le_div_of_nonneg_right (min_le_right _ _) (by positivity)
      _ = 1 / (256 * (K * P) ^ 6 * ((K + K ^ 2 / c) * P ^ 3)) := by
            field_simp [hK0.ne', hP0.ne', hc.ne']
      _ ≤ ‖qLFunction χ a m (1 + I * t)‖ := hLo

/-- Vertical line lower bound on `Re(s) = 1` for primitive Grössencharaktere `(χ, m) ≠ (1, 0)`. -/
lemma qLFunction_line_lower (hSiegel : QuadraticSiegelProp) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ c : ℝ, 0 < c ∧ ∀ (d : ZS3), IsRep d → ∀ (χ : QChar d) (a : Bool) (m : ℤ),
      qIsPrimitive χ → (χ ≠ 1 ∨ a = true ∨ m ≠ 0) → ∀ t : ℝ,
        c * (((qnorm d : ℝ) + 2) * (|(m : ℝ)| + 2) * (|t| + 2)) ^ (-ε) ≤
          ‖qLFunction χ a m (1 + I * t)‖ := by
  obtain ⟨K, hK, hup⟩ := qLine_upper_bounds (ε := ε / 9) (by linarith only [hε]) (by linarith only [hε1])
  obtain ⟨c0, hc0, hsiegel⟩ := hSiegel (ε / 9)
    (by linarith only [hε]) (by linarith only [hε1])
  let c : ℝ := min c0 1
  have hc : 0 < c := lt_min hc0 zero_lt_one
  have hc1 : c ≤ 1 := min_le_right _ _
  have hK0 : 0 < K := by linarith only [hK]
  let c' : ℝ := min (c / 2) (1 / (256 * K ^ 6 * (K + K ^ 2 / c)))
  have hc' : 0 < c' := by dsimp only [c']; positivity
  refine ⟨c', hc', fun d hp χ a m hprim hχm t => ?_⟩
  have hd : d ≠ 0 := hp.ne_zero
  let X : ℝ := ((qnorm d : ℝ) + 2) * (|(m : ℝ)| + 2) * (|t| + 2)
  let P : ℝ := X ^ (ε / 9)
  have hX1 : 1 ≤ X := by
    dsimp only [X]
    have h1 : 1 ≤ ((qnorm d : ℝ) + 2) * (|(m : ℝ)| + 2) := by
      nlinarith only [Nat.cast_nonneg (α := ℝ) (qnorm d), abs_nonneg (m : ℝ)]
    nlinarith only [h1, abs_nonneg t]
  have hX0 : 0 < X := by linarith only [hX1]
  have hP1 : 1 ≤ P := Real.one_le_rpow hX1 (by positivity)
  have hsi : χ ^ 2 = 1 → qCharEval χ eta = 1 → m = 0 → c / P ≤ ‖qLFunction χ a 0 1‖ := by
    intro hsq heps hm0
    have hχ : χ ≠ 1 ∨ a = true := by
      rcases hχm with h | h | h
      · exact Or.inl h
      · exact Or.inr h
      · exact (h hm0).elim
    have h1 := hsiegel d hp χ a hprim heps hχ hsq
    have hdX : (qnorm d : ℝ) + 1 ≤ X := by
      dsimp only [X]
      have hmt : 1 ≤ (|(m : ℝ)| + 2) * (|t| + 2) := by
        nlinarith only [abs_nonneg (m : ℝ), abs_nonneg t]
      nlinarith only [hmt, Nat.cast_nonneg (α := ℝ) (qnorm d)]
    have hpow : X ^ (-(ε / 9)) ≤ ((qnorm d : ℝ) + 1) ^ (-(ε / 9)) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) hdX (by linarith only [hε])
    calc c / P = c * X ^ (-(ε / 9)) := by dsimp only [P]; rw [Real.rpow_neg hX0.le, div_eq_mul_inv]
      _ ≤ c0 * X ^ (-(ε / 9)) :=
          mul_le_mul_of_nonneg_right (min_le_left _ _) (Real.rpow_nonneg hX0.le _)
      _ ≤ c0 * ((qnorm d : ℝ) + 1) ^ (-(ε / 9)) := mul_le_mul_of_nonneg_left hpow hc0.le
      _ ≤ ‖qLFunction χ a 0 1‖ := h1
  have haux := qNonprincipal_line_lower_aux hd hχm hc hc1 hK hP1
    (hup d hd m t).1 (hup d hd m t).2 hsi
  have hP9 : P ^ 9 = X ^ ε := by
    dsimp only [P]
    rw [← Real.rpow_mul_natCast hX0.le]
    congr 1; push_cast; ring
  rw [hP9] at haux
  change c' * X ^ (-ε) ≤ ‖qLFunction χ a m (1 + I * t)‖
  dsimp only [c']
  simpa only [Real.rpow_neg hX0.le, div_eq_mul_inv] using haux

private lemma qInterior_lower {d : ZS3} (hd : d ≠ 0) {χ : QChar d} {a : Bool} {m : ℤ}
    {t K P δ : ℝ} (hK : 1 ≤ K) (hP : 1 ≤ P) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hnp : ∀ (ψ : QChar d) (b : Bool) (k : ℤ), (ψ ≠ 1 ∨ b = true ∨ k ≠ 0) → |k| ≤ 2 * |m| + 1 →
      ∀ s : ℂ, 1 ≤ s.re → ‖s‖ + 2 ≤ 4 * (|t| + 2) →
        ‖qLFunction ψ b k s‖ ≤ K * P ∧ ‖deriv (qLFunction ψ b k) s‖ ≤ K * P)
    (hpr : ∀ s : ℂ, 1 < s.re → ‖s‖ + 2 ≤ 4 * (|t| + 2) →
      ‖LSeries (qDirCoeff (1 : QChar d) false 0) s‖ ≤ K * P * (1 + 1 / ‖s - 1‖)) :
    δ / (2 * K * P) ≤ ‖qLFunction χ a m (1 + δ + I * t)‖ := by
  have hKP : 1 ≤ K * P := one_le_mul_of_one_le_of_one_le hK hP
  have hKP0 : 0 < K * P := by linarith only [hKP]
  have hb : ∀ (ψ : QChar d) (b : Bool) (k : ℤ), |k| ≤ 2 * |m| + 1 → ∀ u : ℝ, |u| ≤ 2 * |t| →
      ‖LSeries (qDirCoeff ψ b k) ((1 + δ : ℝ) + I * u)‖ ≤ 2 * K * P / δ := by
    intro ψ b k hk u hu
    have hcast : ((1 + δ : ℝ) : ℂ) + I * u = (1 : ℂ) + δ + I * u := by push_cast; ring
    have hre : ((1 : ℂ) + δ + I * u).re = 1 + δ := by simp
    have hnorm := OAI.LargePrimeGaps.line_sample_norm hδ.le hδ1 hu
    rw [hcast]
    by_cases hψk : ψ = 1 ∧ b = false ∧ k = 0
    · rw [hψk.1, hψk.2.1, hψk.2.2]
      have h1 := hpr (1 + δ + I * u) (by rw [hre]; linarith only [hδ]) hnorm
      have hn : δ ≤ ‖(1 : ℂ) + δ + I * u - 1‖ := by
        simpa using Complex.re_le_norm ((1 : ℂ) + δ + I * u - 1)
      have hfrac : 1 / ‖(1 : ℂ) + δ + I * u - 1‖ ≤ 1 / δ :=
        div_le_div_of_nonneg_left zero_le_one hδ hn
      have h12 : 1 + 1 / δ ≤ 2 / δ := by
        rw [le_div_iff₀ hδ, add_mul, one_mul, one_div_mul_cancel hδ.ne']; linarith only [hδ1]
      calc ‖LSeries (qDirCoeff (1 : QChar d) false 0) (1 + δ + I * u)‖
          ≤ K * P * (1 + 1 / ‖(1 : ℂ) + δ + I * u - 1‖) := h1
        _ ≤ K * P * (1 + 1 / δ) := mul_le_mul_of_nonneg_left (add_le_add le_rfl hfrac) hKP0.le
        _ ≤ K * P * (2 / δ) := mul_le_mul_of_nonneg_left h12 hKP0.le
        _ = 2 * K * P / δ := by ring
    · have hne : ψ ≠ 1 ∨ b = true ∨ k ≠ 0 := by
        by_contra hcon
        simp only [not_or, not_not, Bool.not_eq_true] at hcon
        exact hψk hcon
      rw [← qLFunction_eq_LSeries hd ψ b k (by rw [hre]; linarith only [hδ])]
      have h1 := (hnp ψ b k hne hk (1 + δ + I * u) (by rw [hre]; linarith only [hδ]) hnorm).1
      have h2 : K * P ≤ 2 * K * P / δ := by
        rw [le_div_iff₀ hδ]; nlinarith only [hδ1, hKP0]
      exact h1.trans h2
  have h0 : ‖LSeries (qDirCoeff (1 : QChar d) false 0) ((1 + δ : ℝ) : ℂ)‖ ≤ 2 * K * P / δ := by
    simpa using hb (1 : QChar d) false 0 (by rw [abs_zero]; linarith only [abs_nonneg m]) 0 (by simp)
  have h2 : ‖LSeries (qDirCoeff (χ ^ 2) false (sqFreq χ m)) (((1 + δ : ℝ) : ℂ) + 2 * I * t)‖ ≤ 2 * K * P / δ := by
    simpa only [show I * ((2 * t : ℝ) : ℂ) = 2 * I * t by push_cast; ring] using
      hb (χ ^ 2) false (sqFreq χ m) (sqFreq_abs_le χ m) (2 * t) (by rw [abs_mul]; norm_num)
  have hprod := qLSeries_three_four_one hd χ a m (by linarith only [hδ] : 1 < 1 + δ) t
  have hcast : ((1 + δ : ℝ) : ℂ) + I * t = (1 : ℂ) + δ + I * t := by push_cast; ring
  rw [hcast] at hprod
  rw [← qLFunction_eq_LSeries hd χ a m (by simp; linarith only [hδ])] at hprod
  have hu : 1 ≤ (2 * K * P / δ) ^ 3 * ‖qLFunction χ a m (1 + δ + I * t)‖ ^ 4 * (2 * K * P / δ) :=
    hprod.trans (by gcongr)
  have hp : (1 : ℝ) ^ 4 ≤ ((2 * K * P / δ) * ‖qLFunction χ a m (1 + δ + I * t)‖) ^ 4 := by
    convert hu using 1 <;> ring
  have hv := le_of_pow_le_pow_left₀ (by norm_num : (4 : ℕ) ≠ 0) (by positivity) hp
  rw [div_le_iff₀ (by positivity : 0 < 2 * K * P)]
  have heq : (2 * K * P / δ) * ‖qLFunction χ a m (1 + δ + I * t)‖ =
      ‖qLFunction χ a m (1 + δ + I * t)‖ * (2 * K * P) / δ := by ring
  rw [heq] at hv
  simpa only [one_mul] using (le_div_iff₀ hδ).1 hv

private lemma qNonprincipal_strip_lower_aux {d : ZS3} (hd : d ≠ 0) {χ : QChar d} {a : Bool} {m : ℤ}
    (hχm : χ ≠ 1 ∨ a = true ∨ m ≠ 0) {t c K P δ : ℝ} (hc : 0 < c) (hK : 1 ≤ K) (hP : 1 ≤ P)
    (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (hnp : ∀ (ψ : QChar d) (b : Bool) (k : ℤ), (ψ ≠ 1 ∨ b = true ∨ k ≠ 0) → |k| ≤ 2 * |m| + 1 →
      ∀ s : ℂ, 1 ≤ s.re → ‖s‖ + 2 ≤ 4 * (|t| + 2) →
        ‖qLFunction ψ b k s‖ ≤ K * P ∧ ‖deriv (qLFunction ψ b k) s‖ ≤ K * P)
    (hpr : ∀ s : ℂ, 1 < s.re → ‖s‖ + 2 ≤ 4 * (|t| + 2) →
      ‖LSeries (qDirCoeff (1 : QChar d) false 0) s‖ ≤ K * P * (1 + 1 / ‖s - 1‖))
    (hl : c / P ≤ ‖qLFunction χ a m (1 + I * t)‖) :
    (c / (4 * K ^ 2)) / P ^ 3 ≤ ‖qLFunction χ a m (1 + δ + I * t)‖ := by
  have hK0 : 0 < K := by linarith only [hK]
  have hP0 : 0 < P := by linarith only [hP]
  by_cases hnear : δ ≤ c / (2 * K * P ^ 2)
  · have hn0 : ‖(1 : ℂ) + I * t‖ + 2 ≤ 4 * (|t| + 2) := by
      simpa using OAI.LargePrimeGaps.line_sample_norm (t := t) (u := t) (δ := 0) le_rfl zero_le_one
        (by linarith only [abs_nonneg t])
    have hnδ := OAI.LargePrimeGaps.line_sample_norm hδ hδ1 (t := t) (u := t)
      (by linarith only [abs_nonneg t])
    have hdif := qLine_lipschitz
      (fun s hs => qLFunction_differentiableAt hd hχm (by linarith only [hs]))
      (fun s hs hn => (hnp χ a m hχm (by linarith only [abs_nonneg m]) s hs hn).2)
      (z := 1 + I * t) (w := 1 + δ + I * t) (by simp) (by simp; linarith only [hδ]) hn0 hnδ
    have hnorm : ‖(1 : ℂ) + I * t - (1 + δ + I * t)‖ = δ := by
      rw [show (1 : ℂ) + I * t - (1 + δ + I * t) = -(δ : ℂ) by ring, norm_neg,
        Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hδ]
    rw [hnorm] at hdif
    have hdb : ‖qLFunction χ a m (1 + I * t) - qLFunction χ a m (1 + δ + I * t)‖ ≤ c / (2 * P) := by
      calc ‖qLFunction χ a m (1 + I * t) - qLFunction χ a m (1 + δ + I * t)‖
          ≤ K * P * δ := hdif
        _ ≤ K * P * (c / (2 * K * P ^ 2)) := mul_le_mul_of_nonneg_left hnear (by positivity)
        _ = c / (2 * P) := by field_simp [hK0.ne', hP0.ne']
    have htri := norm_add_le (qLFunction χ a m (1 + I * t) - qLFunction χ a m (1 + δ + I * t))
      (qLFunction χ a m (1 + δ + I * t))
    rw [sub_add_cancel] at htri
    have hva : c / (2 * P) ≤ ‖qLFunction χ a m (1 + δ + I * t)‖ := by
      have heq : c / P = 2 * (c / (2 * P)) := by ring
      rw [heq] at hl
      linarith only [htri, hdb, hl]
    refine le_trans ?_ hva
    rw [div_div]
    refine div_le_div_of_nonneg_left hc.le (by positivity) ?_
    have hP3 : P ≤ P ^ 3 := by simpa using pow_le_pow_right₀ hP (show (1 : ℕ) ≤ 3 by norm_num)
    have hK2 : 1 ≤ K ^ 2 := one_le_pow₀ hK
    have h1 : 2 * P ≤ 4 * K ^ 2 * P := by nlinarith only [hK2, hP0]
    have h2 : 4 * K ^ 2 * P ≤ 4 * K ^ 2 * P ^ 3 :=
      mul_le_mul_of_nonneg_left hP3 (by positivity)
    linarith only [h1, h2]
  · have hδ0 : 0 < δ := lt_trans (by positivity : 0 < c / (2 * K * P ^ 2)) (lt_of_not_ge hnear)
    refine le_trans ?_ (qInterior_lower hd hK hP hδ0 hδ1 hnp hpr)
    calc (c / (4 * K ^ 2)) / P ^ 3 = (c / (2 * K * P ^ 2)) / (2 * K * P) := by
          field_simp [hK0.ne', hP0.ne']; ring
      _ ≤ δ / (2 * K * P) := div_le_div_of_nonneg_right (le_of_not_ge hnear) (by positivity)

/-- Uniform strip lower bound on `1 ≤ σ ≤ 2` for primitive Grössencharaktere `(χ, m) ≠ (1, 0)`. -/
theorem qLFunction_strip_lower (hSiegel : QuadraticSiegelProp) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ c : ℝ, 0 < c ∧ ∀ (d : ZS3), IsRep d → ∀ (χ : QChar d) (a : Bool) (m : ℤ),
      qIsPrimitive χ → (χ ≠ 1 ∨ a = true ∨ m ≠ 0) → ∀ σ t : ℝ, 1 ≤ σ → σ ≤ 2 →
        c * (((qnorm d : ℝ) + 2) * (|(m : ℝ)| + 2) * (|t| + 2)) ^ (-ε) ≤
          ‖qLFunction χ a m ((σ : ℂ) + I * t)‖ := by
  obtain ⟨K, hK, hup⟩ := qLine_upper_bounds (ε := ε / 3) (by linarith only [hε]) (by linarith only [hε1])
  obtain ⟨c, hc, hline⟩ := qLFunction_line_lower hSiegel (ε := ε / 3) (by linarith only [hε]) (by linarith only [hε1])
  have hK0 : 0 < K := by linarith only [hK]
  refine ⟨c / (4 * K ^ 2), by positivity, fun d hp χ a m hprim hχm σ t hσ hσ2 => ?_⟩
  have hd : d ≠ 0 := hp.ne_zero
  let X : ℝ := ((qnorm d : ℝ) + 2) * (|(m : ℝ)| + 2) * (|t| + 2)
  let P : ℝ := X ^ (ε / 3)
  have hX1 : 1 ≤ X := by
    dsimp only [X]
    have h1 : 1 ≤ ((qnorm d : ℝ) + 2) * (|(m : ℝ)| + 2) := by
      nlinarith only [Nat.cast_nonneg (α := ℝ) (qnorm d), abs_nonneg (m : ℝ)]
    nlinarith only [h1, abs_nonneg t]
  have hX0 : 0 < X := by linarith only [hX1]
  have hP1 : 1 ≤ P := Real.one_le_rpow hX1 (by positivity)
  have hl : c / P ≤ ‖qLFunction χ a m (1 + I * t)‖ := by
    have h := hline d hp χ a m hprim hχm t
    change c * X ^ (-(ε / 3)) ≤ _ at h
    simpa only [P, Real.rpow_neg hX0.le, div_eq_mul_inv] using h
  have hb := qNonprincipal_strip_lower_aux hd hχm hc hK hP1 (δ := σ - 1)
    (by linarith only [hσ]) (by linarith only [hσ2]) (hup d hd m t).1 (hup d hd m t).2 hl
  have hP3 : P ^ 3 = X ^ ε := by
    dsimp only [P]; rw [← Real.rpow_mul_natCast hX0.le]; congr 1; push_cast; ring
  have hs : (1 : ℂ) + ((σ - 1 : ℝ) : ℂ) + I * t = (σ : ℂ) + I * t := by push_cast; ring
  rw [hP3, hs] at hb
  change (c / (4 * K ^ 2)) * X ^ (-ε) ≤ ‖qLFunction χ a m ((σ : ℂ) + I * t)‖
  simpa only [Real.rpow_neg hX0.le, div_eq_mul_inv] using hb

/-- Nonvanishing of `qLFunction χ a m` on `Re(s) ≥ 1` for primitive `(χ, m) ≠ (1, 0)`. -/
lemma qLFunction_ne_zero_of_one_le_re (hSiegel : QuadraticSiegelProp) {d : ZS3} (hp : IsRep d)
    {χ : QChar d} {a : Bool} {m : ℤ} (hprim : qIsPrimitive χ) (hχm : χ ≠ 1 ∨ a = true ∨ m ≠ 0)
    {s : ℂ} (hs : 1 ≤ s.re) : qLFunction χ a m s ≠ 0 := by
  have hd : d ≠ 0 := hp.ne_zero
  by_cases hs2 : s.re ≤ 2
  · obtain ⟨c, hc, hstrip⟩ := qLFunction_strip_lower hSiegel (ε := 1) zero_lt_one le_rfl
    have h := hstrip d hp χ a m hprim hχm s.re s.im hs hs2
    have hseq : (s.re : ℂ) + I * (s.im : ℂ) = s := by
      apply Complex.ext <;> simp
    rw [hseq] at h
    have hpos : 0 < ‖qLFunction χ a m s‖ := lt_of_lt_of_le (by positivity) h
    exact norm_pos_iff.1 hpos
  · push Not at hs2
    rw [qLFunction_eq_LSeries hd χ a m (by linarith only [hs2])]
    exact LSeries_qDirCoeff_ne_zero hd χ a m (by linarith only [hs2])

lemma qLogRiesz_analyticAt (hSiegel : QuadraticSiegelProp) {d : ZS3} (hp : IsRep d)
    {χ : QChar d} {a : Bool} {m : ℤ} (hprim : qIsPrimitive χ) (hχm : χ ≠ 1 ∨ a = true ∨ m ≠ 0)
    {s : ℂ} (hs : 1 ≤ s.re) : AnalyticAt ℂ (OAI.LargePrimeGaps.logRiesz (qLFunction χ a m)) s := by
  have hd : d ≠ 0 := hp.ne_zero
  have hf : AnalyticAt ℂ (qLFunction χ a m) s := qLFunction_analyticAt hd hχm (by linarith only [hs])
  have hne : qLFunction χ a m s ≠ 0 := qLFunction_ne_zero_of_one_le_re hSiegel hp hprim hχm hs
  have hs0 : s ≠ 0 := fun h => by rw [h] at hs; norm_num at hs
  have hs1 : s + 1 ≠ 0 := fun h => by
    have := congrArg Complex.re h; simp at this; linarith only [this, hs]
  unfold OAI.LargePrimeGaps.logRiesz
  exact ((hf.deriv.neg.div hf hne).div (analyticAt_id.mul (analyticAt_id.add analyticAt_const))
    (mul_ne_zero hs0 hs1))

/-! ### Part 3: `logRiesz` derivative decay, Mellin inversion, and unsmoothing -/

lemma qLogRiesz_bound (hSiegel : QuadraticSiegelProp) (n : ℕ) :
    ∃ D : ℝ, 0 < D ∧ ∀ (d : ZS3), IsRep d → ∀ (χ : QChar d) (a : Bool) (m : ℤ),
      qIsPrimitive χ → (χ ≠ 1 ∨ a = true ∨ m ≠ 0) → ∀ σ t : ℝ, 1 ≤ σ → σ ≤ 2 →
        ‖iteratedDeriv n (OAI.LargePrimeGaps.logRiesz (qLFunction χ a m)) ((σ : ℂ) + I * t)‖ ≤
          D * (((qnorm d : ℝ) + 2) * (|(m : ℝ)| + 2)) ^ (1 / 2 : ℝ) * (|t| + 2) ^ (-(3 / 2 : ℝ)) := by
  let ε : ℝ := 1 / (4 * ((n + 1 : ℕ) : ℝ))
  have hε : 0 < ε := by dsimp only [ε]; positivity
  have hε1 : ε ≤ 1 := by
    dsimp only [ε]
    rw [div_le_one (by positivity)]
    have hn : (1 : ℝ) ≤ (n + 1 : ℕ) := by exact_mod_cast Nat.succ_pos n
    linarith only [hn]
  obtain ⟨c, hc, hl⟩ := qLFunction_strip_lower hSiegel hε hε1
  obtain ⟨K0, hK0, hb⟩ := deriv_qLFunction_norm_small_power (ε := ε / 8)
    (by linarith only [hε]) (by linarith only [hε1])
  let K : ℝ := K0 * (81 : ℝ) ^ (ε / 4)
  have hK : 0 < K := by dsimp only [K]; positivity
  let rad : ℝ := min (min (1 / 4 : ℝ) (ε / 16)) (c / (2 * K))
  have hrad : 0 < rad := by dsimp only [rad]; positivity
  have hrad1 : rad ≤ 1 / 4 := (min_le_left _ _).trans (min_le_left _ _)
  have hradε : rad ≤ (ε / 4) / 4 := by
    have h : rad ≤ ε / 16 := (min_le_left (min (1 / 4 : ℝ) (ε / 16)) (c / (2 * K))).trans
      (min_le_right (1 / 4 : ℝ) (ε / 16))
    linarith only [h]
  have hKrad : K * rad ≤ c / 2 := by
    have h : rad ≤ c / (2 * K) := min_le_right _ _
    calc K * rad ≤ K * (c / (2 * K)) := mul_le_mul_of_nonneg_left h hK.le
      _ = c / 2 := by field_simp [hK.ne']
  let D : ℝ := (n.factorial : ℝ) * (32 * K / c) / rad ^ n
  have hD : 0 < D := by dsimp only [D]; positivity
  refine ⟨D, hD, fun d hp χ a m hprim hχm σ t hσ hσ2 => ?_⟩
  have hd : d ≠ 0 := hp.ne_zero
  let X : ℝ := ((qnorm d : ℝ) + 2) * (|(m : ℝ)| + 2) * (|t| + 2)
  let P : ℝ := X ^ ε
  have hX1 : 1 ≤ X := by
    dsimp only [X]
    have h1 : 1 ≤ ((qnorm d : ℝ) + 2) * (|(m : ℝ)| + 2) := by
      nlinarith only [Nat.cast_nonneg (α := ℝ) (qnorm d), abs_nonneg (m : ℝ)]
    nlinarith only [h1, abs_nonneg t]
  have hX0 : 0 < X := by linarith only [hX1]
  have hP1 : 1 ≤ P := Real.one_le_rpow hX1 hε.le
  have hlow : c * 1 / P ≤ ‖qLFunction χ a m ((σ : ℂ) + I * t)‖ := by
    have h := hl d hp χ a m hprim hχm σ t hσ hσ2
    change c * X ^ (-ε) ≤ _ at h
    simpa only [P, mul_one, Real.rpow_neg hX0.le, div_eq_mul_inv] using h
  have hbound : ∀ w ∈ Metric.closedBall ((σ : ℂ) + I * t) (rad / P ^ 2),
      ‖deriv (qLFunction χ a m) w‖ ≤ K * 1 * P := by
    intro w hw
    obtain ⟨hre, hnorm⟩ := OAI.LargePrimeGaps.near_strip_geometry hσ hσ2 hP1 hrad.le hrad1 hradε hw
    have hw_re : 1 - (ε / 8) / 2 ≤ w.re := by linarith only [hre]
    have h := hb d hd χ a m hχm w hw_re
    rw [show 2 * (ε / 8) = ε / 4 by ring] at h
    have hd_nn : (0 : ℝ) ≤ qnorm d := Nat.cast_nonneg _
    have hd2_ge1 : (1 : ℝ) ≤ (qnorm d : ℝ) + 2 := by linarith only [hd_nn]
    have hm2_ge1 : (1 : ℝ) ≤ |(m : ℝ)| + 2 := by linarith only [abs_nonneg (m : ℝ)]
    have hbase : (qnorm d : ℝ) * ((|m| : ℝ) + 1) ^ 2 * (‖w‖ + 2) ^ 4 ≤
        81 * (((qnorm d : ℝ) + 2) * (|(m : ℝ)| + 2) ^ 2 * (|t| + 2) ^ 4) := by
      have h1 : (‖w‖ + 2) ^ 4 ≤ 81 * (|t| + 2) ^ 4 := by
        have := pow_le_pow_left₀ (by positivity) hnorm 4
        linarith only [this, show (3 * (|t| + 2)) ^ 4 = 81 * (|t| + 2) ^ 4 by ring]
      have h2 : ((|m| : ℝ) + 1) ^ 2 ≤ (|(m : ℝ)| + 2) ^ 2 := by
        exact pow_le_pow_left₀ (by positivity) (by linarith only) 2
      have h3 : (qnorm d : ℝ) * ((|m| : ℝ) + 1) ^ 2 ≤ ((qnorm d : ℝ) + 2) * (|(m : ℝ)| + 2) ^ 2 :=
        mul_le_mul (by linarith only) h2 (by positivity) (by positivity)
      have h4 := mul_le_mul h3 h1 (by positivity) (by positivity)
      linarith only [h4, show ((qnorm d : ℝ) + 2) * (|(m : ℝ)| + 2) ^ 2 * (81 * (|t| + 2) ^ 4) =
        81 * (((qnorm d : ℝ) + 2) * (|(m : ℝ)| + 2) ^ 2 * (|t| + 2) ^ 4) by ring]
    calc ‖deriv (qLFunction χ a m) w‖
        ≤ K0 * ((qnorm d : ℝ) * ((|m| : ℝ) + 1) ^ 2 * (‖w‖ + 2) ^ 4) ^ (ε / 4) := h
      _ ≤ K0 * (81 * (((qnorm d : ℝ) + 2) * (|(m : ℝ)| + 2) ^ 2 * (|t| + 2) ^ 4)) ^ (ε / 4) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hbase (by positivity)) hK0.le
      _ = K * (((qnorm d : ℝ) + 2) ^ (ε / 4) * ((|(m : ℝ)| + 2) ^ 2) ^ (ε / 4) * ((|t| + 2) ^ 4) ^ (ε / 4)) := by
          rw [Real.mul_rpow (by norm_num) (by positivity),
            Real.mul_rpow (by positivity) (by positivity),
            Real.mul_rpow (by positivity) (by positivity)]
          dsimp only [K]; ring
      _ = K * (((qnorm d : ℝ) + 2) ^ (ε / 4) * (|(m : ℝ)| + 2) ^ (ε / 2) * (|t| + 2) ^ ε) := by
          have hm_p : ((|(m : ℝ)| + 2) ^ 2) ^ (ε / 4) = (|(m : ℝ)| + 2) ^ (ε / 2) := by
            rw [← Real.rpow_natCast (|(m : ℝ)| + 2) 2, ← Real.rpow_mul (by positivity)]
            congr 1; push_cast; ring
          have ht_p : ((|t| + 2) ^ 4) ^ (ε / 4) = (|t| + 2) ^ ε := by
            rw [← Real.rpow_natCast (|t| + 2) 4, ← Real.rpow_mul (by positivity)]
            congr 1; push_cast; ring
          rw [hm_p, ht_p]
      _ ≤ K * (((qnorm d : ℝ) + 2) ^ ε * (|(m : ℝ)| + 2) ^ ε * (|t| + 2) ^ ε) := by
          have hd_e : ((qnorm d : ℝ) + 2) ^ (ε / 4) ≤ ((qnorm d : ℝ) + 2) ^ ε :=
            Real.rpow_le_rpow_of_exponent_le hd2_ge1 (by linarith only [hε])
          have hm_e : (|(m : ℝ)| + 2) ^ (ε / 2) ≤ (|(m : ℝ)| + 2) ^ ε :=
            Real.rpow_le_rpow_of_exponent_le hm2_ge1 (by linarith only [hε])
          gcongr
      _ = K * 1 * P := by
          rw [← Real.mul_rpow (by positivity) (by positivity),
            ← Real.mul_rpow (by positivity) (by positivity)]
          dsimp only [P, X]; ring
  have han : ∀ w ∈ Metric.closedBall ((σ : ℂ) + I * t) (rad / P ^ 2), AnalyticAt ℂ (qLFunction χ a m) w := by
    intro w hw
    obtain ⟨hre, _⟩ := OAI.LargePrimeGaps.near_strip_geometry hσ hσ2 hP1 hrad.le hrad1 hradε hw
    exact qLFunction_analyticAt hd hχm (by linarith only [hre, hε1])
  have hh := OAI.LargePrimeGaps.logRiesz_power_bound n hP1 zero_lt_one hc hK hrad hrad1 hKrad
    (by simpa using hσ) han hbound hlow
  have he_eq : ε * ((2 * n + 2 : ℕ) : ℝ) = 1 / 2 := by
    dsimp only [ε]; push_cast; field_simp; ring
  have hpow : P ^ (2 * n + 2) = X ^ (1 / 2 : ℝ) := by
    dsimp only [P]; rw [← Real.rpow_mul_natCast hX0.le, he_eq]
  simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
    zero_mul, one_mul, zero_add] at hh
  change ‖iteratedDeriv n (OAI.LargePrimeGaps.logRiesz (qLFunction χ a m)) ((σ : ℂ) + I * t)‖ ≤
    D * P ^ (2 * n + 2) / (|t| + 2) ^ 2 at hh
  rw [hpow] at hh
  refine hh.trans_eq ?_
  dsimp only [X]
  rw [Real.mul_rpow (by positivity) (by positivity), Real.rpow_neg (by positivity : 0 ≤ |t| + 2)]
  have ht : (|t| + 2) ^ (1 / 2 : ℝ) * (|t| + 2) ^ (3 / 2 : ℝ) = (|t| + 2) ^ 2 := by
    rw [← Real.rpow_add (by positivity), show (1 / 2 : ℝ) + 3 / 2 = 2 by norm_num]
    norm_num
  field_simp
  rw [← ht]

private def qLogRieszVertical {d : ZS3} (χ : QChar d) (a : Bool) (m : ℤ) (σ t : ℝ) : ℂ :=
  OAI.LargePrimeGaps.logRiesz (qLFunction χ a m) ((σ : ℂ) + 2 * Real.pi * t * I)

private lemma qLogRieszVertical_contDiff (hSiegel : QuadraticSiegelProp) {d : ZS3} (hp : IsRep d)
    {χ : QChar d} {a : Bool} {m : ℤ} (hprim : qIsPrimitive χ) (hχm : χ ≠ 1 ∨ a = true ∨ m ≠ 0)
    {σ : ℝ} (hσ : 1 ≤ σ) : ContDiff ℝ ⊤ (qLogRieszVertical χ a m σ) := by
  have h : ∀ t : ℝ, AnalyticAt ℂ (OAI.LargePrimeGaps.logRiesz (qLFunction χ a m))
      ((σ : ℂ) + (2 * Real.pi * I) * (t : ℂ)) := fun t =>
    qLogRiesz_analyticAt hSiegel hp hprim hχm (by simp; exact hσ)
  convert OAI.LargePrimeGaps.vertical_contDiff h using 1
  ext t; dsimp only [qLogRieszVertical]; congr 1; ring

private lemma qLogRieszVertical_iteratedDeriv (hSiegel : QuadraticSiegelProp) {d : ZS3} (hp : IsRep d)
    {χ : QChar d} {a : Bool} {m : ℤ} (hprim : qIsPrimitive χ) (hχm : χ ≠ 1 ∨ a = true ∨ m ≠ 0)
    {σ : ℝ} (hσ : 1 ≤ σ) (n : ℕ) (t : ℝ) :
    iteratedDeriv n (qLogRieszVertical χ a m σ) t =
      ((2 : ℂ) * Real.pi * I) ^ n *
        iteratedDeriv n (OAI.LargePrimeGaps.logRiesz (qLFunction χ a m)) ((σ : ℂ) + 2 * Real.pi * t * I) := by
  have h : ∀ t : ℝ, AnalyticAt ℂ (OAI.LargePrimeGaps.logRiesz (qLFunction χ a m))
      ((σ : ℂ) + (2 * Real.pi * I) * (t : ℂ)) := fun t =>
    qLogRiesz_analyticAt hSiegel hp hprim hχm (by simp; exact hσ)
  have heq : qLogRieszVertical χ a m σ =
      fun t : ℝ => OAI.LargePrimeGaps.logRiesz (qLFunction χ a m) ((σ : ℂ) + (2 * Real.pi * I) * (t : ℂ)) := by
    ext t; dsimp only [qLogRieszVertical]; congr 1; ring
  simpa only [heq, mul_assoc, mul_comm, mul_left_comm] using
    congrFun (OAI.LargePrimeGaps.vertical_iteratedDeriv h n) t

private lemma qLogRieszVertical_bound (hSiegel : QuadraticSiegelProp) (n : ℕ) :
    ∃ D : ℝ, 0 < D ∧ ∀ (d : ZS3), IsRep d → ∀ (χ : QChar d) (a : Bool) (m : ℤ),
      qIsPrimitive χ → (χ ≠ 1 ∨ a = true ∨ m ≠ 0) → ∀ σ t : ℝ, 1 ≤ σ → σ ≤ 2 →
        ‖iteratedDeriv n (qLogRieszVertical χ a m σ) t‖ ≤
          (D * (((qnorm d : ℝ) + 2) * (|(m : ℝ)| + 2)) ^ (1 / 2 : ℝ)) * OAI.LargePrimeGaps.decayMajorant t := by
  obtain ⟨D, hD, hb⟩ := qLogRiesz_bound hSiegel n
  refine ⟨(2 * Real.pi) ^ n * D, by positivity, fun d hp χ a m hprim hχm σ t hσ hσ2 => ?_⟩
  have heq : (σ : ℂ) + 2 * Real.pi * t * I = (σ : ℂ) + I * ((2 * Real.pi * t : ℝ) : ℂ) := by
    push_cast; ring
  rw [qLogRieszVertical_iteratedDeriv hSiegel hp hprim hχm hσ n t, norm_mul, norm_pow, heq]
  have hc : ‖(2 : ℂ) * Real.pi * I‖ = 2 * Real.pi := by simp [abs_of_pos Real.pi_pos]
  rw [hc]
  have ht : (|2 * Real.pi * t| + 2) ^ (-(3 / 2 : ℝ)) ≤ OAI.LargePrimeGaps.decayMajorant t := by
    dsimp only [OAI.LargePrimeGaps.decayMajorant]
    refine Real.rpow_le_rpow_of_nonpos (by positivity) ?_ (by norm_num)
    rw [abs_mul, abs_mul, abs_of_pos Real.pi_pos]
    norm_num
    nlinarith only [abs_nonneg t, Real.pi_gt_three]
  calc (2 * Real.pi) ^ n *
        ‖iteratedDeriv n (OAI.LargePrimeGaps.logRiesz (qLFunction χ a m))
          ((σ : ℂ) + I * ((2 * Real.pi * t : ℝ) : ℂ))‖
      ≤ (2 * Real.pi) ^ n * (D * (((qnorm d : ℝ) + 2) * (|(m : ℝ)| + 2)) ^ (1 / 2 : ℝ) *
          (|2 * Real.pi * t| + 2) ^ (-(3 / 2 : ℝ))) :=
        mul_le_mul_of_nonneg_left (hb d hp χ a m hprim hχm σ (2 * Real.pi * t) hσ hσ2) (by positivity)
    _ ≤ (2 * Real.pi) ^ n * (D * (((qnorm d : ℝ) + 2) * (|(m : ℝ)| + 2)) ^ (1 / 2 : ℝ) *
          OAI.LargePrimeGaps.decayMajorant t) := by gcongr
    _ = ((2 * Real.pi) ^ n * D * (((qnorm d : ℝ) + 2) * (|(m : ℝ)| + 2)) ^ (1 / 2 : ℝ)) *
          OAI.LargePrimeGaps.decayMajorant t := by ring

private lemma qLogRieszVertical_integrable (hSiegel : QuadraticSiegelProp) {d : ZS3} (hp : IsRep d)
    {χ : QChar d} {a : Bool} {m : ℤ} (hprim : qIsPrimitive χ) (hχm : χ ≠ 1 ∨ a = true ∨ m ≠ 0)
    {σ : ℝ} (hσ : 1 ≤ σ) (hσ2 : σ ≤ 2) (n : ℕ) :
    Integrable (iteratedDeriv n (qLogRieszVertical χ a m σ)) := by
  obtain ⟨D, _hD, hb⟩ := qLogRieszVertical_bound hSiegel n
  exact OAI.LargePrimeGaps.integrable_of_decay_bound
    ((qLogRieszVertical_contDiff hSiegel hp hprim hχm hσ).continuous_iteratedDeriv n (by simp))
    (hb d hp χ a m hprim hχm σ · hσ hσ2)

private lemma qLogRiesz_mellinInv_bound (hSiegel : QuadraticSiegelProp) (n : ℕ) :
    ∃ D : ℝ, 0 < D ∧ ∀ (d : ZS3), IsRep d → ∀ (χ : QChar d) (a : Bool) (m : ℤ),
      qIsPrimitive χ → (χ ≠ 1 ∨ a = true ∨ m ≠ 0) → ∀ σ x : ℝ, 1 ≤ σ → σ ≤ 2 → 1 < x →
        ‖mellinInv σ (OAI.LargePrimeGaps.logRiesz (qLFunction χ a m)) (1 / x)‖ ≤
          D * (((qnorm d : ℝ) + 2) * (|(m : ℝ)| + 2)) ^ (1 / 2 : ℝ) * x ^ σ / (Real.log x) ^ n := by
  obtain ⟨D, hD, hb⟩ := qLogRieszVertical_bound hSiegel n
  let J : ℝ := ∫ t, OAI.LargePrimeGaps.decayMajorant t
  refine ⟨D * (|J| + 1), by dsimp only [J]; positivity, fun d hp χ a m hprim hχm σ x hσ hσ2 hx => ?_⟩
  have hx0 : 0 < x := by linarith only [hx]
  have hlog : 0 < Real.log x := Real.log_pos hx
  have hi := qLogRieszVertical_integrable hSiegel hp hprim hχm hσ hσ2
  have hg := qLogRieszVertical_contDiff hSiegel hp hprim hχm hσ
  have hb' : (∫ t, ‖iteratedDeriv n (qLogRieszVertical χ a m σ) t‖) ≤
      D * (((qnorm d : ℝ) + 2) * (|(m : ℝ)| + 2)) ^ (1 / 2 : ℝ) * J :=
    OAI.LargePrimeGaps.integral_norm_le_of_decay_bound
      (hg.continuous_iteratedDeriv n (by simp)) (hb d hp χ a m hprim hχm σ · hσ hσ2)
  have hf := OAI.LargePrimeGaps.fourierInv_decay hg hi n hb' (u := Real.log x)
    (by rwa [abs_of_pos hlog])
  rw [mellinInv_eq_fourierInv σ _ (one_div_pos.2 hx0), norm_smul,
    Complex.norm_cpow_eq_rpow_re_of_pos (one_div_pos.2 hx0)]
  have heq : -(Real.log (1 / x)) = Real.log x := by simp
  rw [heq]
  change (1 / x) ^ (-σ) * ‖𝓕⁻ (qLogRieszVertical χ a m σ) (Real.log x)‖ ≤ _
  rw [one_div, Real.inv_rpow hx0.le, ← Real.rpow_neg hx0.le, neg_neg]
  have hJ : J ≤ |J| + 1 := by linarith only [le_abs_self J]
  have hfac : 0 ≤ D * (((qnorm d : ℝ) + 2) * (|(m : ℝ)| + 2)) ^ (1 / 2 : ℝ) := by positivity
  calc x ^ σ * ‖𝓕⁻ (qLogRieszVertical χ a m σ) (Real.log x)‖
      ≤ x ^ σ * (D * (((qnorm d : ℝ) + 2) * (|(m : ℝ)| + 2)) ^ (1 / 2 : ℝ) * J / |Real.log x| ^ n) :=
        mul_le_mul_of_nonneg_left hf (by positivity)
    _ ≤ x ^ σ * (D * (((qnorm d : ℝ) + 2) * (|(m : ℝ)| + 2)) ^ (1 / 2 : ℝ) * (|J| + 1) / (Real.log x) ^ n) := by
        rw [abs_of_pos hlog]; gcongr
    _ = D * (|J| + 1) * (((qnorm d : ℝ) + 2) * (|(m : ℝ)| + 2)) ^ (1 / 2 : ℝ) * x ^ σ / (Real.log x) ^ n := by ring

private lemma qPrimeRiesz_mellinInv {d : ZS3} (hd : d ≠ 0) (χ : QChar d) (a : Bool) (m : ℤ)
    {σ x : ℝ} (hσ : 1 < σ) (hx : 0 < x) :
    OAI.LargePrimeGaps.rieszSum (qPrimeCoeff χ a m) x =
      mellinInv σ (OAI.LargePrimeGaps.logRiesz (qLFunction χ a m)) (1 / x) := by
  have hf_eq : ∀ t : ℝ,
      LSeries (qPrimeCoeff χ a m) ((σ : ℂ) + t * I) / (((σ : ℂ) + t * I) * (((σ : ℂ) + t * I) + 1)) =
        OAI.LargePrimeGaps.logRiesz (qLFunction χ a m) ((σ : ℂ) + t * I) := by
    intro t
    have hre : (1 : ℝ) < ((σ : ℂ) + t * I).re := by simp [hσ]
    have hev : qLFunction χ a m =ᶠ[𝓝 ((σ : ℂ) + t * I)] LSeries (qDirCoeff χ a m) := by
      filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds
        (show ((σ : ℂ) + t * I) ∈ {z : ℂ | (1 : ℝ) < z.re} from hre)] with z hz
      exact qLFunction_eq_LSeries hd χ a m hz
    dsimp only [OAI.LargePrimeGaps.logRiesz]
    rw [hev.deriv_eq, qLFunction_eq_LSeries hd χ a m hre, LSeries_qPrimeCoeff_eq_neg_logDeriv hd χ a m hre]
  rw [← OAI.LargePrimeGaps.rieszSum_mellinInv hσ.le hx (qPrimeCoeff χ a m)
    (LSeriesSummable_qPrimeCoeff hd χ a m (by simpa using hσ))]
  unfold mellinInv
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  dsimp only
  rw [hf_eq t]

private lemma qPrimeWeighted_error_bound (hSiegel : QuadraticSiegelProp) (ae : ℝ) :
    ∃ D : ℝ, 0 < D ∧ ∀ (d : ZS3), IsRep d → ∀ (χ : QChar d) (a : Bool) (m : ℤ),
      qIsPrimitive χ → (χ ≠ 1 ∨ a = true ∨ m ≠ 0) → ∀ x : ℝ, 1 < x → 1 ≤ Real.log x →
        ‖OAI.LargePrimeGaps.weightedPrefix (qPrimeCoeff χ a m) x‖ ≤
          D * (((qnorm d : ℝ) + 2) * (|(m : ℝ)| + 2)) ^ (1 / 2 : ℝ) * x ^ 2 * (Real.log x) ^ (-ae) := by
  obtain ⟨D, hD, hb⟩ := qLogRiesz_mellinInv_bound hSiegel ⌈ae⌉₊
  refine ⟨D * Real.exp 1, by positivity, fun d hp χ a m hprim hχm x hx hL => ?_⟩
  have hd : d ≠ 0 := hp.ne_zero
  have hx0 : 0 < x := by linarith only [hx]
  have hlog : 0 < Real.log x := Real.log_pos hx
  have hσ : 1 < 1 + 1 / Real.log x := by linarith only [one_div_pos.2 hlog]
  have hσ2 : 1 + 1 / Real.log x ≤ 2 := by
    have : 1 / Real.log x ≤ 1 := (div_le_one hlog).2 hL
    linarith only [this]
  rw [OAI.LargePrimeGaps.weightedPrefix_eq_mul_rieszSum _ hx0,
    qPrimeRiesz_mellinInv hd χ a m hσ hx0, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos hx0]
  calc x * ‖mellinInv (1 + 1 / Real.log x) (OAI.LargePrimeGaps.logRiesz (qLFunction χ a m)) (1 / x)‖
      ≤ x * (D * (((qnorm d : ℝ) + 2) * (|(m : ℝ)| + 2)) ^ (1 / 2 : ℝ) *
          x ^ (1 + 1 / Real.log x) / (Real.log x) ^ ⌈ae⌉₊) :=
        mul_le_mul_of_nonneg_left (hb d hp χ a m hprim hχm _ x hσ.le hσ2 hx) hx0.le
    _ = D * Real.exp 1 * (((qnorm d : ℝ) + 2) * (|(m : ℝ)| + 2)) ^ (1 / 2 : ℝ) * x ^ 2 *
          (Real.log x) ^ (-(⌈ae⌉₊ : ℝ)) := by
        rw [OAI.LargePrimeGaps.rpow_one_add_inv_log hx, Real.rpow_neg hlog.le, Real.rpow_natCast]
        ring
    _ ≤ D * Real.exp 1 * (((qnorm d : ℝ) + 2) * (|(m : ℝ)| + 2)) ^ (1 / 2 : ℝ) * x ^ 2 *
          (Real.log x) ^ (-ae) := by
        have hn : ae ≤ (⌈ae⌉₊ : ℝ) := Nat.le_ceil ae
        gcongr

private lemma sum_qRepBall_qLambda_eq_sum_qPrimeCoeff {d : ZS3} (χ : QChar d) (a : Bool) (m : ℤ) (X : ℕ) :
    ∑ z ∈ qRepBall X, (qLambda z : ℂ) * psiChar χ a m z =
      ∑ n ∈ Finset.Ioc 0 X, qPrimeCoeff χ a m n := by
  have hfib := Finset.sum_fiberwise_of_maps_to (s := qRepBall X) (t := Finset.Ioc 0 X)
    (g := qnorm) (f := fun z => (qLambda z : ℂ) * psiChar χ a m z) fun z hz => by
      rcases mem_qRepBall.mp hz with ⟨hzp, hzn⟩
      exact Finset.mem_Ioc.mpr ⟨(qnorm_pos_iff z).mpr hzp.ne_zero, hzn⟩
  rw [← hfib]
  refine Finset.sum_congr rfl fun n hn => ?_
  unfold qPrimeCoeff
  congr 1; ext z
  simp only [Finset.mem_filter, mem_qRepBall, mem_qRepNormSet]
  have hnX : n ≤ X := (Finset.mem_Ioc.mp hn).2
  exact ⟨fun ⟨⟨hp, _⟩, hgn⟩ => ⟨hp, hgn⟩, fun ⟨hp, hgn⟩ => ⟨⟨hp, hgn ▸ hnX⟩, hgn⟩⟩

/-- **Grössencharakter Siegel-Walfisz Theorem (primitive case)**:
uniformly over all primary `d`, primitive `χ : QChar d`, `m : ℤ` with `(χ, m) ≠ (1, 0)`,
`qnorm d ≤ (log X)^A`, and `|(m : ℝ)| ≤ (log X)^A`. -/
theorem zs3_siegel_walfisz_psi_primitive (hSiegel : QuadraticSiegelProp) (A B : ℝ) (hA : 0 < A)
    (hB : 0 < B) :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 2 ≤ X →
      ∀ (d : ZS3), IsRep d → (qnorm d : ℝ) ≤ (Real.log (X : ℝ)) ^ A →
        ∀ (χ : QChar d) (a : Bool) (m : ℤ), qIsPrimitive χ → (χ ≠ 1 ∨ a = true ∨ m ≠ 0) →
          |(m : ℝ)| ≤ (Real.log (X : ℝ)) ^ A →
          ‖∑ z ∈ qRepBall X, (qLambda z : ℂ) * psiChar χ a m z‖ ≤
            C * (X : ℝ) / (Real.log (X : ℝ)) ^ B := by
  obtain ⟨D, hD, hb⟩ := qPrimeWeighted_error_bound hSiegel (A + 2 * B + 2)
  obtain ⟨Cpsi, hCpsi, hpsi⟩ := zs3_prime_ideal_theorem 1 zero_lt_one
  have hev := (OAI.LargePrimeGaps.eventually_log_rpow_le_rpow (2 * B + 2) zero_lt_one).and
    (eventually_ge_atTop (Real.exp 1))
  rw [Filter.eventually_atTop] at hev
  obtain ⟨X0, hX0⟩ := hev
  let N0 : ℕ := max 3 ⌈X0⌉₊
  let Csmall : ℝ := (1 + Cpsi / Real.log 2) * (Real.log (N0 : ℝ)) ^ B
  let Cbig : ℝ := 45 * D + 8
  refine ⟨max Csmall Cbig, lt_of_lt_of_le (by dsimp only [Cbig]; positivity) (le_max_right _ _), ?_⟩
  intro X hX d hp hd_le χ a m hprim hχm hm_le
  have hd : d ≠ 0 := hp.ne_zero
  have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
  have hlogX_pos : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < X))
  by_cases hsmall : X ≤ N0
  · have htriv : ‖∑ z ∈ qRepBall X, (qLambda z : ℂ) * psiChar χ a m z‖ ≤
        ∑ z ∈ qRepBall X, qLambda z := by
      calc ‖∑ z ∈ qRepBall X, (qLambda z : ℂ) * psiChar χ a m z‖
          ≤ ∑ z ∈ qRepBall X, ‖(qLambda z : ℂ) * psiChar χ a m z‖ := norm_sum_le _ _
        _ ≤ ∑ z ∈ qRepBall X, qLambda z := by
            refine Finset.sum_le_sum fun z _ => ?_
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (qLambda_nonneg z)]
            exact mul_le_of_le_one_right (qLambda_nonneg z) (norm_psiChar_le_one hd χ a m z)
    have hpsiX : ∑ z ∈ qRepBall X, qLambda z ≤ (1 + Cpsi / Real.log 2) * (X : ℝ) := by
      have h1 := (abs_le.1 (hpsi X hX)).2
      rw [Real.rpow_one] at h1
      have hlog2 : Real.log 2 ≤ Real.log (X : ℝ) := Real.log_le_log (by norm_num) (by exact_mod_cast hX)
      have hdiv : Cpsi * (X : ℝ) / Real.log (X : ℝ) ≤ (Cpsi / Real.log 2) * (X : ℝ) := by
        rw [div_mul_eq_mul_div]
        exact div_le_div_of_nonneg_left (by positivity) (Real.log_pos (by norm_num)) hlog2
      linarith only [h1, hdiv]
    have hlog_le : (Real.log (X : ℝ)) ^ B ≤ (Real.log (N0 : ℝ)) ^ B :=
      Real.rpow_le_rpow hlogX_pos.le (Real.log_le_log hXpos (by exact_mod_cast hsmall)) hB.le
    calc ‖∑ z ∈ qRepBall X, (qLambda z : ℂ) * psiChar χ a m z‖
        ≤ (1 + Cpsi / Real.log 2) * (X : ℝ) := htriv.trans hpsiX
      _ = ((1 + Cpsi / Real.log 2) * (Real.log (X : ℝ)) ^ B) * (X : ℝ) / (Real.log (X : ℝ)) ^ B := by
          field_simp [(Real.rpow_pos_of_pos hlogX_pos B).ne']
      _ ≤ Csmall * (X : ℝ) / (Real.log (X : ℝ)) ^ B := by
          refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ hXpos.le) (by positivity)
          dsimp only [Csmall]
          have h1 : 0 < 1 + Cpsi / Real.log 2 := by
            have := Real.log_pos (by norm_num : (1 : ℝ) < 2); positivity
          exact mul_le_mul_of_nonneg_left hlog_le h1.le
      _ ≤ max Csmall Cbig * (X : ℝ) / (Real.log (X : ℝ)) ^ B :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) hXpos.le) (by positivity)
  · push Not at hsmall
    have hX_ge_X0 : X0 ≤ (X : ℝ) := by
      have h1 : (⌈X0⌉₊ : ℝ) ≤ (N0 : ℝ) := by exact_mod_cast le_max_right 3 ⌈X0⌉₊
      have h2 : (N0 : ℝ) < (X : ℝ) := by exact_mod_cast hsmall
      linarith only [Nat.le_ceil X0, h1, h2]
    obtain ⟨hpower, hexp1⟩ := hX0 (X : ℝ) hX_ge_X0
    rw [Real.rpow_one] at hpower
    have hL1 : 1 ≤ Real.log (X : ℝ) := by
      calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
        _ ≤ Real.log (X : ℝ) := Real.log_le_log (Real.exp_pos 1) hexp1
    let x : ℝ := (X : ℝ)
    let L : ℝ := Real.log x
    let K : ℝ := B + 2
    let ae : ℝ := A + 2 * B + 2
    let Q : ℝ := (((qnorm d : ℝ) + 2) * (|(m : ℝ)| + 2)) ^ (1 / 2 : ℝ)
    let h : ℝ := x / L ^ K
    have hx1 : 1 < x := by dsimp only [x]; exact_mod_cast (by omega : 1 < X)
    have hL0 : 0 < L := lt_of_lt_of_le zero_lt_one hL1
    have hKpos : 0 < K := by dsimp only [K]; linarith only [hB]
    have hapos : 0 < ae := by dsimp only [ae]; linarith only [hA, hB]
    have hpK : 0 < L ^ K := Real.rpow_pos_of_pos hL0 K
    have hh0 : 0 < h := div_pos hXpos hpK
    have hK1 : 1 ≤ L ^ K := Real.one_le_rpow hL1 hKpos.le
    have hhx : h ≤ x := div_le_self hXpos.le hK1
    have hKh : L ^ K ≤ x :=
      (Real.rpow_le_rpow_of_exponent_le hL1 (show K ≤ 2 * B + 2 by dsimp only [K]; linarith only [hB])).trans hpower
    have hh1 : 1 ≤ h := (le_div_iff₀ hpK).2 (by simpa using hKh)
    have hy : 1 < x + h := by linarith only [hx1, hh0]
    have hy2 : x + h ≤ 2 * x := by linarith only [hhx]
    have hLy : L ≤ Real.log (x + h) := Real.log_le_log hXpos (by linarith only [hh0])
    have hLy1 : 1 ≤ Real.log (x + h) := hL1.trans hLy
    have hx2 : 2 ≤ x := by dsimp only [x]; exact_mod_cast hX
    have hLy2 : Real.log (x + h) ≤ 2 * L := by
      calc Real.log (x + h) ≤ Real.log (x ^ 2) := Real.log_le_log (by linarith only [hx1, hh0])
            (by nlinarith only [hx2, hy2])
        _ = 2 * L := by rw [Real.log_pow]; dsimp only [L]; norm_num
    have hQ_le : Q ≤ 9 * L ^ A := by
      have hLA : 1 ≤ L ^ A := Real.one_le_rpow hL1 hA.le
      have hd3 : (qnorm d : ℝ) + 2 ≤ 3 * L ^ A := by linarith only [hd_le, hLA]
      have hm3 : |(m : ℝ)| + 2 ≤ 3 * L ^ A := by linarith only [hm_le, hLA]
      have hprod : ((qnorm d : ℝ) + 2) * (|(m : ℝ)| + 2) ≤ (3 * L ^ A) ^ 2 := by
        have h1 := mul_le_mul hd3 hm3 (by positivity) (by positivity)
        linarith only [h1, show (3 * L ^ A) * (3 * L ^ A) = (3 * L ^ A) ^ 2 by ring]
      calc Q ≤ ((3 * L ^ A) ^ 2) ^ (1 / 2 : ℝ) :=
            Real.rpow_le_rpow (by positivity) hprod (by norm_num)
        _ = 3 * L ^ A := by
            rw [← Real.rpow_natCast (3 * L ^ A) 2, ← Real.rpow_mul (by positivity)]
            norm_num
        _ ≤ 9 * L ^ A := by linarith only [hLA]
    have hEx : ‖OAI.LargePrimeGaps.weightedPrefix (qPrimeCoeff χ a m) x‖ ≤ D * Q * x ^ 2 * L ^ (-ae) :=
      hb d hp χ a m hprim hχm x hx1 hL1
    have hEy : ‖OAI.LargePrimeGaps.weightedPrefix (qPrimeCoeff χ a m) (x + h)‖ ≤ 4 * D * Q * x ^ 2 * L ^ (-ae) := by
      calc ‖OAI.LargePrimeGaps.weightedPrefix (qPrimeCoeff χ a m) (x + h)‖
          ≤ D * Q * (x + h) ^ 2 * (Real.log (x + h)) ^ (-ae) := hb d hp χ a m hprim hχm (x + h) hy hLy1
        _ ≤ D * Q * (2 * x) ^ 2 * L ^ (-ae) := by
            refine mul_le_mul ?_ (Real.rpow_le_rpow_of_nonpos hL0 hLy (neg_nonpos.2 hapos.le))
              (by positivity) (by positivity)
            gcongr
        _ = 4 * D * Q * x ^ 2 * L ^ (-ae) := by ring
    have hcoeff : ∀ n ∈ Finset.Ioc ⌊x⌋₊ ⌊x + h⌋₊, ‖qPrimeCoeff χ a m n‖ ≤ 4 * L := by
      intro n hn
      have hn0 : 0 < (n : ℝ) := by
        have := (Finset.mem_Ioc.1 hn).1
        exact_mod_cast (by omega : 0 < n)
      have hnx : (n : ℝ) ≤ x + h := (Nat.le_floor_iff (by linarith only [hXpos, hh0])).1 (Finset.mem_Ioc.1 hn).2
      have h1 := norm_qPrimeCoeff_le hd χ a m n
      have h2 : Real.log (n : ℝ) ≤ 2 * L := (Real.log_le_log hn0 hnx).trans hLy2
      linarith only [h1, h2]
    have hu := OAI.LargePrimeGaps.prefix_unsmoothing hXpos.le hh0 (show 0 ≤ 4 * L by positivity)
      (qPrimeCoeff χ a m) 0 hcoeff
    simp only [zero_mul, sub_zero, norm_zero, zero_div, add_zero, Nat.floor_natCast] at hu
    rw [sum_qRepBall_qLambda_eq_sum_qPrimeCoeff χ a m X]
    have htail : (h + 1) * (4 * L) ≤ 8 * x * L ^ (-B) := by
      have h1 : (h + 1) * (4 * L) ≤ 8 * h * L := by nlinarith only [hh1, hL0]
      have h2 : 8 * h * L = 8 * x * L ^ (-(B + 1)) := by
        dsimp only [h, K]
        rw [div_eq_mul_inv, ← Real.rpow_neg hL0.le]
        calc 8 * (x * L ^ (-(B + 2))) * L = 8 * x * (L ^ (-(B + 2)) * L ^ (1 : ℝ)) := by
              rw [Real.rpow_one]; ring
          _ = 8 * x * L ^ (-(B + 1)) := by rw [← Real.rpow_add hL0]; congr 2; ring
      have h3 : L ^ (-(B + 1)) ≤ L ^ (-B) :=
        Real.rpow_le_rpow_of_exponent_le hL1 (by linarith only)
      calc (h + 1) * (4 * L) ≤ 8 * x * L ^ (-(B + 1)) := h2 ▸ h1
        _ ≤ 8 * x * L ^ (-B) := mul_le_mul_of_nonneg_left h3 (by positivity)
    have herr : (‖OAI.LargePrimeGaps.weightedPrefix (qPrimeCoeff χ a m) (x + h)‖ +
        ‖OAI.LargePrimeGaps.weightedPrefix (qPrimeCoeff χ a m) x‖) / h ≤ 45 * D * x * L ^ (-B) := by
      calc (‖OAI.LargePrimeGaps.weightedPrefix (qPrimeCoeff χ a m) (x + h)‖ +
            ‖OAI.LargePrimeGaps.weightedPrefix (qPrimeCoeff χ a m) x‖) / h
          ≤ (5 * D * Q * x ^ 2 * L ^ (-ae)) / h := by
            refine div_le_div_of_nonneg_right ?_ hh0.le
            linarith only [hEx, hEy]
        _ ≤ (5 * D * (9 * L ^ A) * x ^ 2 * L ^ (-ae)) / h := by gcongr
        _ = 45 * D * x * (L ^ A * L ^ (-ae) * L ^ K) := by
            dsimp only [h]; field_simp [hXpos.ne', hpK.ne']; ring
        _ = 45 * D * x * L ^ (-B) := by
            rw [← Real.rpow_add hL0, ← Real.rpow_add hL0]
            congr 2; dsimp only [ae, K]; ring
    calc ‖∑ n ∈ Finset.Ioc 0 X, qPrimeCoeff χ a m n‖
        ≤ (‖OAI.LargePrimeGaps.weightedPrefix (qPrimeCoeff χ a m) (x + h)‖ +
            ‖OAI.LargePrimeGaps.weightedPrefix (qPrimeCoeff χ a m) x‖) / h + (h + 1) * (4 * L) := hu
      _ ≤ 45 * D * x * L ^ (-B) + 8 * x * L ^ (-B) := (add_le_add herr htail)
      _ = Cbig * x / L ^ B := by
          dsimp only [Cbig]; rw [Real.rpow_neg hL0.le, div_eq_mul_inv]; ring
      _ ≤ max Csmall Cbig * x / L ^ B :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) hXpos.le) (by positivity)

/-! ### Part 4: Reduction from general characters to primitive & principal character -/

/-- Prime-power contribution from elements non-coprime to `d`. -/
lemma sum_qRepBall_qLambda_not_coprime_le {d : ZS3} (hd : d ≠ 0) {X : ℕ} (hX : 2 ≤ X) :
    ∑ z ∈ (qRepBall X).filter (fun z => ¬ IsCoprime z d), qLambda z ≤
      4 * Real.log ((qnorm d : ℝ) + 1) * (Real.log (X : ℝ)) ^ 2 := by
  have hlogX_pos : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < X))
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_ge : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have h := Real.exp_one_lt_d9
    have h2 : Real.exp (1 / 2 : ℝ) ≤ 2 := by
      have hsq : Real.exp (1 / 2 : ℝ) ^ 2 = Real.exp 1 := by rw [← Real.exp_nat_mul]; norm_num
      nlinarith only [h, hsq, Real.exp_pos (1 / 2 : ℝ)]
    have hlog := Real.log_le_log (Real.exp_pos _) h2
    rwa [Real.log_exp] at hlog
  have hcard_pf : ((qPrimeDivisors d).card : ℝ) ≤ Real.log ((qnorm d : ℝ) + 1) / Real.log 2 := by
    have h2pow : (2 : ℕ) ^ (qPrimeDivisors d).card ≤ qnorm d := by
      have h1 : ∏ p ∈ qPrimeDivisors d, 2 ≤ ∏ p ∈ qPrimeDivisors d, qnorm p ^ qVal d p := by
        refine Finset.prod_le_prod fun p hp => ?_
        have h4 := two_le_qnorm_of_prime ((mem_qPrimeDivisors hd).mp hp).2.1
        have hv : 1 ≤ qVal d p :=
          (qVal_pos_iff hd ((mem_qPrimeDivisors hd).mp hp).2.1).mpr ((mem_qPrimeDivisors hd).mp hp).2.2
        calc 2 ≤ qnorm p := by omega
          _ = qnorm p ^ 1 := (pow_one _).symm
          _ ≤ qnorm p ^ qVal d p := Nat.pow_le_pow_right (by omega) hv
      rw [Finset.prod_const, ← qnorm_eq_prod_qPrimeDivisors hd] at h1
      exact h1
    have h2r : (2 : ℝ) ^ (qPrimeDivisors d).card ≤ (qnorm d : ℝ) + 1 := by
      have : (2 : ℝ) ^ (qPrimeDivisors d).card ≤ (qnorm d : ℝ) := by exact_mod_cast h2pow
      linarith only [this]
    have hlog := Real.log_le_log (by positivity) h2r
    rw [Real.log_pow] at hlog
    exact (le_div_iff₀ hlog2_pos).2 hlog
  let K : ℕ := Nat.log 2 X
  let imgSet : Finset ZS3 :=
    (qPrimeDivisors d).biUnion fun p => (Finset.Icc 1 K).image fun k => toRep (p ^ k)
  have hsub : ((qRepBall X).filter (fun z => ¬ IsCoprime z d)).filter (fun z => qLambda z ≠ 0) ⊆
      imgSet := by
    intro z hz
    rcases Finset.mem_filter.1 hz with ⟨hz1, hlam⟩
    rcases Finset.mem_filter.1 hz1 with ⟨hzB, hncop⟩
    rcases mem_qRepBall.1 hzB with ⟨hzp, hzn⟩
    have hex : ∃ (p : ZS3) (k : ℕ), IsRep p ∧ Prime p ∧ 1 ≤ k ∧ Associated (p ^ k) z := by
      by_contra hno; unfold qLambda at hlam; rw [dite_eq_right hno] at hlam; exact hlam rfl
    rcases hex with ⟨p, k, hp1, hp2, hk1, hass⟩
    have hpd : p ∣ d := by
      by_contra hndvd
      have hcop_p : IsCoprime p d := (hp2.coprime_iff_not_dvd).2 hndvd
      have hcop_pow : IsCoprime (p ^ k) d := hcop_p.pow_left
      rcases hass with ⟨u, hu⟩
      have hcop_z : IsCoprime z d := by
        rw [← hu]
        exact hcop_pow.mul_left ⟨↑u⁻¹, 0, by simp⟩
      exact hncop hcop_z
    have hp_d : p ∈ qPrimeDivisors d := (mem_qPrimeDivisors hd).mpr ⟨hp1, hp2, hpd⟩
    have hk_le : k ≤ K := by
      have h4 : 2 ≤ qnorm p := two_le_qnorm_of_prime hp2
      have h2k : 2 ^ k ≤ X := by
        calc 2 ^ k ≤ qnorm p ^ k := Nat.pow_le_pow_left (by omega) k
          _ = qnorm z := by rw [← qnorm_pow, qnorm_eq_of_associated hass]
          _ ≤ X := hzn
      exact Nat.le_log_of_pow_le (by norm_num) h2k
    have hz_eq : toRep (p ^ k) = z :=
      (toRep_eq_iff_associated.mpr hass).trans (toRep_eq_of_isRep hzp)
    exact Finset.mem_biUnion.2 ⟨p, hp_d, Finset.mem_image.2 ⟨k, Finset.mem_Icc.2 ⟨hk1, hk_le⟩, hz_eq⟩⟩
  have hsum_eq : ∑ z ∈ (qRepBall X).filter (fun z => ¬ IsCoprime z d), qLambda z =
      ∑ z ∈ ((qRepBall X).filter (fun z => ¬ IsCoprime z d)).filter (fun z => qLambda z ≠ 0), qLambda z := by
    rw [Finset.sum_filter (p := fun z => qLambda z ≠ 0)]
    refine Finset.sum_congr rfl fun z _ => by by_cases h : qLambda z = 0 <;> simp [h]
  have hK_le : (K : ℝ) ≤ Real.log (X : ℝ) / Real.log 2 := by
    have h2K : (2 : ℝ) ^ K ≤ (X : ℝ) := by
      have := Nat.pow_log_le_self 2 (by omega : X ≠ 0)
      exact_mod_cast this
    have hlog := Real.log_le_log (by positivity) h2K
    rw [Real.log_pow] at hlog
    exact (le_div_iff₀ hlog2_pos).2 hlog
  have hcard_img : (imgSet.card : ℝ) ≤ (Real.log ((qnorm d : ℝ) + 1) / Real.log 2) * (Real.log (X : ℝ) / Real.log 2) := by
    have h1 : imgSet.card ≤ ∑ p ∈ qPrimeDivisors d, ((Finset.Icc 1 K).image fun k => toRep (p ^ k)).card :=
      Finset.card_biUnion_le
    have h2 : ∑ p ∈ qPrimeDivisors d, ((Finset.Icc 1 K).image fun k => toRep (p ^ k)).card ≤
        (qPrimeDivisors d).card * K := by
      calc ∑ p ∈ qPrimeDivisors d, ((Finset.Icc 1 K).image fun k => toRep (p ^ k)).card
          ≤ ∑ _p ∈ qPrimeDivisors d, (Finset.Icc 1 K).card := Finset.sum_le_sum fun _ _ => Finset.card_image_le
        _ = (qPrimeDivisors d).card * K := by simp
    have h12 : (imgSet.card : ℝ) ≤ ((qPrimeDivisors d).card : ℝ) * (K : ℝ) := by
      exact_mod_cast h1.trans h2
    have hlog_d_nn : 0 ≤ Real.log ((qnorm d : ℝ) + 1) :=
      Real.log_nonneg (by linarith only [Nat.cast_nonneg (α := ℝ) (qnorm d)])
    exact h12.trans (mul_le_mul hcard_pf hK_le (Nat.cast_nonneg _) (div_nonneg hlog_d_nn hlog2_pos.le))
  have hterm_le : ∀ z ∈ ((qRepBall X).filter (fun z => ¬ IsCoprime z d)).filter (fun z => qLambda z ≠ 0),
      qLambda z ≤ Real.log (X : ℝ) := by
    intro z hz
    have hzB := (Finset.mem_filter.1 (Finset.mem_filter.1 hz).1).1
    have hzp := (mem_qRepBall.1 hzB).1
    have hzn := (mem_qRepBall.1 hzB).2
    have hgn_pos : (0 : ℝ) < qnorm z := by exact_mod_cast (qnorm_pos_iff z).2 hzp.ne_zero
    exact (qLambda_le_log_qnorm hzp.ne_zero).trans (Real.log_le_log hgn_pos (by exact_mod_cast hzn))
  have hcard_sub : ((((qRepBall X).filter (fun z => ¬ IsCoprime z d)).filter (fun z => qLambda z ≠ 0)).card : ℝ) ≤
      (imgSet.card : ℝ) := by exact_mod_cast Finset.card_le_card hsub
  have hinv2 : (Real.log 2)⁻¹ * (Real.log 2)⁻¹ ≤ 4 := by
    have h1 : (Real.log 2)⁻¹ ≤ 2 := by
      rw [inv_le_comm₀ hlog2_pos (by norm_num)]; linarith only [hlog2_ge]
    have h0 : 0 ≤ (Real.log 2)⁻¹ := inv_nonneg.2 hlog2_pos.le
    nlinarith only [h1, h0]
  calc ∑ z ∈ (qRepBall X).filter (fun z => ¬ IsCoprime z d), qLambda z
      = ∑ z ∈ ((qRepBall X).filter (fun z => ¬ IsCoprime z d)).filter (fun z => qLambda z ≠ 0), qLambda z := hsum_eq
    _ ≤ ∑ _z ∈ ((qRepBall X).filter (fun z => ¬ IsCoprime z d)).filter (fun z => qLambda z ≠ 0), Real.log (X : ℝ) :=
        Finset.sum_le_sum hterm_le
    _ = ((((qRepBall X).filter (fun z => ¬ IsCoprime z d)).filter (fun z => qLambda z ≠ 0)).card : ℝ) * Real.log (X : ℝ) := by
        simp
    _ ≤ (imgSet.card : ℝ) * Real.log (X : ℝ) := mul_le_mul_of_nonneg_right hcard_sub hlogX_pos.le
    _ ≤ ((Real.log ((qnorm d : ℝ) + 1) / Real.log 2) * (Real.log (X : ℝ) / Real.log 2)) * Real.log (X : ℝ) :=
        mul_le_mul_of_nonneg_right hcard_img hlogX_pos.le
    _ = ((Real.log 2)⁻¹ * (Real.log 2)⁻¹) * (Real.log ((qnorm d : ℝ) + 1) * (Real.log (X : ℝ)) ^ 2) := by
        rw [div_eq_mul_inv, div_eq_mul_inv]; ring
    _ ≤ 4 * (Real.log ((qnorm d : ℝ) + 1) * (Real.log (X : ℝ)) ^ 2) := by
        have hnn : 0 ≤ Real.log ((qnorm d : ℝ) + 1) * (Real.log (X : ℝ)) ^ 2 := by
          have : (1 : ℝ) ≤ (qnorm d : ℝ) + 1 := by linarith only [Nat.cast_nonneg (α := ℝ) (qnorm d)]
          have := Real.log_nonneg this
          positivity
        exact mul_le_mul_of_nonneg_right hinv2 hnn
    _ = 4 * Real.log ((qnorm d : ℝ) + 1) * (Real.log (X : ℝ)) ^ 2 := by ring

private lemma not_coprime_error_le_log_saving (A B : ℝ) (hA : 0 < A) (hB : 0 < B) :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 2 ≤ X → ∀ (d : ZS3), d ≠ 0 →
      (qnorm d : ℝ) ≤ (Real.log (X : ℝ)) ^ A →
      4 * Real.log ((qnorm d : ℝ) + 1) * (Real.log (X : ℝ)) ^ 2 ≤
        C * (X : ℝ) / (Real.log (X : ℝ)) ^ B := by
  have hev := (OAI.LargePrimeGaps.eventually_log_rpow_le_rpow (A + B + 3) zero_lt_one).and
    (eventually_ge_atTop (Real.exp 1))
  rw [Filter.eventually_atTop] at hev
  obtain ⟨X0, hX0⟩ := hev
  let N0 : ℕ := max 3 ⌈X0⌉₊
  let Csmall : ℝ := 4 * ((Real.log (N0 : ℝ)) ^ A + 1) * (Real.log (N0 : ℝ)) ^ (B + 2)
  refine ⟨max Csmall 8, lt_of_lt_of_le (by norm_num : (0 : ℝ) < 8) (le_max_right _ _), ?_⟩
  intro X hX d _hd hd_le
  have hXpos : (0 : ℝ) < X := by exact_mod_cast (by omega : 0 < X)
  have hXge2 : (2 : ℝ) ≤ X := by exact_mod_cast hX
  have hlogX_pos : 0 < Real.log (X : ℝ) := Real.log_pos (by linarith only [hXge2])
  have hlog_d : Real.log ((qnorm d : ℝ) + 1) ≤ (Real.log (X : ℝ)) ^ A + 1 := by
    have h1 : Real.log ((qnorm d : ℝ) + 1) ≤ (qnorm d : ℝ) := by
      have := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < (qnorm d : ℝ) + 1)
      linarith only [this]
    linarith only [h1, hd_le]
  by_cases hsmall : X ≤ N0
  · have hlog_le : Real.log (X : ℝ) ≤ Real.log (N0 : ℝ) :=
      Real.log_le_log hXpos (by exact_mod_cast hsmall)
    have hpowA : (Real.log (X : ℝ)) ^ A ≤ (Real.log (N0 : ℝ)) ^ A :=
      Real.rpow_le_rpow hlogX_pos.le hlog_le hA.le
    have hpowB2 : (Real.log (X : ℝ)) ^ (B + 2) ≤ (Real.log (N0 : ℝ)) ^ (B + 2) :=
      Real.rpow_le_rpow hlogX_pos.le hlog_le (by linarith only [hB])
    rw [le_div_iff₀ (Real.rpow_pos_of_pos hlogX_pos B)]
    have hcombine : (Real.log (X : ℝ)) ^ 2 * (Real.log (X : ℝ)) ^ B = (Real.log (X : ℝ)) ^ (B + 2) := by
      rw [← Real.rpow_natCast (Real.log (X : ℝ)) 2, ← Real.rpow_add hlogX_pos]; congr 1; push_cast; ring
    calc 4 * Real.log ((qnorm d : ℝ) + 1) * (Real.log (X : ℝ)) ^ 2 * (Real.log (X : ℝ)) ^ B
        = 4 * Real.log ((qnorm d : ℝ) + 1) * (Real.log (X : ℝ)) ^ (B + 2) := by
          rw [mul_assoc (4 * _), hcombine]
      _ ≤ 4 * ((Real.log (N0 : ℝ)) ^ A + 1) * (Real.log (N0 : ℝ)) ^ (B + 2) := by
          have h1 : Real.log ((qnorm d : ℝ) + 1) ≤ (Real.log (N0 : ℝ)) ^ A + 1 := by linarith only [hlog_d, hpowA]
          have h2 : 0 ≤ Real.log ((qnorm d : ℝ) + 1) :=
            Real.log_nonneg (by linarith only [Nat.cast_nonneg (α := ℝ) (qnorm d)])
          exact mul_le_mul (mul_le_mul_of_nonneg_left h1 (by norm_num)) hpowB2 (by positivity) (by positivity)
      _ = Csmall := rfl
      _ ≤ max Csmall 8 * (X : ℝ) := by
          have h1 : Csmall ≤ max Csmall 8 := le_max_left _ _
          have h2 : (1 : ℝ) ≤ (X : ℝ) := by linarith only [hXge2]
          nlinarith only [h1, h2, show (0 : ℝ) < max Csmall 8 from lt_of_lt_of_le (by norm_num) (le_max_right _ _)]
  · push Not at hsmall
    have hX_ge_X0 : X0 ≤ (X : ℝ) := by
      have h1 : (⌈X0⌉₊ : ℝ) ≤ (N0 : ℝ) := by exact_mod_cast le_max_right 3 ⌈X0⌉₊
      have h2 : (N0 : ℝ) < (X : ℝ) := by exact_mod_cast hsmall
      linarith only [Nat.le_ceil X0, h1, h2]
    obtain ⟨hpow, hexp1⟩ := hX0 (X : ℝ) hX_ge_X0
    rw [Real.rpow_one] at hpow
    have hL1 : 1 ≤ Real.log (X : ℝ) := by
      calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
        _ ≤ Real.log (X : ℝ) := Real.log_le_log (Real.exp_pos 1) hexp1
    have hLA1 : 1 ≤ (Real.log (X : ℝ)) ^ A := Real.one_le_rpow hL1 hA.le
    have hlog_d' : Real.log ((qnorm d : ℝ) + 1) ≤ 2 * (Real.log (X : ℝ)) ^ A := by
      linarith only [hlog_d, hLA1]
    rw [le_div_iff₀ (Real.rpow_pos_of_pos hlogX_pos B)]
    have hcomb : (Real.log (X : ℝ)) ^ A * (Real.log (X : ℝ)) ^ 2 * (Real.log (X : ℝ)) ^ B ≤
        (Real.log (X : ℝ)) ^ (A + B + 3) := by
      rw [← Real.rpow_natCast (Real.log (X : ℝ)) 2, ← Real.rpow_add hlogX_pos, ← Real.rpow_add hlogX_pos]
      exact Real.rpow_le_rpow_of_exponent_le hL1 (by push_cast; linarith only)
    calc 4 * Real.log ((qnorm d : ℝ) + 1) * (Real.log (X : ℝ)) ^ 2 * (Real.log (X : ℝ)) ^ B
        ≤ 4 * (2 * (Real.log (X : ℝ)) ^ A) * (Real.log (X : ℝ)) ^ 2 * (Real.log (X : ℝ)) ^ B := by gcongr
      _ = 8 * ((Real.log (X : ℝ)) ^ A * (Real.log (X : ℝ)) ^ 2 * (Real.log (X : ℝ)) ^ B) := by ring
      _ ≤ 8 * (Real.log (X : ℝ)) ^ (A + B + 3) := mul_le_mul_of_nonneg_left hcomb (by norm_num)
      _ ≤ 8 * (X : ℝ) := mul_le_mul_of_nonneg_left hpow (by norm_num)
      _ ≤ max Csmall 8 * (X : ℝ) := mul_le_mul_of_nonneg_right (le_max_right _ _) hXpos.le

/-- **Grössencharakter Siegel-Walfisz Theorem (all nonprincipal `(χ, m) ≠ (1, 0)`)**:
holds for any nonzero `d`, any `χ : QChar d`, any `m : ℤ` with `χ ≠ 1 ∨ a = true ∨ m ≠ 0`,
`qnorm d ≤ (log X)^A`, and `|(m : ℝ)| ≤ (log X)^A`. -/
theorem zs3_siegel_walfisz_psi (hSiegel : QuadraticSiegelProp) (A B : ℝ) (hA : 0 < A)
    (hB : 0 < B) :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 2 ≤ X →
      ∀ (d : ZS3), d ≠ 0 → (qnorm d : ℝ) ≤ (Real.log (X : ℝ)) ^ A →
        ∀ (χ : QChar d) (a : Bool) (m : ℤ), (χ ≠ 1 ∨ a = true ∨ m ≠ 0) → |(m : ℝ)| ≤ (Real.log (X : ℝ)) ^ A →
          ‖∑ z ∈ qRepBall X, (qLambda z : ℂ) * psiChar χ a m z‖ ≤
            C * (X : ℝ) / (Real.log (X : ℝ)) ^ B := by
  obtain ⟨C1, hC1, hprim_sw⟩ := zs3_siegel_walfisz_psi_primitive hSiegel A B hA hB
  obtain ⟨C2, hC2, herr⟩ := not_coprime_error_le_log_saving A B hA hB
  refine ⟨C1 + 2 * C2, by positivity, fun X hX d hd hd_le χ a m hχm hm_le => ?_⟩
  let c := qConductor hd χ
  have hc_prim : IsRep c := qConductor_isRep hd χ
  have hc_dvd : c ∣ d := qConductor_dvd hd χ
  have hc_le : (qnorm c : ℝ) ≤ (Real.log (X : ℝ)) ^ A :=
    (show (qnorm c : ℝ) ≤ qnorm d by exact_mod_cast qnorm_le_of_dvd hd hc_dvd).trans hd_le
  let χs := qPrimitiveChar hd χ
  have hχs_prim : qIsPrimitive χs := qPrimitiveChar_isPrimitive hd χ
  have hχs_ne : χs ≠ 1 ∨ a = true ∨ m ≠ 0 := by
    rcases hχm with hχ | hm
    · exact Or.inl (qPrimitiveChar_ne_one hd hχ)
    · exact Or.inr hm
  have hdiff : ‖(∑ z ∈ qRepBall X, (qLambda z : ℂ) * psiChar χ a m z) -
      (∑ z ∈ qRepBall X, (qLambda z : ℂ) * psiChar χs a m z)‖ ≤
      2 * ∑ z ∈ (qRepBall X).filter (fun z => ¬ IsCoprime z d), qLambda z := by
    rw [← Finset.sum_sub_distrib]
    calc ‖∑ z ∈ qRepBall X, ((qLambda z : ℂ) * psiChar χ a m z - (qLambda z : ℂ) * psiChar χs a m z)‖
        ≤ ∑ z ∈ qRepBall X, ‖(qLambda z : ℂ) * psiChar χ a m z - (qLambda z : ℂ) * psiChar χs a m z‖ :=
          norm_sum_le _ _
      _ = ∑ z ∈ (qRepBall X).filter (fun z => ¬ IsCoprime z d),
            ‖(qLambda z : ℂ) * psiChar χ a m z - (qLambda z : ℂ) * psiChar χs a m z‖ := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun z hz => ?_
          by_cases hcop : IsCoprime z d
          · rw [ite_eq_right (not_not.2 hcop)]
            have heq : psiChar χ a m z = psiChar χs a m z := by
              conv_lhs => rw [eq_qChangeLevel_qPrimitiveChar hd χ]
              exact psiChar_changeLevel hd hc_dvd χs a m hcop
            rw [heq, sub_self, norm_zero]
          · rw [ite_eq_left hcop]
      _ ≤ ∑ z ∈ (qRepBall X).filter (fun z => ¬ IsCoprime z d), (2 * qLambda z) := by
          refine Finset.sum_le_sum fun z _ => ?_
          rw [← mul_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (qLambda_nonneg z)]
          have hsub : ‖psiChar χ a m z - psiChar χs a m z‖ ≤ 2 := by
            have h1 := norm_psiChar_le_one hd χ a m z
            have h2 := norm_psiChar_le_one (qConductor_ne_zero hd χ) χs a m z
            exact (norm_sub_le _ _).trans (by linarith only [h1, h2])
          linarith only [mul_le_mul_of_nonneg_left hsub (qLambda_nonneg z)]
      _ = 2 * ∑ z ∈ (qRepBall X).filter (fun z => ¬ IsCoprime z d), qLambda z := by
          rw [← Finset.mul_sum]
  have htri := norm_add_le
    ((∑ z ∈ qRepBall X, (qLambda z : ℂ) * psiChar χ a m z) -
      (∑ z ∈ qRepBall X, (qLambda z : ℂ) * psiChar χs a m z))
    (∑ z ∈ qRepBall X, (qLambda z : ℂ) * psiChar χs a m z)
  rw [sub_add_cancel] at htri
  have h1 := hprim_sw X hX c hc_prim hc_le χs a m hχs_prim hχs_ne hm_le
  have h2 := (sum_qRepBall_qLambda_not_coprime_le hd hX).trans (herr X hX d hd hd_le)
  have hlog_nn : 0 ≤ (Real.log (X : ℝ)) ^ B := by
    have : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < X))
    positivity
  calc ‖∑ z ∈ qRepBall X, (qLambda z : ℂ) * psiChar χ a m z‖
      ≤ 2 * (C2 * (X : ℝ) / (Real.log (X : ℝ)) ^ B) + C1 * (X : ℝ) / (Real.log (X : ℝ)) ^ B := by
        linarith only [htri, hdiff, h1, h2]
    _ = (C1 + 2 * C2) * (X : ℝ) / (Real.log (X : ℝ)) ^ B := by ring

/-- **Principal character Siegel-Walfisz Theorem (`χ = 1, m = 0`)**:
for any `A, B > 0`, `∑_{z ∈ qRepBall X, IsCoprime z d} qLambda z = X + O(X / (log X)^B)`. -/
theorem zs3_siegel_walfisz_principal (A B : ℝ) (hA : 0 < A) (hB : 0 < B) :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 2 ≤ X →
      ∀ (d : ZS3), d ≠ 0 → (qnorm d : ℝ) ≤ (Real.log (X : ℝ)) ^ A →
        ‖(∑ z ∈ qRepBall X, (qLambda z : ℂ) * psiChar (1 : QChar d) false 0 z) - (X : ℂ)‖ ≤
          C * (X : ℝ) / (Real.log (X : ℝ)) ^ B := by
  obtain ⟨C1, hC1, hpit⟩ := zs3_prime_ideal_theorem B hB
  obtain ⟨C2, hC2, herr⟩ := not_coprime_error_le_log_saving A B hA hB
  refine ⟨C1 + C2, by positivity, fun X hX d hd hd_le => ?_⟩
  have hsum_real : ∑ z ∈ qRepBall X, (qLambda z : ℂ) * psiChar (1 : QChar d) false 0 z =
      (((∑ z ∈ (qRepBall X).filter (fun z => IsCoprime z d), qLambda z : ℝ) : ℂ)) := by
    rw [Complex.ofReal_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun z hz => ?_
    rw [psiChar_one_false_zero hd (mem_qRepBall.mp hz).1.ne_zero]
    split_ifs <;> simp
  rw [hsum_real, ← Complex.ofReal_natCast, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  have hsplit := Finset.sum_filter_add_sum_filter_not (qRepBall X) (fun z => IsCoprime z d) qLambda
  have hsub : (∑ z ∈ (qRepBall X).filter (fun z => IsCoprime z d), qLambda z) - (X : ℝ) =
      ((∑ z ∈ qRepBall X, qLambda z) - (X : ℝ)) -
        ∑ z ∈ (qRepBall X).filter (fun z => ¬ IsCoprime z d), qLambda z := by
    linarith only [hsplit]
  rw [hsub]
  have h1 := hpit X hX
  have h2 := (sum_qRepBall_qLambda_not_coprime_le hd hX).trans (herr X hX d hd hd_le)
  have hnn : 0 ≤ ∑ z ∈ (qRepBall X).filter (fun z => ¬ IsCoprime z d), qLambda z :=
    Finset.sum_nonneg fun z _ => qLambda_nonneg z
  calc |((∑ z ∈ qRepBall X, qLambda z) - (X : ℝ)) -
          ∑ z ∈ (qRepBall X).filter (fun z => ¬ IsCoprime z d), qLambda z|
      ≤ |(∑ z ∈ qRepBall X, qLambda z) - (X : ℝ)| +
          |∑ z ∈ (qRepBall X).filter (fun z => ¬ IsCoprime z d), qLambda z| := abs_sub _ _
    _ = |(∑ z ∈ qRepBall X, qLambda z) - (X : ℝ)| +
          ∑ z ∈ (qRepBall X).filter (fun z => ¬ IsCoprime z d), qLambda z := by rw [abs_of_nonneg hnn]
    _ ≤ C1 * (X : ℝ) / (Real.log (X : ℝ)) ^ B + C2 * (X : ℝ) / (Real.log (X : ℝ)) ^ B :=
        (add_le_add h1 h2)
    _ = (C1 + C2) * (X : ℝ) / (Real.log (X : ℝ)) ^ B := by ring

/-! ### Part 5: Projection to totally positive generators (`qPrimaryBall`) -/

/-- The indicator of `IsPrimary` on `IsRep` elements is `(1 + sgnN) / 2`. -/
lemma sum_qPrimaryBall_eq_half_sum_qRepBall (X : ℕ) (f : ZS3 → ℂ) :
    ∑ z ∈ qPrimaryBall X, f z =
      (1 / 2 : ℂ) * ∑ z ∈ qRepBall X, (1 + ((sgnN z : ℤ) : ℂ)) * f z := by
  unfold qPrimaryBall
  rw [Finset.sum_filter, Finset.mul_sum]
  refine Finset.sum_congr rfl fun z hz => ?_
  have hrep : IsRep z := (mem_qRepBall.mp hz).1
  by_cases hp : IsPrimary z
  · rw [ite_eq_left hp, hp.sgnN_eq_one]; push_cast; ring
  · rw [ite_eq_right hp]
    have hs : sgnN z = -1 := by
      rcases sgnN_eq_one_or_neg_one hrep.ne_zero with h | h
      · exact (hp (hrep.isPrimary_iff_sgnN.mpr h)).elim
      · exact h
    rw [hs]; push_cast; ring

private lemma sum_qPrimaryBall_qLambda_psi_eq {d : ZS3} (χ : QChar d) (m : ℤ) (X : ℕ) :
    ∑ z ∈ qPrimaryBall X, (qLambda z : ℂ) * psiChar χ false m z =
      (1 / 2 : ℂ) * ((∑ z ∈ qRepBall X, (qLambda z : ℂ) * psiChar χ false m z) +
        ∑ z ∈ qRepBall X, (qLambda z : ℂ) * psiChar χ true m z) := by
  rw [sum_qPrimaryBall_eq_half_sum_qRepBall, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [psiChar_true]; ring

/-- **Siegel-Walfisz for totally positive generators, nontrivial `(χ, m)`**: the sum over
`qPrimaryBall X` of `qLambda z * psiChar χ false m z` is small. -/
theorem zs3_siegel_walfisz_psi_tp (hSiegel : QuadraticSiegelProp) (A B : ℝ) (hA : 0 < A)
    (hB : 0 < B) :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 2 ≤ X →
      ∀ (d : ZS3), d ≠ 0 → (qnorm d : ℝ) ≤ (Real.log (X : ℝ)) ^ A →
        ∀ (χ : QChar d) (m : ℤ), (χ ≠ 1 ∨ m ≠ 0) → |(m : ℝ)| ≤ (Real.log (X : ℝ)) ^ A →
          ‖∑ z ∈ qPrimaryBall X, (qLambda z : ℂ) * psiChar χ false m z‖ ≤
            C * (X : ℝ) / (Real.log (X : ℝ)) ^ B := by
  obtain ⟨C, hC, hsw⟩ := zs3_siegel_walfisz_psi hSiegel A B hA hB
  refine ⟨C, hC, fun X hX d hd hd_le χ m hχm hm_le => ?_⟩
  have hne : χ ≠ 1 ∨ false = true ∨ m ≠ 0 := by
    rcases hχm with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inr h)
  have h1 := hsw X hX d hd hd_le χ false m hne hm_le
  have h2 := hsw X hX d hd hd_le χ true m (Or.inr (Or.inl rfl)) hm_le
  have hhalf : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
  rw [sum_qPrimaryBall_qLambda_psi_eq, norm_mul, hhalf]
  have htri := norm_add_le (∑ z ∈ qRepBall X, (qLambda z : ℂ) * psiChar χ false m z)
    (∑ z ∈ qRepBall X, (qLambda z : ℂ) * psiChar χ true m z)
  linarith only [htri, h1, h2]

/-- **Principal Siegel-Walfisz for totally positive generators**: main term `X / 2`. -/
theorem zs3_siegel_walfisz_principal_tp (hSiegel : QuadraticSiegelProp) (A B : ℝ) (hA : 0 < A)
    (hB : 0 < B) :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 2 ≤ X →
      ∀ (d : ZS3), d ≠ 0 → (qnorm d : ℝ) ≤ (Real.log (X : ℝ)) ^ A →
        ‖(∑ z ∈ qPrimaryBall X, (qLambda z : ℂ) * psiChar (1 : QChar d) false 0 z) -
            ((X : ℂ) / 2)‖ ≤ C * (X : ℝ) / (Real.log (X : ℝ)) ^ B := by
  obtain ⟨C1, hC1, hpr⟩ := zs3_siegel_walfisz_principal A B hA hB
  obtain ⟨C2, hC2, hsw⟩ := zs3_siegel_walfisz_psi hSiegel A B hA hB
  refine ⟨C1 + C2, by positivity, fun X hX d hd hd_le => ?_⟩
  have h1 := hpr X hX d hd hd_le
  have hm0 : |((0 : ℤ) : ℝ)| ≤ (Real.log (X : ℝ)) ^ A := by
    rw [Int.cast_zero, abs_zero]
    exact Real.rpow_nonneg (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ X))) A
  have h2 := hsw X hX d hd hd_le (1 : QChar d) true 0 (Or.inr (Or.inl rfl)) hm0
  have hhalf : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
  have heq : (1 / 2 : ℂ) * ((∑ z ∈ qRepBall X, (qLambda z : ℂ) * psiChar (1 : QChar d) false 0 z) +
        ∑ z ∈ qRepBall X, (qLambda z : ℂ) * psiChar (1 : QChar d) true 0 z) - (X : ℂ) / 2 =
      (1 / 2 : ℂ) * (((∑ z ∈ qRepBall X, (qLambda z : ℂ) * psiChar (1 : QChar d) false 0 z) -
        (X : ℂ)) + ∑ z ∈ qRepBall X, (qLambda z : ℂ) * psiChar (1 : QChar d) true 0 z) := by
    ring
  rw [sum_qPrimaryBall_qLambda_psi_eq, heq, norm_mul, hhalf]
  have htri := norm_add_le
    ((∑ z ∈ qRepBall X, (qLambda z : ℂ) * psiChar (1 : QChar d) false 0 z) - (X : ℂ))
    (∑ z ∈ qRepBall X, (qLambda z : ℂ) * psiChar (1 : QChar d) true 0 z)
  have hsplit : (C1 + C2) * (X : ℝ) / (Real.log (X : ℝ)) ^ B =
      C1 * (X : ℝ) / (Real.log (X : ℝ)) ^ B + C2 * (X : ℝ) / (Real.log (X : ℝ)) ^ B := by ring
  have hnn : 0 ≤ C1 * (X : ℝ) / (Real.log (X : ℝ)) ^ B + C2 * (X : ℝ) / (Real.log (X : ℝ)) ^ B :=
    (norm_nonneg _).trans (htri.trans (add_le_add h1 h2))
  rw [hsplit]
  linarith only [htri, h1, h2, hnn]

/-- Chebyshev-type upper bound for the totally positive prime-power sum. -/
lemma sum_qPrimaryBall_qLambda_le_linear :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 2 ≤ X → ∑ y ∈ qPrimaryBall X, qLambda y ≤ C * (X : ℝ) := by
  obtain ⟨Cpsi, hCpsi, hpsi⟩ := zs3_prime_ideal_theorem 1 zero_lt_one
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨1 + Cpsi / Real.log 2, by positivity, fun X hX => ?_⟩
  refine (sum_qPrimaryBall_qLambda_le_sum_qRepBall X).trans ?_
  have h1 := (abs_le.1 (hpsi X hX)).2
  rw [Real.rpow_one] at h1
  have hlogle : Real.log 2 ≤ Real.log (X : ℝ) :=
    Real.log_le_log (by norm_num) (by exact_mod_cast hX)
  have hdiv : Cpsi * (X : ℝ) / Real.log (X : ℝ) ≤ (Cpsi / Real.log 2) * (X : ℝ) := by
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_left (by positivity) hlog2 hlogle
  linarith only [h1, hdiv]

end

end ZS3Mitsui
