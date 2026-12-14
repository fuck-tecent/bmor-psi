import Mathlib
import Conjectures.Goldbach.CosetLograngeAp
import Conjectures.Goldbach.AntZsqrt3RademacherMitsuiTernary.ZS3Arithmetic
import Conjectures.Goldbach.AntZsqrt3RademacherMitsuiTernary.ZS3Lattice
import Conjectures.Goldbach.AntZsqrt3RademacherMitsuiTernary.ZS3Characters
import Conjectures.Goldbach.AntZsqrt3RademacherMitsuiTernary.ZS3CharSums
import Conjectures.Goldbach.AntZsqrt3RademacherMitsuiTernary.ZS3HeckeL1a
import Conjectures.Goldbach.AntZsqrt3RademacherMitsuiTernary.ZS3HeckeL1b
import Conjectures.Goldbach.AntZsqrt3RademacherMitsuiTernary.ZS3HeckeL2
import Conjectures.Goldbach.AntZsqrt3RademacherMitsuiTernary.ZS3Siegel1a
import Conjectures.Goldbach.AntQgold5RademacherMitsuiObstructionFreeTernary.QGold5Siegel1

/-!
# ZS3Siegel1b: divergence of `∑ 1 / N(p)` and `L(1, χ) ≠ 0` for real `χ ≠ 1` (Landau)

Port of Section 2 of the template file QGold5Siegel1 (HECKE_DESIGN 3.5, second half). Namespace
`ZS3Mitsui`. Depends on Mathlib, CosetLograngeAp, ZS3Arithmetic, ZS3Lattice, ZS3Characters,
ZS3CharSums, ZS3HeckeL1a, ZS3HeckeL1b, ZS3HeckeL2, ZS3Siegel1a and the template module
QGold5Siegel1 (only for the field free `QGold5Mitsui.signedTaylorCoeff_exp_ge`).

## PUBLIC DECLARATIONS (exact statements)

Blueprint statements (names and statements exactly as in HECKE_DESIGN 3.5; NO deviation):

* `zs3_primes_inv_sum_unbounded (B : ℝ) :
    ∃ L : ℕ, 2 ≤ L ∧ B ≤ ∑ p ∈ qRepPrimes L, (1 : ℝ) / (qnorm p : ℝ)`
* `qLFunction_ne_zero_at_one_of_quadratic {d : ZS3} (hd : d ≠ 0)
    {χ : QChar d} (hχ : χ ≠ 1) (heps : qCharEval χ eta = 1) (hχ2 : χ ^ 2 = 1) (a : Bool) :
    qLFunction χ a 0 1 ≠ 0`

[EXTRA] helper declarations (not in the blueprint; shared with ZS3Siegel2):

* `psiChar_one_modOne {z : ZS3} (hz : z ≠ 0) : psiChar (1 : QChar 1) false 0 z = 1`
* `one_add_psiChar_re_nonneg {d : ZS3} (hd : d ≠ 0) {χ : QChar d}
    (heps : qCharEval χ eta = 1) (hχ2 : χ ^ 2 = 1) (a : Bool) (z : ZS3) :
    0 ≤ (1 + psiChar χ a 0 z).re ∧ (1 + psiChar χ a 0 z).im = 0`
* `qLambdaWeighted_div_log_nonneg {c : ZS3 → ℂ}
    (hc : ∀ z : ZS3, IsRep z → 0 ≤ (c z).re ∧ (c z).im = 0) (n : ℕ) :
    0 ≤ ((∑ z ∈ qRepNormSet n, (qLambda z : ℂ) * c z) / (Real.log (n : ℝ) : ℂ)).re ∧
      ((∑ z ∈ qRepNormSet n, (qLambda z : ℂ) * c z) / (Real.log (n : ℝ) : ℂ)).im = 0`
* `qLogCoeff_one_add_eq {d : ZS3} (χ : QChar d) (a : Bool) (n : ℕ) :
    qLogCoeff (1 : QChar 1) false 0 n + qLogCoeff χ a 0 n =
      if n ≤ 1 then 0 else
        (∑ z ∈ qRepNormSet n, (qLambda z : ℂ) * (1 + psiChar χ a 0 z)) / (Real.log (n : ℝ) : ℂ)`
* `qLogCoeff_one_add_nonneg {d : ZS3} (hd : d ≠ 0) {χ : QChar d}
    (heps : qCharEval χ eta = 1) (hχ2 : χ ^ 2 = 1) (a : Bool) (n : ℕ) :
    0 ≤ (qLogCoeff (1 : QChar 1) false 0 n + qLogCoeff χ a 0 n).re ∧
      (qLogCoeff (1 : QChar 1) false 0 n + qLogCoeff χ a 0 n).im = 0`
* `abscissa_qLogCoeff_one_add_lt_two {d : ZS3} (hd : d ≠ 0) (χ : QChar d) (a : Bool) :
    LSeries.abscissaOfAbsConv
      (fun n => qLogCoeff (1 : QChar 1) false 0 n + qLogCoeff χ a 0 n) < (2 : ℝ)`
* `qZeta_mul_qLFunction_eq_exp {d : ZS3} (hd : d ≠ 0) (χ : QChar d) (a : Bool) {s : ℂ}
    (hs : 1 < s.re) :
    qZeta s * qLFunction χ a 0 s =
      Complex.exp (LSeries (fun n => qLogCoeff (1 : QChar 1) false 0 n + qLogCoeff χ a 0 n) s)`

## DIFFERENCES FROM THE TEMPLATE (QGold5Siegel1 Section 2)

* `signedTaylorCoeff_exp_ge` is NOT redeclared: it is used as
  `QGold5Mitsui.signedTaylorCoeff_exp_ge` from the template module. The private generic
  helpers `finite_sum_le_signedTaylorCoeff_LSeries`, `tendsto_sum_finset` are copied.
* `zs3_primes_inv_sum_unbounded`: sums over `qRepPrimes` (all prime ideals); the prime powers
  are counted with `card_qRepBall_le_linear` (`240 * X`, template `60 * X`), so the inline
  numerals `60, 120, 1920` became `240, 480, 7680`; only `2 ≤ qnorm p` is used for primes
  (`two_le_qnorm_of_prime`; primes of norm `2` and `3` exist). The shell constants `17 / 16`,
  `7 / 8` are unchanged (the prime ideal theorem has main term `X`).
* The log coefficient sequence is `b n = qLogCoeff (1 : QChar 1) false 0 n + qLogCoeff χ a 0 n`;
  its non-negativity comes from `‖psiChar χ a 0 z‖ ≤ 1` and the reality of `psiChar χ a 0 z`
  (`psiChar_im_zero_of_quadratic`), in place of the template's three-valued case split on
  `qCharEval χ z`. The coefficient at `n = N(p)^2` uses
  `psiChar χ a 0 (toRep (p ^ 2)) = (psiChar χ a 0 p) ^ 2` (`psiChar_toRep_mul`).
* `qLFunction_ne_zero_at_one_of_quadratic` has the extra explicit argument `(a : Bool)` (last),
  `P = chi12.LFunction * Lext` with `Lext` from `exists_qLFunction_analytic_pos_re … a`.
  The hypothesis is still `χ ≠ 1`: the genus character `(1 : QChar 1, true, 0)` is handled in
  ZS3Kappa / ZS3Siegel2.
-/

namespace ZS3Mitsui

open Complex Real Filter Topology Set Finset MeasureTheory
open scoped BigOperators

noncomputable section

/-!
### Divergence of `∑ 1 / qnorm p`
-/

/-- Unboundedness of `∑_{p ∈ qRepPrimes L} 1 / qnorm p`, deduced from `zs3_prime_ideal_theorem`. -/
lemma zs3_primes_inv_sum_unbounded (B : ℝ) :
    ∃ L : ℕ, 2 ≤ L ∧ B ≤ ∑ p ∈ qRepPrimes L, (1 : ℝ) / (qnorm p : ℝ) := by
  obtain ⟨C, hC_pos, hPIT⟩ := zs3_prime_ideal_theorem 2 (by norm_num)
  have hpow_le : ∀ X : ℕ, 2 ≤ X →
      (∑ x ∈ qRepBall X, qLambda x) - (∑ p ∈ qRepPrimes X, Real.log (qnorm p : ℝ)) ≤
        480 * Real.sqrt (X : ℝ) * (Real.log (X : ℝ) + 1) ^ 2 := by
    intro X hX
    have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
    have hlogX_pos : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < X))
    have hsub : qRepPrimes X ⊆ qRepBall X := fun p hp =>
      mem_qRepBall.mpr ⟨(mem_qRepPrimes.mp hp).1, (mem_qRepPrimes.mp hp).2.2⟩
    have hprim_eq : ∑ p ∈ qRepPrimes X, Real.log (qnorm p : ℝ) =
        ∑ p ∈ qRepPrimes X, qLambda p :=
      Finset.sum_congr rfl fun p hp => (qLambda_prime (mem_qRepPrimes.mp hp).2.1).symm
    rw [hprim_eq, ← Finset.sum_sdiff hsub, add_sub_cancel_right]
    let S := (qRepBall X \ qRepPrimes X).filter (fun z => qLambda z ≠ 0)
    have hsumS : ∑ x ∈ qRepBall X \ qRepPrimes X, qLambda x = ∑ x ∈ S, qLambda x := by
      dsimp [S]; rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun z _ => by by_cases h : qLambda z = 0 <;> simp [h]
    rw [hsumS]
    let R : ℕ := ⌊Real.sqrt (X : ℝ)⌋₊
    let K : ℕ := Nat.log 2 X + 1
    let img : Finset ZS3 :=
      (qRepBall R).biUnion fun p => (Finset.Icc 2 K).image fun k => toRep (p ^ k)
    have hS_sub : S ⊆ img := by
      intro z hz
      rcases Finset.mem_filter.mp hz with ⟨hz_diff, hlam⟩
      rcases Finset.mem_sdiff.mp hz_diff with ⟨hzB, hz_notp⟩
      rcases mem_qRepBall.mp hzB with ⟨hzp, hzn⟩
      have hex : ∃ (p : ZS3) (k : ℕ), IsRep p ∧ Prime p ∧ 1 ≤ k ∧ Associated (p ^ k) z := by
        by_contra hno; unfold qLambda at hlam; rw [dite_eq_right hno] at hlam; exact hlam rfl
      rcases hex with ⟨p, k, hp1, hp2, hk1, hass⟩
      have hk2 : 2 ≤ k := by
        by_contra hlt
        have hk_eq : k = 1 := by omega
        subst hk_eq; rw [pow_one] at hass
        have hz_prime : Prime z := hass.prime_iff.mp hp2
        exact hz_notp (mem_qRepPrimes.mpr ⟨hzp, hz_prime, hzn⟩)
      have hgn_pow : qnorm p ^ k = qnorm z := by rw [← qnorm_pow, qnorm_eq_of_associated hass]
      have h4 : 2 ≤ qnorm p := two_le_qnorm_of_prime hp2
      have hpn_le_R : qnorm p ≤ R := by
        have hsq : qnorm p ^ 2 ≤ X := by
          calc qnorm p ^ 2 ≤ qnorm p ^ k := Nat.pow_le_pow_right (by omega) hk2
            _ = qnorm z := hgn_pow
            _ ≤ X := hzn
        have hsqR : (qnorm p : ℝ) ^ 2 ≤ (X : ℝ) := by exact_mod_cast hsq
        have hle_sqrt : (qnorm p : ℝ) ≤ Real.sqrt (X : ℝ) := by
          rw [Real.le_sqrt (Nat.cast_nonneg _) hXpos.le]; exact hsqR
        exact Nat.le_floor hle_sqrt
      have hk_le_K : k ≤ K := by
        have h2k : 2 ^ k ≤ X := by
          calc 2 ^ k ≤ qnorm p ^ k := Nat.pow_le_pow_left (by omega) k
            _ = qnorm z := hgn_pow
            _ ≤ X := hzn
        have := Nat.le_log_of_pow_le (by norm_num) h2k
        dsimp [K]; omega
      have hz_eq : toRep (p ^ k) = z :=
        (toRep_eq_iff_associated.mpr hass).trans (toRep_eq_of_isRep hzp)
      exact Finset.mem_biUnion.mpr ⟨p, mem_qRepBall.mpr ⟨hp1, hpn_le_R⟩,
        Finset.mem_image.mpr ⟨k, Finset.mem_Icc.mpr ⟨hk2, hk_le_K⟩, hz_eq⟩⟩
    have hcard_img : (img.card : ℝ) ≤ 240 * Real.sqrt (X : ℝ) * (2 * Real.log (X : ℝ) + 1) := by
      have h1 : img.card ≤ (qRepBall R).card * K := by
        calc img.card ≤ ∑ p ∈ qRepBall R, ((Finset.Icc 2 K).image fun k => toRep (p ^ k)).card :=
              Finset.card_biUnion_le
          _ ≤ ∑ _p ∈ qRepBall R, (Finset.Icc 2 K).card := Finset.sum_le_sum fun _ _ => Finset.card_image_le
          _ ≤ ∑ _p ∈ qRepBall R, K := Finset.sum_le_sum fun _ _ => by simp
          _ = (qRepBall R).card * K := by simp
      have hcard_R : ((qRepBall R).card : ℝ) ≤ 240 * Real.sqrt (X : ℝ) := by
        by_cases hR0 : R = 0
        · rw [hR0, qRepBall_zero]; simp
        · calc ((qRepBall R).card : ℝ) ≤ 240 * (R : ℝ) := card_qRepBall_le_linear (Nat.pos_of_ne_zero hR0)
            _ ≤ 240 * Real.sqrt (X : ℝ) := mul_le_mul_of_nonneg_left (Nat.floor_le (Real.sqrt_nonneg _)) (by norm_num)
      have hK_le : (K : ℝ) ≤ 2 * Real.log (X : ℝ) + 1 := by
        dsimp [K]; push_cast
        have h2log : (2 : ℝ) ^ Nat.log 2 X ≤ (X : ℝ) := by exact_mod_cast Nat.pow_log_le_self 2 (by omega)
        have hlog := Real.log_le_log (by positivity) h2log
        rw [Real.log_pow] at hlog
        have hlog2_ge : (1 / 2 : ℝ) ≤ Real.log 2 := by
          have h := Real.exp_one_lt_d9
          have h2 : Real.exp (1 / 2 : ℝ) ≤ 2 := by
            have hsq : Real.exp (1 / 2 : ℝ) ^ 2 = Real.exp 1 := by rw [← Real.exp_nat_mul]; norm_num
            nlinarith only [h, hsq, Real.exp_pos (1 / 2 : ℝ)]
          have hl := Real.log_le_log (Real.exp_pos _) h2
          rwa [Real.log_exp] at hl
        nlinarith only [hlog, hlog2_ge, Nat.cast_nonneg (α := ℝ) (Nat.log 2 X)]
      have h1r : (img.card : ℝ) ≤ ((qRepBall R).card : ℝ) * (K : ℝ) := by exact_mod_cast h1
      exact h1r.trans (mul_le_mul hcard_R hK_le (Nat.cast_nonneg _) (by positivity))
    calc ∑ x ∈ S, qLambda x
        ≤ ∑ _x ∈ S, Real.log (X : ℝ) := by
          refine Finset.sum_le_sum fun z hz => ?_
          have hzB := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hz).1).1
          rcases mem_qRepBall.mp hzB with ⟨hzp, hzn⟩
          have hgn_pos : (0 : ℝ) < (qnorm z : ℝ) := by exact_mod_cast (qnorm_pos_iff z).mpr hzp.ne_zero
          exact (qLambda_le_log_qnorm hzp.ne_zero).trans (Real.log_le_log hgn_pos (by exact_mod_cast hzn))
      _ = (S.card : ℝ) * Real.log (X : ℝ) := by simp
      _ ≤ (img.card : ℝ) * Real.log (X : ℝ) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_le_card hS_sub) hlogX_pos.le
      _ ≤ (240 * Real.sqrt (X : ℝ) * (2 * Real.log (X : ℝ) + 1)) * Real.log (X : ℝ) :=
          mul_le_mul_of_nonneg_right hcard_img hlogX_pos.le
      _ ≤ 480 * Real.sqrt (X : ℝ) * (Real.log (X : ℝ) + 1) ^ 2 := by
          have hnn : 0 ≤ Real.sqrt (X : ℝ) := Real.sqrt_nonneg _
          nlinarith only [hnn, hlogX_pos]
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hev_log : ∀ᶠ x : ℝ in atTop,
      (Real.log x + 1) ^ 2 ≤ x ^ (1 / 4 : ℝ) ∧ C / (Real.log x) ^ 2 ≤ 1 / 16 ∧ 480 ≤ (1 / 16 : ℝ) * x ^ (1 / 4 : ℝ) := by
    have h2 : ∀ᶠ x : ℝ in atTop, C / (Real.log x) ^ 2 ≤ 1 / 16 := by
      filter_upwards [eventually_gt_atTop (Real.exp (Real.sqrt (16 * C) + 1))] with x hx
      have hlog : Real.sqrt (16 * C) + 1 < Real.log x := by
        have := Real.log_lt_log (Real.exp_pos _) hx; rwa [Real.log_exp] at this
      have hlog_pos : 0 < Real.log x := by linarith only [hlog, Real.sqrt_nonneg (16 * C)]
      have hsq : 16 * C ≤ (Real.log x) ^ 2 := by
        have h1 : Real.sqrt (16 * C) ^ 2 = 16 * C := Real.sq_sqrt (by positivity)
        have h2 : 0 ≤ Real.sqrt (16 * C) := Real.sqrt_nonneg _
        nlinarith only [h1, h2, hlog]
      rw [div_le_iff₀ (by positivity)]
      linarith only [hsq]
    have h3 : ∀ᶠ x : ℝ in atTop, 480 ≤ (1 / 16 : ℝ) * x ^ (1 / 4 : ℝ) := by
      filter_upwards [eventually_ge_atTop ((7680 : ℝ) ^ 4)] with x hx
      have h1 : (7680 : ℝ) ≤ x ^ (1 / 4 : ℝ) := by
        have := Real.rpow_le_rpow (by positivity) hx (by norm_num : (0 : ℝ) ≤ 1 / 4)
        rw [← Real.rpow_natCast (7680 : ℝ) 4, ← Real.rpow_mul (by norm_num)] at this
        norm_num at this; exact this
      linarith only [h1]
    filter_upwards [OAI.LargePrimeGaps.eventually_log_rpow_le_rpow 3 (by norm_num : (0 : ℝ) < 1 / 4),
      eventually_ge_atTop (Real.exp 3), h2, h3] with x hx1 hx2 hx3 hx4
    have hlog3 : 3 ≤ Real.log x := by
      have := Real.log_le_log (Real.exp_pos 3) hx2; rwa [Real.log_exp] at this
    have hsq3 : (Real.log x + 1) ^ 2 ≤ (Real.log x) ^ 3 := by
      nlinarith only [hlog3]
    refine ⟨hsq3.trans (by simpa [Real.rpow_natCast] using hx1), hx3, hx4⟩
  rw [Filter.eventually_atTop] at hev_log
  obtain ⟨X₀, hX₀⟩ := hev_log
  let J₀ : ℕ := max 4 (Nat.log 2 (⌈max X₀ 2⌉₊ + 1) + 2)
  have hshell : ∀ j : ℕ, J₀ ≤ j →
      (1 / (4 * Real.log 2)) * (1 / ((j + 1 : ℕ) : ℝ)) ≤
        ∑ p ∈ qRepPrimes (2 ^ (j + 1)) \ qRepPrimes (2 ^ j), (1 : ℝ) / (qnorm p : ℝ) := by
    intro j hj
    have hj4 : 4 ≤ j := le_trans (le_max_left _ _) hj
    have h2j_ge2 : 2 ≤ 2 ^ j := by
      have : 2 ^ 1 ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    have h2j1_ge2 : 2 ≤ 2 ^ (j + 1) := by omega
    have h2j_ge_X0 : X₀ ≤ ((2 ^ j : ℕ) : ℝ) := by
      have h1 : Nat.log 2 (⌈max X₀ 2⌉₊ + 1) + 1 < j := by
        have := le_trans (le_max_right _ _) hj; omega
      have h2 : ⌈max X₀ 2⌉₊ + 1 < 2 ^ j :=
        lt_of_lt_of_le (Nat.lt_pow_succ_log_self (by norm_num) _) (Nat.pow_le_pow_right (by norm_num) (by omega))
      have h3 : (⌈max X₀ 2⌉₊ : ℝ) ≤ ((2 ^ j : ℕ) : ℝ) := by exact_mod_cast (by omega : ⌈max X₀ 2⌉₊ ≤ 2 ^ j)
      exact (le_max_left X₀ 2).trans ((Nat.le_ceil _).trans h3)
    have h2j1_ge_X0 : X₀ ≤ ((2 ^ (j + 1) : ℕ) : ℝ) := by
      refine h2j_ge_X0.trans ?_
      exact_mod_cast (Nat.pow_le_pow_right (by norm_num) (by omega : j ≤ j + 1))
    have hup : ∑ p ∈ qRepPrimes (2 ^ j), Real.log (qnorm p : ℝ) ≤ (17 / 16 : ℝ) * ((2 ^ j : ℕ) : ℝ) := by
      have hpit := (abs_le.mp (hPIT (2 ^ j) h2j_ge2)).2
      have hsub : qRepPrimes (2 ^ j) ⊆ qRepBall (2 ^ j) := fun p hp =>
        mem_qRepBall.mpr ⟨(mem_qRepPrimes.mp hp).1, (mem_qRepPrimes.mp hp).2.2⟩
      have hprim_le : ∑ p ∈ qRepPrimes (2 ^ j), Real.log (qnorm p : ℝ) ≤
          ∑ x ∈ qRepBall (2 ^ j), qLambda x := by
        have h1 : ∑ p ∈ qRepPrimes (2 ^ j), Real.log (qnorm p : ℝ) =
            ∑ p ∈ qRepPrimes (2 ^ j), qLambda p :=
          Finset.sum_congr rfl fun p hp => (qLambda_prime (mem_qRepPrimes.mp hp).2.1).symm
        rw [h1]
        exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun x _ _ => qLambda_nonneg x
      have hc := (hX₀ _ h2j_ge_X0).2.1
      have hdiv : C * ((2 ^ j : ℕ) : ℝ) / (Real.log ((2 ^ j : ℕ) : ℝ)) ^ 2 ≤ (1 / 16 : ℝ) * ((2 ^ j : ℕ) : ℝ) := by
        rw [show C * ((2 ^ j : ℕ) : ℝ) / (Real.log ((2 ^ j : ℕ) : ℝ)) ^ 2 =
          (C / (Real.log ((2 ^ j : ℕ) : ℝ)) ^ 2) * ((2 ^ j : ℕ) : ℝ) by ring]
        exact mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg _)
      rw [Real.rpow_two] at hpit
      linarith only [hprim_le, hpit, hdiv]
    have hlo : (7 / 8 : ℝ) * ((2 ^ (j + 1) : ℕ) : ℝ) ≤
        ∑ p ∈ qRepPrimes (2 ^ (j + 1)), Real.log (qnorm p : ℝ) := by
      have hpit := (abs_le.mp (hPIT (2 ^ (j + 1)) h2j1_ge2)).1
      rw [Real.rpow_two] at hpit
      obtain ⟨hlog_le, hc, h120⟩ := hX₀ _ h2j1_ge_X0
      have hpos : (0 : ℝ) < ((2 ^ (j + 1) : ℕ) : ℝ) := by positivity
      have hdiv : C * ((2 ^ (j + 1) : ℕ) : ℝ) / (Real.log ((2 ^ (j + 1) : ℕ) : ℝ)) ^ 2 ≤
          (1 / 16 : ℝ) * ((2 ^ (j + 1) : ℕ) : ℝ) := by
        rw [show C * ((2 ^ (j + 1) : ℕ) : ℝ) / (Real.log ((2 ^ (j + 1) : ℕ) : ℝ)) ^ 2 =
          (C / (Real.log ((2 ^ (j + 1) : ℕ) : ℝ)) ^ 2) * ((2 ^ (j + 1) : ℕ) : ℝ) by ring]
        exact mul_le_mul_of_nonneg_right hc hpos.le
      have hpow := hpow_le (2 ^ (j + 1)) h2j1_ge2
      have hpow2 : 480 * Real.sqrt ((2 ^ (j + 1) : ℕ) : ℝ) * (Real.log ((2 ^ (j + 1) : ℕ) : ℝ) + 1) ^ 2 ≤
          (1 / 16 : ℝ) * ((2 ^ (j + 1) : ℕ) : ℝ) := by
        set y : ℝ := ((2 ^ (j + 1) : ℕ) : ℝ)
        have hcomb : Real.sqrt y * (y ^ (1 / 4 : ℝ) * y ^ (1 / 4 : ℝ)) = y := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_add hpos, ← Real.rpow_add hpos]
          norm_num
        calc 480 * Real.sqrt y * (Real.log y + 1) ^ 2
            ≤ ((1 / 16 : ℝ) * y ^ (1 / 4 : ℝ)) * Real.sqrt y * y ^ (1 / 4 : ℝ) := by
              have h1 := mul_le_mul_of_nonneg_right h120 (Real.sqrt_nonneg y)
              exact mul_le_mul h1 hlog_le (sq_nonneg _) (by positivity)
          _ = (1 / 16 : ℝ) * (Real.sqrt y * (y ^ (1 / 4 : ℝ) * y ^ (1 / 4 : ℝ))) := by ring
          _ = (1 / 16 : ℝ) * y := by rw [hcomb]
      linarith only [hpit, hdiv, hpow, hpow2]
    have hsub_p : qRepPrimes (2 ^ j) ⊆ qRepPrimes (2 ^ (j + 1)) := fun p hp =>
      mem_qRepPrimes.mpr ⟨(mem_qRepPrimes.mp hp).1, (mem_qRepPrimes.mp hp).2.1,
        (mem_qRepPrimes.mp hp).2.2.trans (Nat.pow_le_pow_right (by norm_num) (by omega))⟩
    have hdiff_sum : (1 / 2 : ℝ) * ((2 ^ j : ℕ) : ℝ) ≤
        ∑ p ∈ qRepPrimes (2 ^ (j + 1)) \ qRepPrimes (2 ^ j), Real.log (qnorm p : ℝ) := by
      have hadd := Finset.sum_sdiff hsub_p (f := fun p => Real.log (qnorm p : ℝ))
      have h2j1_eq : ((2 ^ (j + 1) : ℕ) : ℝ) = 2 * ((2 ^ j : ℕ) : ℝ) := by
        rw [pow_succ]; push_cast; ring
      linarith only [hadd, hlo, hup, h2j1_eq]
    have hterm_le : ∀ p ∈ qRepPrimes (2 ^ (j + 1)) \ qRepPrimes (2 ^ j),
        Real.log (qnorm p : ℝ) ≤ (((2 ^ (j + 1) : ℕ) : ℝ) * (((j + 1 : ℕ) : ℝ) * Real.log 2)) *
          ((1 : ℝ) / (qnorm p : ℝ)) := by
      intro p hp
      have hp1 := mem_qRepPrimes.mp (Finset.mem_sdiff.mp hp).1
      have hgn_pos : (0 : ℝ) < (qnorm p : ℝ) := by exact_mod_cast (qnorm_pos_iff p).mpr hp1.1.ne_zero
      have hgn_le : (qnorm p : ℝ) ≤ ((2 ^ (j + 1) : ℕ) : ℝ) := by exact_mod_cast hp1.2.2
      have hlog_le : Real.log (qnorm p : ℝ) ≤ ((j + 1 : ℕ) : ℝ) * Real.log 2 := by
        calc Real.log (qnorm p : ℝ) ≤ Real.log ((2 ^ (j + 1) : ℕ) : ℝ) := Real.log_le_log hgn_pos hgn_le
          _ = ((j + 1 : ℕ) : ℝ) * Real.log 2 := by rw [Nat.cast_pow, Real.log_pow]; norm_num
      have h1_le : (1 : ℝ) ≤ ((2 ^ (j + 1) : ℕ) : ℝ) / (qnorm p : ℝ) := (one_le_div hgn_pos).mpr hgn_le
      calc Real.log (qnorm p : ℝ)
          ≤ (((j + 1 : ℕ) : ℝ) * Real.log 2) * 1 := by linarith only [hlog_le]
        _ ≤ (((j + 1 : ℕ) : ℝ) * Real.log 2) * (((2 ^ (j + 1) : ℕ) : ℝ) / (qnorm p : ℝ)) :=
            mul_le_mul_of_nonneg_left h1_le (by positivity)
        _ = (((2 ^ (j + 1) : ℕ) : ℝ) * (((j + 1 : ℕ) : ℝ) * Real.log 2)) * ((1 : ℝ) / (qnorm p : ℝ)) := by ring
    have hsum_le := Finset.sum_le_sum hterm_le
    rw [← Finset.mul_sum] at hsum_le
    have hcomb := hdiff_sum.trans hsum_le
    have h2j1_eq : ((2 ^ (j + 1) : ℕ) : ℝ) = 2 * ((2 ^ j : ℕ) : ℝ) := by rw [pow_succ]; push_cast; ring
    have h2j_pos : (0 : ℝ) < ((2 ^ j : ℕ) : ℝ) := by positivity
    have hden_pos : (0 : ℝ) < ((2 ^ (j + 1) : ℕ) : ℝ) * (((j + 1 : ℕ) : ℝ) * Real.log 2) := by positivity
    have hcomb' : (1 / 2 : ℝ) * ((2 ^ j : ℕ) : ℝ) /
        (((2 ^ (j + 1) : ℕ) : ℝ) * (((j + 1 : ℕ) : ℝ) * Real.log 2)) ≤
        ∑ p ∈ qRepPrimes (2 ^ (j + 1)) \ qRepPrimes (2 ^ j), (1 : ℝ) / (qnorm p : ℝ) :=
      (div_le_iff₀' hden_pos).mpr hcomb
    refine le_trans ?_ hcomb'
    rw [h2j1_eq]
    have hj1_pos : (0 : ℝ) < ((j + 1 : ℕ) : ℝ) := by positivity
    field_simp [h2j_pos.ne', hj1_pos.ne', hlog2_pos.ne']
    linarith only
  have hdiv := Real.tendsto_sum_range_one_div_nat_succ_atTop
  rw [Filter.tendsto_atTop_atTop] at hdiv
  obtain ⟨N, hN⟩ := hdiv (4 * Real.log 2 * max B 0 + ∑ k ∈ Finset.range J₀, (1 : ℝ) / ((k + 1 : ℕ) : ℝ))
  let M : ℕ := max N J₀
  refine ⟨2 ^ (M + 1), by
    have : 2 ^ 1 ≤ 2 ^ (M + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega, ?_⟩
  have hsum_shells : ∑ j ∈ Finset.Ico J₀ M,
      ∑ p ∈ qRepPrimes (2 ^ (j + 1)) \ qRepPrimes (2 ^ j), (1 : ℝ) / (qnorm p : ℝ) ≤
      ∑ p ∈ qRepPrimes (2 ^ (M + 1)), (1 : ℝ) / (qnorm p : ℝ) := by
    have htele : ∀ K : ℕ, J₀ ≤ K →
        ∑ j ∈ Finset.Ico J₀ K,
          ∑ p ∈ qRepPrimes (2 ^ (j + 1)) \ qRepPrimes (2 ^ j), (1 : ℝ) / (qnorm p : ℝ) =
        (∑ p ∈ qRepPrimes (2 ^ K), (1 : ℝ) / (qnorm p : ℝ)) -
          (∑ p ∈ qRepPrimes (2 ^ J₀), (1 : ℝ) / (qnorm p : ℝ)) := by
      intro K hK
      induction K with
      | zero =>
        have h0 : J₀ = 0 := by omega
        rw [h0]; simp
      | succ k ih =>
        by_cases hjk : J₀ ≤ k
        · rw [Finset.sum_Ico_succ_top hjk, ih hjk]
          have hsub : qRepPrimes (2 ^ k) ⊆ qRepPrimes (2 ^ (k + 1)) := fun p hp =>
            mem_qRepPrimes.mpr ⟨(mem_qRepPrimes.mp hp).1, (mem_qRepPrimes.mp hp).2.1,
              (mem_qRepPrimes.mp hp).2.2.trans (Nat.pow_le_pow_right (by norm_num) (by omega))⟩
          have hs := Finset.sum_sdiff hsub (f := fun p => (1 : ℝ) / (qnorm p : ℝ))
          linarith only [hs]
        · have heq : J₀ = k + 1 := by omega
          rw [heq]; simp
    rw [htele M (le_max_right _ _)]
    have hnn : 0 ≤ ∑ p ∈ qRepPrimes (2 ^ J₀), (1 : ℝ) / (qnorm p : ℝ) :=
      Finset.sum_nonneg fun _ _ => by positivity
    have hsubM : qRepPrimes (2 ^ M) ⊆ qRepPrimes (2 ^ (M + 1)) := fun p hp =>
      mem_qRepPrimes.mpr ⟨(mem_qRepPrimes.mp hp).1, (mem_qRepPrimes.mp hp).2.1,
        (mem_qRepPrimes.mp hp).2.2.trans (Nat.pow_le_pow_right (by norm_num) (by omega))⟩
    have hmono := Finset.sum_le_sum_of_subset_of_nonneg hsubM (f := fun p => (1 : ℝ) / (qnorm p : ℝ))
      fun _ _ _ => by positivity
    linarith only [hnn, hmono]
  have hharm : B ≤ ∑ j ∈ Finset.Ico J₀ M, (1 / (4 * Real.log 2)) * (1 / ((j + 1 : ℕ) : ℝ)) := by
    rw [← Finset.mul_sum]
    have hsplit : ∑ j ∈ Finset.range M, (1 : ℝ) / ((j + 1 : ℕ) : ℝ) =
        (∑ j ∈ Finset.range J₀, (1 : ℝ) / ((j + 1 : ℕ) : ℝ)) +
          ∑ j ∈ Finset.Ico J₀ M, (1 : ℝ) / ((j + 1 : ℕ) : ℝ) :=
      (Finset.sum_range_add_sum_Ico _ (le_max_right N J₀)).symm
    have hM_ge := hN M (le_max_left N J₀)
    have hM_ge' : 4 * Real.log 2 * max B 0 + ∑ k ∈ Finset.range J₀, (1 : ℝ) / ((k + 1 : ℕ) : ℝ) ≤
        ∑ j ∈ Finset.range M, (1 : ℝ) / ((j + 1 : ℕ) : ℝ) := by
      simpa only [Nat.cast_add, Nat.cast_one] using hM_ge
    have hIco_ge : 4 * Real.log 2 * max B 0 ≤ ∑ j ∈ Finset.Ico J₀ M, (1 : ℝ) / ((j + 1 : ℕ) : ℝ) := by
      linarith only [hM_ge', hsplit]
    calc B ≤ max B 0 := le_max_left B 0
      _ = (1 / (4 * Real.log 2)) * (4 * Real.log 2 * max B 0) := by field_simp [hlog2_pos.ne']
      _ ≤ (1 / (4 * Real.log 2)) * ∑ j ∈ Finset.Ico J₀ M, (1 : ℝ) / ((j + 1 : ℕ) : ℝ) :=
          mul_le_mul_of_nonneg_left hIco_ge (by positivity)
  calc B ≤ ∑ j ∈ Finset.Ico J₀ M, (1 / (4 * Real.log 2)) * (1 / ((j + 1 : ℕ) : ℝ)) := hharm
    _ ≤ ∑ j ∈ Finset.Ico J₀ M,
          ∑ p ∈ qRepPrimes (2 ^ (j + 1)) \ qRepPrimes (2 ^ j), (1 : ℝ) / (qnorm p : ℝ) :=
        Finset.sum_le_sum fun j hj => hshell j (Finset.mem_Ico.mp hj).1
    _ ≤ ∑ p ∈ qRepPrimes (2 ^ (M + 1)), (1 : ℝ) / (qnorm p : ℝ) := hsum_shells

/-!
### Positivity helpers for the log coefficients
-/

lemma psiChar_one_modOne {z : ZS3} (hz : z ≠ 0) : psiChar (1 : QChar 1) false 0 z = 1 := by
  rw [psiChar_one_false_zero one_ne_zero hz, if_pos isCoprime_one_right]

lemma one_add_psiChar_re_nonneg {d : ZS3} (hd : d ≠ 0) {χ : QChar d}
    (heps : qCharEval χ eta = 1) (hχ2 : χ ^ 2 = 1) (a : Bool) (z : ZS3) :
    0 ≤ (1 + psiChar χ a 0 z).re ∧ (1 + psiChar χ a 0 z).im = 0 := by
  have him := psiChar_im_zero_of_quadratic hd heps hχ2 a z
  have hn := norm_psiChar_le_one hd χ a 0 z
  have hre := (abs_le.mp ((Complex.abs_re_le_norm _).trans hn)).1
  refine ⟨?_, ?_⟩
  · rw [Complex.add_re, Complex.one_re]; linarith only [hre]
  · rw [Complex.add_im, Complex.one_im, him, add_zero]

lemma qLambdaWeighted_div_log_nonneg {c : ZS3 → ℂ}
    (hc : ∀ z : ZS3, IsRep z → 0 ≤ (c z).re ∧ (c z).im = 0) (n : ℕ) :
    0 ≤ ((∑ z ∈ qRepNormSet n, (qLambda z : ℂ) * c z) / (Real.log (n : ℝ) : ℂ)).re ∧
      ((∑ z ∈ qRepNormSet n, (qLambda z : ℂ) * c z) / (Real.log (n : ℝ) : ℂ)).im = 0 := by
  rw [div_eq_mul_inv, ← Complex.ofReal_inv, mul_comm, Complex.re_ofReal_mul,
    Complex.im_ofReal_mul, Complex.re_sum, Complex.im_sum]
  have hterm : ∀ z ∈ qRepNormSet n,
      0 ≤ ((qLambda z : ℂ) * c z).re ∧ ((qLambda z : ℂ) * c z).im = 0 := by
    intro z hz
    obtain ⟨h1, h2⟩ := hc z (mem_qRepNormSet.mp hz).1
    rw [Complex.re_ofReal_mul, Complex.im_ofReal_mul, h2, mul_zero]
    exact ⟨mul_nonneg (qLambda_nonneg z) h1, rfl⟩
  refine ⟨mul_nonneg (inv_nonneg.mpr (Real.log_natCast_nonneg n))
    (Finset.sum_nonneg fun z hz => (hterm z hz).1), ?_⟩
  rw [Finset.sum_eq_zero fun z hz => (hterm z hz).2, mul_zero]

lemma qLogCoeff_one_add_eq {d : ZS3} (χ : QChar d) (a : Bool) (n : ℕ) :
    qLogCoeff (1 : QChar 1) false 0 n + qLogCoeff χ a 0 n =
      if n ≤ 1 then 0 else
        (∑ z ∈ qRepNormSet n, (qLambda z : ℂ) * (1 + psiChar χ a 0 z)) /
          (Real.log (n : ℝ) : ℂ) := by
  unfold qLogCoeff
  by_cases hn : n ≤ 1
  · simp only [if_pos hn, add_zero]
  · simp only [if_neg hn]
    rw [← add_div]
    congr 1
    unfold qPrimeCoeff
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun z hz => ?_
    rw [psiChar_one_modOne (mem_qRepNormSet.mp hz).1.ne_zero]
    ring

lemma qLogCoeff_one_add_nonneg {d : ZS3} (hd : d ≠ 0) {χ : QChar d}
    (heps : qCharEval χ eta = 1) (hχ2 : χ ^ 2 = 1) (a : Bool) (n : ℕ) :
    0 ≤ (qLogCoeff (1 : QChar 1) false 0 n + qLogCoeff χ a 0 n).re ∧
      (qLogCoeff (1 : QChar 1) false 0 n + qLogCoeff χ a 0 n).im = 0 := by
  rw [qLogCoeff_one_add_eq]
  by_cases hn : n ≤ 1
  · simp only [if_pos hn, Complex.zero_re, Complex.zero_im, le_refl, and_self]
  · simp only [if_neg hn]
    exact qLambdaWeighted_div_log_nonneg
      (fun z _ => one_add_psiChar_re_nonneg hd heps hχ2 a z) n

lemma abscissa_qLogCoeff_one_add_lt_two {d : ZS3} (hd : d ≠ 0) (χ : QChar d) (a : Bool) :
    LSeries.abscissaOfAbsConv
      (fun n => qLogCoeff (1 : QChar 1) false 0 n + qLogCoeff χ a 0 n) < (2 : ℝ) := by
  have hle : LSeries.abscissaOfAbsConv
      (fun n => qLogCoeff (1 : QChar 1) false 0 n + qLogCoeff χ a 0 n) ≤ 1 := by
    refine LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable fun s hs => ?_
    exact (LSeriesSummable_qLogCoeff one_ne_zero (1 : QChar 1) false 0 (s := s) hs).add
      (LSeriesSummable_qLogCoeff hd χ a 0 (s := s) hs)
  exact lt_of_le_of_lt hle (by exact_mod_cast (by norm_num : (1 : ℝ) < 2))

lemma qZeta_mul_qLFunction_eq_exp {d : ZS3} (hd : d ≠ 0) (χ : QChar d) (a : Bool) {s : ℂ}
    (hs : 1 < s.re) :
    qZeta s * qLFunction χ a 0 s =
      Complex.exp
        (LSeries (fun n => qLogCoeff (1 : QChar 1) false 0 n + qLogCoeff χ a 0 n) s) := by
  rw [← LSeries_qRepCount_eq_qZeta hs,
    show (fun n => (qRepCount n : ℂ)) = qDirCoeff (1 : QChar 1) false 0 from
      funext fun n => (qDirCoeff_one_zero_modOne n).symm,
    qLFunction_eq_LSeries hd χ a 0 hs,
    LSeries_qDirCoeff_eq_exp_qLogCoeff one_ne_zero (1 : QChar 1) false 0 hs,
    LSeries_qDirCoeff_eq_exp_qLogCoeff hd χ a 0 hs, ← Complex.exp_add]
  congr 1
  exact (LSeries_add (LSeriesSummable_qLogCoeff one_ne_zero (1 : QChar 1) false 0 hs)
    (LSeriesSummable_qLogCoeff hd χ a 0 hs)).symm

/-!
### Landau: nonvanishing at `s = 1`
-/

open scoped ComplexOrder in
private lemma finite_sum_le_signedTaylorCoeff_LSeries {b : ℕ → ℂ}
    (hb : ∀ n, 0 ≤ b n) (hc : LSeries.abscissaOfAbsConv b < (2 : ℝ))
    (m : ℕ) (S : Finset ℕ) (hS0 : 0 ∉ S) :
    ∑ n ∈ S, (b n).re * (Real.log (n : ℝ)) ^ m / ((m.factorial : ℝ) * (n : ℝ) ^ 2) ≤
      OAI.LargePrimeGaps.signedTaylorCoeff (LSeries b) m := by
  have hc2 : LSeries.abscissaOfAbsConv b < (2 : ℂ).re := by simpa using hc
  unfold OAI.LargePrimeGaps.signedTaylorCoeff
  rw [LSeries_iteratedDeriv m hc2]
  have hsign : (-1 : ℂ) ^ m * (m.factorial : ℂ)⁻¹ * ((-1 : ℂ) ^ m * LSeries (LSeries.logMul^[m] b) 2) =
      (((m.factorial : ℝ)⁻¹ : ℝ) : ℂ) * LSeries (LSeries.logMul^[m] b) 2 := by
    have h1 : (-1 : ℂ) ^ m * (-1 : ℂ) ^ m = 1 := by rw [← mul_pow]; simp
    calc (-1 : ℂ) ^ m * (m.factorial : ℂ)⁻¹ * ((-1 : ℂ) ^ m * LSeries (LSeries.logMul^[m] b) 2)
        = ((-1 : ℂ) ^ m * (-1 : ℂ) ^ m) * ((m.factorial : ℂ)⁻¹ * LSeries (LSeries.logMul^[m] b) 2) := by ring
      _ = (((m.factorial : ℝ)⁻¹ : ℝ) : ℂ) * LSeries (LSeries.logMul^[m] b) 2 := by rw [h1, one_mul]; push_cast; ring
  rw [hsign, Complex.re_ofReal_mul]
  have hs_log : LSeriesSummable (LSeries.logMul^[m] b) 2 := by
    apply LSeriesSummable_of_abscissaOfAbsConv_lt_re
    rw [LSeries.abscissaOfAbsConv_logPowMul]
    exact hc2
  rw [LSeries, Complex.re_tsum hs_log]
  have hterm_re : ∀ n : ℕ, (LSeries.term (LSeries.logMul^[m] b) 2 n).re =
      if n = 0 then 0 else (b n).re * (Real.log (n : ℝ)) ^ m / (n : ℝ) ^ 2 := by
    intro n
    by_cases hn : n = 0
    · subst hn; simp [LSeries.term]
    · simp only [LSeries.term_of_ne_zero hn, ite_eq_right hn]
      have hiter : ∀ k : ℕ, (LSeries.logMul^[k] b) n = (((Real.log (n : ℝ)) ^ k : ℝ) : ℂ) * b n := by
        intro k
        induction k with
        | zero => simp
        | succ k ih =>
          rw [Function.iterate_succ_apply', LSeries.logMul, ih,
            ← Complex.ofReal_natCast, ← Complex.ofReal_log (Nat.cast_nonneg n)]
          push_cast; ring
      have hb_im : (b n).im = 0 := (Complex.nonneg_iff.1 (hb n)).2.symm
      have hb_real : b n = ((b n).re : ℂ) := Complex.ext rfl (by simp [hb_im])
      have hpow2 : (n : ℂ) ^ (2 : ℂ) = (((n : ℝ) ^ 2 : ℝ) : ℂ) := by
        rw [show (2 : ℂ) = ((2 : ℕ) : ℂ) by norm_num, Complex.cpow_natCast]; push_cast; rfl
      rw [hiter m, hb_real, hpow2, ← Complex.ofReal_mul, ← Complex.ofReal_div, Complex.ofReal_re]
      simp only [Complex.ofReal_re]
      ring
  have hsum_le : ∑ n ∈ S, (LSeries.term (LSeries.logMul^[m] b) 2 n).re ≤
      ∑' n : ℕ, (LSeries.term (LSeries.logMul^[m] b) 2 n).re := by
    refine (Complex.reCLM.hasSum hs_log.hasSum).summable.sum_le_tsum S fun n _ => ?_
    rw [hterm_re n]
    split_ifs with hn
    · exact le_rfl
    · have hb_re : 0 ≤ (b n).re := (Complex.nonneg_iff.1 (hb n)).1
      have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.2 hn)
      positivity
  calc ∑ n ∈ S, (b n).re * (Real.log (n : ℝ)) ^ m / ((m.factorial : ℝ) * (n : ℝ) ^ 2)
      = (m.factorial : ℝ)⁻¹ * ∑ n ∈ S, (LSeries.term (LSeries.logMul^[m] b) 2 n).re := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun n hn => ?_
        have hn0 : n ≠ 0 := fun h => hS0 (h ▸ hn)
        rw [hterm_re n, ite_eq_right hn0]
        field_simp
    _ ≤ (m.factorial : ℝ)⁻¹ * ∑' n : ℕ, (LSeries.term (LSeries.logMul^[m] b) 2 n).re :=
        mul_le_mul_of_nonneg_left hsum_le (by positivity)

private lemma tendsto_sum_finset {ι : Type*} [DecidableEq ι] (S : Finset ι) {f : ι → ℕ → ℝ} {l : ι → ℝ}
    (h : ∀ i ∈ S, Tendsto (f i) atTop (𝓝 (l i))) :
    Tendsto (fun M => ∑ i ∈ S, f i M) atTop (𝓝 (∑ i ∈ S, l i)) := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

private lemma quadratic_LSeries_divergence_contradiction {d : ZS3} (hd : d ≠ 0)
    {χ : QChar d} (heps : qCharEval χ eta = 1) (hχ2 : χ ^ 2 = 1) (a : Bool) (Mbound : ℝ)
    (hS_bound : ∀ S : Finset ℕ, 0 ∉ S →
      ∑ n ∈ S, (qLogCoeff (1 : QChar 1) false 0 n + qLogCoeff χ a 0 n).re *
        (n : ℝ) ^ (-(1 / 2 : ℝ)) ≤ Mbound) :
    False := by
  let b : ℕ → ℂ := fun n => qLogCoeff (1 : QChar 1) false 0 n + qLogCoeff χ a 0 n
  obtain ⟨L, _hL2, hL_ge⟩ := zs3_primes_inv_sum_unbounded (2 * |Mbound| + 10)
  let S : Finset ℕ := (qRepPrimes L).image (fun p => (qnorm p) ^ 2)
  have hS0 : 0 ∉ S := by
    simp only [S, Finset.mem_image, not_exists, not_and]
    intro p hp h0
    have h4 : 2 ≤ qnorm p := two_le_qnorm_of_prime (mem_qRepPrimes.mp hp).2.1
    nlinarith only [h4, h0]
  have hlower : (1 / 2 : ℝ) * ∑ p ∈ qRepPrimes L, (1 : ℝ) / (qnorm p : ℝ) ≤
      ∑ n ∈ S, (b n).re * (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
    rw [Finset.mul_sum]
    have hfib := Finset.sum_fiberwise_of_maps_to (s := qRepPrimes L) (t := S)
      (g := fun p => (qnorm p) ^ 2) (fun p hp => Finset.mem_image_of_mem _ hp)
      (f := fun p => (1 / 2 : ℝ) * ((1 : ℝ) / (qnorm p : ℝ)))
    rw [← hfib]
    refine Finset.sum_le_sum fun n hn => ?_
    rcases Finset.mem_image.mp hn with ⟨p0, hp0, rfl⟩
    have hp0_ge4 : 2 ≤ qnorm p0 := two_le_qnorm_of_prime (mem_qRepPrimes.mp hp0).2.1
    have hn_not_le1 : ¬ (qnorm p0) ^ 2 ≤ 1 := by nlinarith only [hp0_ge4]
    have hgn_pos : (0 : ℝ) < qnorm p0 := by exact_mod_cast (by omega : 0 < qnorm p0)
    have hpow_half : (((qnorm p0) ^ 2 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) = (1 : ℝ) / (qnorm p0 : ℝ) := by
      rw [Nat.cast_pow, Real.rpow_neg (by positivity), ← Real.sqrt_eq_rpow,
        Real.sqrt_sq hgn_pos.le, one_div]
    rw [hpow_half]
    have hfib_eq : ∑ p ∈ (qRepPrimes L).filter (fun p => (qnorm p) ^ 2 = (qnorm p0) ^ 2),
          (1 / 2 : ℝ) * ((1 : ℝ) / (qnorm p : ℝ)) =
        (((qRepPrimes L).filter (fun p => (qnorm p) ^ 2 = (qnorm p0) ^ 2)).card : ℝ) *
          (1 / 2 : ℝ) * ((1 : ℝ) / (qnorm p0 : ℝ)) := by
      have hcongr : ∀ p ∈ (qRepPrimes L).filter (fun p => (qnorm p) ^ 2 = (qnorm p0) ^ 2),
          (1 / 2 : ℝ) * ((1 : ℝ) / (qnorm p : ℝ)) = (1 / 2 : ℝ) * ((1 : ℝ) / (qnorm p0 : ℝ)) := by
        intro p hp
        have hsq : (qnorm p) ^ 2 = (qnorm p0) ^ 2 := (Finset.mem_filter.mp hp).2
        have heq : qnorm p = qnorm p0 := by nlinarith only [hsq]
        rw [heq]
      rw [Finset.sum_congr rfl hcongr, Finset.sum_const, nsmul_eq_mul]; ring
    rw [hfib_eq]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    have hlog_pos : 0 < Real.log (qnorm p0 : ℝ) :=
      Real.log_pos (by exact_mod_cast (by omega : 1 < qnorm p0))
    have hlog_sq : Real.log (((qnorm p0) ^ 2 : ℕ) : ℝ) = 2 * Real.log (qnorm p0 : ℝ) := by
      rw [Nat.cast_pow, Real.log_pow]; norm_num
    have hb_re_eq : (b ((qnorm p0) ^ 2)).re =
        (∑ z ∈ qRepNormSet ((qnorm p0) ^ 2), qLambda z * (1 + (psiChar χ a 0 z).re)) /
          (2 * Real.log (qnorm p0 : ℝ)) := by
      have hb_eq : b ((qnorm p0) ^ 2) =
          (∑ z ∈ qRepNormSet ((qnorm p0) ^ 2), (qLambda z : ℂ) * (1 + psiChar χ a 0 z)) /
            ((Real.log (((qnorm p0) ^ 2 : ℕ) : ℝ) : ℝ) : ℂ) := by
        dsimp only [b]
        rw [qLogCoeff_one_add_eq, if_neg hn_not_le1]
      rw [hb_eq, div_eq_mul_inv, ← Complex.ofReal_inv, mul_comm,
        Complex.re_ofReal_mul, Complex.re_sum, hlog_sq, ← div_eq_inv_mul]
      congr 1
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [Complex.re_ofReal_mul, Complex.add_re, Complex.one_re]
    rw [hb_re_eq, le_div_iff₀ (by positivity : (0 : ℝ) < 2 * Real.log (qnorm p0 : ℝ))]
    let T := (qRepPrimes L).filter (fun p => (qnorm p) ^ 2 = (qnorm p0) ^ 2)
    let Timg := T.image (fun p => toRep (p ^ 2))
    have hTimg_sub : Timg ⊆ qRepNormSet ((qnorm p0) ^ 2) := by
      intro z hz
      rcases Finset.mem_image.mp hz with ⟨p, hp, rfl⟩
      have hpp := mem_qRepPrimes.mp (Finset.mem_filter.mp hp).1
      refine mem_qRepNormSet.mpr ⟨toRep_isRep (pow_ne_zero 2 hpp.2.1.ne_zero), ?_⟩
      rw [qnorm_toRep, qnorm_pow, (Finset.mem_filter.mp hp).2]
    have hTimg_inj : Set.InjOn (fun p => toRep (p ^ 2)) (T : Set ZS3) := by
      intro p1 hp1 p2 hp2 heq
      have hpp1 := mem_qRepPrimes.mp (Finset.mem_filter.mp hp1).1
      have hpp2 := mem_qRepPrimes.mp (Finset.mem_filter.mp hp2).1
      have hv1 : qVal (toRep (p1 ^ 2)) p1 = 2 := by
        rw [qVal_toRep (pow_ne_zero 2 hpp1.2.1.ne_zero) hpp1.2.1,
          qVal_pow hpp1.2.1.ne_zero hpp1.2.1, qVal_self_of_prime hpp1.2.1, mul_one]
      have hv2 : qVal (toRep (p2 ^ 2)) p1 = 2 := by dsimp only at heq; rw [← heq, hv1]
      by_contra hne
      rw [qVal_toRep (pow_ne_zero 2 hpp2.2.1.ne_zero) hpp1.2.1,
        qVal_pow hpp2.2.1.ne_zero hpp1.2.1,
        qVal_prime_of_ne hpp2.1 hpp2.2.1 hpp1.1 hpp1.2.1 (Ne.symm hne), mul_zero] at hv2
      omega
    have hterm_nn : ∀ z ∈ qRepNormSet ((qnorm p0) ^ 2),
        0 ≤ qLambda z * (1 + (psiChar χ a 0 z).re) := by
      intro z _
      have hre := (one_add_psiChar_re_nonneg hd heps hχ2 a z).1
      rw [Complex.add_re, Complex.one_re] at hre
      exact mul_nonneg (qLambda_nonneg z) hre
    calc (T.card : ℝ) * (1 / 2 : ℝ) * (2 * Real.log (qnorm p0 : ℝ))
        = (T.card : ℝ) * Real.log (qnorm p0 : ℝ) := by ring
      _ = ∑ _p ∈ T, Real.log (qnorm p0 : ℝ) := by simp
      _ ≤ ∑ p ∈ T, qLambda (toRep (p ^ 2)) * (1 + (psiChar χ a 0 (toRep (p ^ 2))).re) := by
          refine Finset.sum_le_sum fun p hp => ?_
          have hpp := mem_qRepPrimes.mp (Finset.mem_filter.mp hp).1
          have hsq : (qnorm p) ^ 2 = (qnorm p0) ^ 2 := (Finset.mem_filter.mp hp).2
          have hgn_eq : qnorm p = qnorm p0 := by nlinarith only [hsq]
          rw [qLambda_of_associated (toRep_associated _), qLambda_prime_pow hpp.2.1 (by norm_num),
            hgn_eq]
          have hval : 0 ≤ (psiChar χ a 0 (toRep (p ^ 2))).re := by
            have him := psiChar_im_zero_of_quadratic hd heps hχ2 a p
            rw [sq, psiChar_toRep_mul hd χ a 0 hpp.2.1.ne_zero hpp.2.1.ne_zero, Complex.mul_re,
              him, mul_zero, sub_zero]
            exact mul_self_nonneg _
          nlinarith only [hlog_pos, hval]
      _ = ∑ z ∈ Timg, qLambda z * (1 + (psiChar χ a 0 z).re) := by
          dsimp only [Timg]
          exact (Finset.sum_image (f := fun z => qLambda z * (1 + (psiChar χ a 0 z).re))
            hTimg_inj).symm
      _ ≤ ∑ z ∈ qRepNormSet ((qnorm p0) ^ 2), qLambda z * (1 + (psiChar χ a 0 z).re) :=
          Finset.sum_le_sum_of_subset_of_nonneg hTimg_sub fun z hz _ => hterm_nn z hz
  have hfinal := hlower.trans (hS_bound S hS0)
  have habs_le : Mbound ≤ |Mbound| := le_abs_self _
  linarith only [hfinal, hL_ge, habs_le]

set_option maxHeartbeats 600000 in
/-- Nonvanishing at `s = 1` for every real character `(χ, a, 0)` with `χ ≠ 1`, `χ(eta) = 1`. -/
theorem qLFunction_ne_zero_at_one_of_quadratic {d : ZS3} (hd : d ≠ 0)
    {χ : QChar d} (hχ : χ ≠ 1) (heps : qCharEval χ eta = 1) (hχ2 : χ ^ 2 = 1) (a : Bool) :
    qLFunction χ a 0 1 ≠ 0 := by
  intro hzero
  obtain ⟨Lext, hLext_diff, hLext_eq⟩ := exists_qLFunction_analytic_pos_re hd hχ heps a
  have hLext1 : Lext 1 = 0 := by rw [hLext_eq 1 (by norm_num), hzero]
  let P : ℂ → ℂ := fun s => chi12.LFunction s * Lext s
  have hP_diff : DifferentiableOn ℂ P {s : ℂ | 0 < s.re} :=
    (DirichletCharacter.differentiable_LFunction chi12_ne_one).differentiableOn.mul hLext_diff
  have hP1 : P 1 = 0 := by simp [P, hLext1]
  let F : ℂ → ℂ := OAI.LargePrimeGaps.regularizedZetaProduct P
  have hF_diff : DifferentiableOn ℂ F {s : ℂ | 0 < s.re} :=
    OAI.LargePrimeGaps.regularizedZetaProduct_differentiableOn hP_diff
  have hF_eq : ∀ s : ℂ, 1 < s.re → F s = qZeta s * qLFunction χ a 0 s := by
    intro s hs
    have hs0 : 0 < s.re := by linarith only [hs]
    have hs1 : s ≠ 1 := fun h => by rw [h] at hs; norm_num at hs
    rw [show F s = riemannZeta s * P s - P 1 / (s - 1) from
      OAI.LargePrimeGaps.regularizedZetaProduct_eq hs0 hs1, hP1, zero_div, sub_zero]
    dsimp [P, qZeta]
    rw [hLext_eq s (by linarith only [hs])]; ring
  let b : ℕ → ℂ := fun n => qLogCoeff (1 : QChar 1) false 0 n + qLogCoeff χ a 0 n
  open scoped ComplexOrder in
  have hb_nn : ∀ n : ℕ, 0 ≤ b n := fun n =>
    Complex.nonneg_iff.2 ⟨(qLogCoeff_one_add_nonneg hd heps hχ2 a n).1,
      (qLogCoeff_one_add_nonneg hd heps hχ2 a n).2.symm⟩
  have hb_absc : LSeries.abscissaOfAbsConv b < (2 : ℝ) :=
    abscissa_qLogCoeff_one_add_lt_two hd χ a
  have hF_exp : F =ᶠ[𝓝 (2 : ℂ)] fun s => Complex.exp (LSeries b s) := by
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds
      (show (2 : ℂ) ∈ {z : ℂ | (1 : ℝ) < z.re} by norm_num)] with s hs
    rw [hF_eq s hs]
    exact qZeta_mul_qLFunction_eq_exp hd χ a hs
  have hG_an : AnalyticAt ℂ (LSeries b) 2 := LSeries_analyticOnNhd b 2 (by simpa using hb_absc)
  open scoped ComplexOrder in
  have hG_nn : ∀ n : ℕ, 0 ≤ (-1 : ℂ) ^ n * iteratedDeriv n (LSeries b) 2 :=
    fun n => LSeries.iteratedDeriv_alternating hb_nn hb_absc n
  have hexp_ge := QGold5Mitsui.signedTaylorCoeff_exp_ge hG_an hG_nn
  have hF_coeff_ge : ∀ m : ℕ,
      OAI.LargePrimeGaps.signedTaylorCoeff (LSeries b) m ≤
        OAI.LargePrimeGaps.signedTaylorCoeff F m := by
    intro m
    have heq : OAI.LargePrimeGaps.signedTaylorCoeff F m =
        OAI.LargePrimeGaps.signedTaylorCoeff (fun s => Complex.exp (LSeries b s)) m := by
      unfold OAI.LargePrimeGaps.signedTaylorCoeff
      rw [hF_exp.iteratedDeriv_eq]
    rw [heq]
    exact hexp_ge.2.2 m
  have hF_coeff_nn : ∀ m : ℕ, 0 ≤ OAI.LargePrimeGaps.signedTaylorCoeff F m := fun m =>
    (OAI.LargePrimeGaps.signedTaylorCoeff_LSeries_nonneg hb_nn hb_absc m).trans (hF_coeff_ge m)
  have hball_sub : Metric.ball (2 : ℂ) 2 ⊆ {s : ℂ | 0 < s.re} := by
    intro s hs
    have hdist : ‖s - 2‖ < 2 := by simpa [Metric.mem_ball, dist_eq_norm] using hs
    have h := Complex.re_le_norm (2 - s)
    rw [Complex.sub_re, norm_sub_rev] at h
    simp only [Complex.re_ofNat] at h
    show 0 < s.re
    linarith only [h, hdist]
  have hhasSum := OAI.LargePrimeGaps.signedTaylorCoeff_hasSum
    (hF_diff.mono hball_sub) (z := (3 / 2 : ℝ)) (by norm_num)
  have hval_bound : ∀ M : ℕ,
      ∑ m ∈ Finset.range M, OAI.LargePrimeGaps.signedTaylorCoeff F m * (3 / 2 : ℝ) ^ m ≤
        (F ((2 - 3 / 2 : ℝ) : ℂ)).re := fun M =>
    (hhasSum.summable.sum_le_tsum _ fun m _ =>
      mul_nonneg (hF_coeff_nn m) (by positivity)).trans_eq hhasSum.tsum_eq
  have hS_bound : ∀ S : Finset ℕ, 0 ∉ S →
      ∑ n ∈ S, (b n).re * (n : ℝ) ^ (-(1 / 2 : ℝ)) ≤ (F ((2 - 3 / 2 : ℝ) : ℂ)).re := by
    intro S hS0
    have hstep : ∀ M : ℕ,
        ∑ n ∈ S, (b n).re * (n : ℝ) ^ (-2 : ℝ) *
          (∑ m ∈ Finset.range M, ((3 / 2 : ℝ) * Real.log (n : ℝ)) ^ m / (m.factorial : ℝ)) ≤
          (F ((2 - 3 / 2 : ℝ) : ℂ)).re := by
      intro M
      have hswap : ∑ n ∈ S, (b n).re * (n : ℝ) ^ (-2 : ℝ) *
            (∑ m ∈ Finset.range M, ((3 / 2 : ℝ) * Real.log (n : ℝ)) ^ m / (m.factorial : ℝ)) =
          ∑ m ∈ Finset.range M,
            (∑ n ∈ S, (b n).re * (Real.log (n : ℝ)) ^ m / ((m.factorial : ℝ) * (n : ℝ) ^ 2)) *
              (3 / 2 : ℝ) ^ m := by
        simp_rw [Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun n hn => ?_
        have hn_pos : (0 : ℝ) < n := by
          have : n ≠ 0 := fun h => hS0 (h ▸ hn)
          exact_mod_cast Nat.pos_of_ne_zero this
        rw [mul_pow, show (n : ℝ) ^ (-2 : ℝ) = ((n : ℝ) ^ 2)⁻¹ by
          rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hn_pos.le,
            Real.rpow_natCast]]
        ring
      rw [hswap]
      refine (Finset.sum_le_sum fun m _ => mul_le_mul_of_nonneg_right
        ((finite_sum_le_signedTaylorCoeff_LSeries hb_nn hb_absc m S hS0).trans (hF_coeff_ge m))
        (by positivity)).trans (hval_bound M)
    have htend : Tendsto (fun M : ℕ => ∑ n ∈ S, (b n).re * (n : ℝ) ^ (-2 : ℝ) *
          (∑ m ∈ Finset.range M, ((3 / 2 : ℝ) * Real.log (n : ℝ)) ^ m / (m.factorial : ℝ)))
        atTop (𝓝 (∑ n ∈ S, (b n).re * (n : ℝ) ^ (-(1 / 2 : ℝ)))) := by
      refine tendsto_sum_finset S fun n hn => ?_
      have hn_pos : (0 : ℝ) < n := by
        have : n ≠ 0 := fun h => hS0 (h ▸ hn)
        exact_mod_cast Nat.pos_of_ne_zero this
      have hexp_n : Tendsto (fun M : ℕ => ∑ m ∈ Finset.range M,
            ((3 / 2 : ℝ) * Real.log (n : ℝ)) ^ m / (m.factorial : ℝ))
          atTop (𝓝 (Real.exp ((3 / 2 : ℝ) * Real.log (n : ℝ)))) := by
        have hhs := NormedSpace.expSeries_div_hasSum_exp ((3 / 2 : ℝ) * Real.log (n : ℝ))
        rw [Real.exp_eq_exp_ℝ]
        exact hhs.tendsto_sum_nat
      have hmul := hexp_n.const_mul ((b n).re * (n : ℝ) ^ (-2 : ℝ))
      convert hmul using 2
      rw [mul_comm (3 / 2 : ℝ), ← Real.rpow_def_of_pos hn_pos, mul_assoc, ← Real.rpow_add hn_pos]
      congr 2; ring
    exact le_of_tendsto htend (Eventually.of_forall hstep)
  exact quadratic_LSeries_divergence_contradiction hd heps hχ2 a (F ((2 - 3 / 2 : ℝ) : ℂ)).re
    hS_bound

end

end ZS3Mitsui
