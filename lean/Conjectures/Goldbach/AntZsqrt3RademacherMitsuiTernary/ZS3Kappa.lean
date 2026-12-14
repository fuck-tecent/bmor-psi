import Mathlib
import Conjectures.Goldbach.AntZsqrt3RademacherMitsuiTernary.ZS3Arithmetic
import Conjectures.Goldbach.AntZsqrt3RademacherMitsuiTernary.ZS3Characters
import Conjectures.Goldbach.AntZsqrt3RademacherMitsuiTernary.ZS3HeckeL1a
import Conjectures.Goldbach.AntZsqrt3RademacherMitsuiTernary.ZS3HeckeL1b
import Conjectures.Goldbach.AntZsqrt3RademacherMitsuiTernary.ZS3HeckeL2
import Conjectures.Goldbach.AntZsqrt3RademacherMitsuiTernary.ZS3KappaArith

/-!
# ZS3Kappa: the genus character `κ = (1 : QChar 1, true, 0)` and its Hecke L-function

Bridge part of HECKE_DESIGN 3.3: identifies the Hecke L-function `qLFunction (1 : QChar 1) true 0`
of ZS3HeckeL2 with `kappaL = L(·, χ₋₄) L(·, χ₋₃)` of ZS3KappaArith on the half-plane
`1 / 2 < Re s`. Everything of HECKE_DESIGN 3.3 that does not mention `qDirCoeff` / `qLFunction`
(`chi4`, `chi3`, `qSignCount`, `kappaCoeff`, `qSignCount_eq_kappaCoeff`, `kappaL`, ...) lives in
ZS3KappaArith. Namespace `ZS3Mitsui`.

## PUBLIC DECLARATIONS (exact statements)

Blueprint statements (names and statements exactly as in HECKE_DESIGN 3.3):
* `qDirCoeff_kappa (n : ℕ) : qDirCoeff (1 : QChar 1) true 0 n = qSignCount n`
* `LSeries_qDirCoeff_kappa {s : ℂ} (hs : 1 < s.re) :
    LSeries (qDirCoeff (1 : QChar 1) true 0) s = chi4.LFunction s * chi3.LFunction s`
* `qLFunction_kappa_eq {s : ℂ} (hs : 1 / 2 < s.re) :
    qLFunction (1 : QChar 1) true 0 s = chi4.LFunction s * chi3.LFunction s`
* `qLFunction_kappa_one_ne_zero : qLFunction (1 : QChar 1) true 0 1 ≠ 0`

Extras (not in the blueprint; phrased with the wrapper `kappaL`, RECONCILE item 7):
* `psiChar_kappa {z : ZS3} (hz : z ≠ 0) : psiChar (1 : QChar 1) true 0 z = ((sgnN z : ℤ) : ℂ)`
* `qCharEval_one_modOne_eta : qCharEval (1 : QChar 1) eta = 1`
* `LSeriesSummable_qDirCoeff_kappa {s : ℂ} (hs : 1 < s.re) :
    LSeriesSummable (qDirCoeff (1 : QChar 1) true 0) s`
* `LSeries_qDirCoeff_kappa_eq_kappaL {s : ℂ} (hs : 1 < s.re) :
    LSeries (qDirCoeff (1 : QChar 1) true 0) s = kappaL s`
* `qLFunction_kappa_analyticAt {s : ℂ} (hs : 1 / 2 < s.re) :
    AnalyticAt ℂ (qLFunction (1 : QChar 1) true 0) s`
* `qLFunction_kappa_eq_kappaL {s : ℂ} (hs : 1 / 2 < s.re) :
    qLFunction (1 : QChar 1) true 0 s = kappaL s`
* `qLFunction_kappa_one : qLFunction (1 : QChar 1) true 0 1 = kappaL 1`
* `qLFunction_kappa_im {x : ℝ} (hx : 1 / 2 < x) :
    (qLFunction (1 : QChar 1) true 0 (x : ℂ)).im = 0`
* `qLFunction_kappa_re_pos {x : ℝ} (hx : 1 ≤ x) :
    0 < (qLFunction (1 : QChar 1) true 0 (x : ℂ)).re`
* `qLFunction_kappa_one_pos :
    0 < (qLFunction (1 : QChar 1) true 0 1).re ∧ (qLFunction (1 : QChar 1) true 0 1).im = 0`

## DEVIATIONS FROM THE BLUEPRINT (HECKE_DESIGN 3.3)

* None in the four blueprint statements. The declarations listed under Extras are additional.
-/

namespace ZS3Mitsui

open Complex

noncomputable section

/-- For `z ≠ 0` the genus character is the sign of the norm. -/
lemma psiChar_kappa {z : ZS3} (hz : z ≠ 0) :
    psiChar (1 : QChar 1) true 0 z = ((sgnN z : ℤ) : ℂ) := by
  rw [psiChar_true, psiChar_one_false_zero one_ne_zero hz, if_pos isCoprime_one_right, mul_one]

lemma qCharEval_one_modOne_eta : qCharEval (1 : QChar 1) eta = 1 := by
  rw [qCharEval_one_apply, if_pos (isCoprime_eta 1)]

lemma qDirCoeff_kappa (n : ℕ) : qDirCoeff (1 : QChar 1) true 0 n = qSignCount n := by
  unfold qDirCoeff qSignCount
  refine Finset.sum_congr rfl fun z hz => ?_
  exact psiChar_kappa (mem_qRepNormSet.mp hz).1.ne_zero

lemma LSeriesSummable_qDirCoeff_kappa {s : ℂ} (hs : 1 < s.re) :
    LSeriesSummable (qDirCoeff (1 : QChar 1) true 0) s :=
  LSeriesSummable_of_eq_qSignCount qDirCoeff_kappa hs

lemma LSeries_qDirCoeff_kappa {s : ℂ} (hs : 1 < s.re) :
    LSeries (qDirCoeff (1 : QChar 1) true 0) s = chi4.LFunction s * chi3.LFunction s :=
  LSeries_eq_of_eq_qSignCount qDirCoeff_kappa hs

lemma LSeries_qDirCoeff_kappa_eq_kappaL {s : ℂ} (hs : 1 < s.re) :
    LSeries (qDirCoeff (1 : QChar 1) true 0) s = kappaL s := by
  rw [kappaL_apply]; exact LSeries_qDirCoeff_kappa hs

lemma qLFunction_kappa_analyticAt {s : ℂ} (hs : 1 / 2 < s.re) :
    AnalyticAt ℂ (qLFunction (1 : QChar 1) true 0) s :=
  qLFunction_analyticAt_half one_ne_zero (Or.inr rfl) qCharEval_one_modOne_eta hs

/-- Identity theorem on the half-plane `1 / 2 < Re s`. -/
theorem qLFunction_kappa_eq_kappaL {s : ℂ} (hs : 1 / 2 < s.re) :
    qLFunction (1 : QChar 1) true 0 s = kappaL s := by
  have hf : AnalyticOnNhd ℂ (qLFunction (1 : QChar 1) true 0) {w : ℂ | 1 / 2 < w.re} :=
    fun w hw => qLFunction_kappa_analyticAt hw
  have hg : AnalyticOnNhd ℂ kappaL {w : ℂ | 1 / 2 < w.re} := fun w _ => kappaL_analyticAt w
  have hU : IsPreconnected {w : ℂ | 1 / 2 < w.re} :=
    (convex_halfSpace_re_gt (1 / 2 : ℝ)).isPreconnected
  have h2 : (2 : ℂ) ∈ {w : ℂ | 1 / 2 < w.re} := by
    simp only [Set.mem_setOf_eq, Complex.re_ofNat]; norm_num
  have hopen : IsOpen {w : ℂ | 1 < w.re} := isOpen_lt continuous_const Complex.continuous_re
  have h2' : (2 : ℂ) ∈ {w : ℂ | 1 < w.re} := by
    simp only [Set.mem_setOf_eq, Complex.re_ofNat]; norm_num
  have hev : qLFunction (1 : QChar 1) true 0 =ᶠ[nhds (2 : ℂ)] kappaL := by
    filter_upwards [hopen.mem_nhds h2'] with w hw
    rw [qLFunction_eq_LSeries one_ne_zero (1 : QChar 1) true 0 hw]
    exact LSeries_qDirCoeff_kappa_eq_kappaL hw
  exact hf.eqOn_of_preconnected_of_eventuallyEq hg hU h2 hev hs

theorem qLFunction_kappa_eq {s : ℂ} (hs : 1 / 2 < s.re) :
    qLFunction (1 : QChar 1) true 0 s = chi4.LFunction s * chi3.LFunction s := by
  rw [qLFunction_kappa_eq_kappaL hs, kappaL_apply]

lemma qLFunction_kappa_one : qLFunction (1 : QChar 1) true 0 1 = kappaL 1 :=
  qLFunction_kappa_eq_kappaL (by simp only [Complex.one_re]; norm_num)

theorem qLFunction_kappa_one_ne_zero : qLFunction (1 : QChar 1) true 0 1 ≠ 0 := by
  rw [qLFunction_kappa_one]; exact kappaL_one_ne_zero

lemma qLFunction_kappa_im {x : ℝ} (hx : 1 / 2 < x) :
    (qLFunction (1 : QChar 1) true 0 (x : ℂ)).im = 0 := by
  rw [qLFunction_kappa_eq_kappaL (by simpa using hx)]
  exact kappaL_im (by linarith)

lemma qLFunction_kappa_re_pos {x : ℝ} (hx : 1 ≤ x) :
    0 < (qLFunction (1 : QChar 1) true 0 (x : ℂ)).re := by
  rw [qLFunction_kappa_eq_kappaL (by simp only [Complex.ofReal_re]; linarith)]
  exact kappaL_re_pos hx

lemma qLFunction_kappa_one_pos :
    0 < (qLFunction (1 : QChar 1) true 0 1).re ∧ (qLFunction (1 : QChar 1) true 0 1).im = 0 := by
  rw [qLFunction_kappa_one]; exact kappaL_one_pos

end

end ZS3Mitsui
