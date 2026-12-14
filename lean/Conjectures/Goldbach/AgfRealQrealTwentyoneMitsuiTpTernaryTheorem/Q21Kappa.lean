import Mathlib
import Conjectures.Goldbach.AgfRealQrealTwentyoneMitsuiTpTernaryTheorem.Q21Arithmetic
import Conjectures.Goldbach.AgfRealQrealTwentyoneMitsuiTpTernaryTheorem.Q21Characters
import Conjectures.Goldbach.AgfRealQrealTwentyoneMitsuiTpTernaryTheorem.Q21HeckeL1a
import Conjectures.Goldbach.AgfRealQrealTwentyoneMitsuiTpTernaryTheorem.Q21HeckeL1b
import Conjectures.Goldbach.AgfRealQrealTwentyoneMitsuiTpTernaryTheorem.Q21HeckeL2
import Conjectures.Goldbach.AgfRealQrealTwentyoneMitsuiTpTernaryTheorem.Q21KappaArith

-- Apache-2.0. Adapted for the totally positive ternary theorem in discriminant 21.
-- Adapted from jiazhenz026, goldbach-proofs, AntZsqrt3RademacherMitsuiTernary,
-- revision b14ada53228d59e2661e74f85d35b9da774ed4db.
-- Adapted from zc635, goldbach-proofs, AntQgold5RademacherMitsuiObstructionFreeTernary,
-- revision af7eef3704114b0076e335a928102ff6200cab17.

namespace Q21Mitsui

open Complex

noncomputable section

lemma psiChar_kappa {z : Q21} (hz : z ≠ 0) :
    psiChar (1 : QChar 1) true 0 z = ((sgnN z : ℤ) : ℂ) := by
  rw [psiChar_true, psiChar_one_false_zero one_ne_zero hz, ite_eq_left isCoprime_one_right, mul_one]

lemma qCharEval_one_modOne_eta : qCharEval (1 : QChar 1) eta = 1 := by
  rw [qCharEval_one_apply, ite_eq_left (isCoprime_eta 1)]

lemma qDirCoeff_kappa (n : ℕ) : qDirCoeff (1 : QChar 1) true 0 n = qSignCount n := by
  unfold qDirCoeff qSignCount
  refine Finset.sum_congr rfl fun z hz => ?_
  exact psiChar_kappa (mem_qRepNormSet.mp hz).1.ne_zero

lemma LSeriesSummable_qDirCoeff_kappa {s : ℂ} (hs : 1 < s.re) :
    LSeriesSummable (qDirCoeff (1 : QChar 1) true 0) s :=
  LSeriesSummable_of_eq_qSignCount qDirCoeff_kappa hs

lemma LSeries_qDirCoeff_kappa {s : ℂ} (hs : 1 < s.re) :
    LSeries (qDirCoeff (1 : QChar 1) true 0) s = chi7.LFunction s * chi3.LFunction s :=
  LSeries_eq_of_eq_qSignCount qDirCoeff_kappa hs

lemma LSeries_qDirCoeff_kappa_eq_kappaL {s : ℂ} (hs : 1 < s.re) :
    LSeries (qDirCoeff (1 : QChar 1) true 0) s = kappaL s := by
  rw [kappaL_apply]; exact LSeries_qDirCoeff_kappa hs

lemma qLFunction_kappa_analyticAt {s : ℂ} (hs : 1 / 2 < s.re) :
    AnalyticAt ℂ (qLFunction (1 : QChar 1) true 0) s :=
  qLFunction_analyticAt_half one_ne_zero (Or.inr rfl) qCharEval_one_modOne_eta hs

theorem qLFunction_kappa_eq_kappaL {s : ℂ} (hs : 1 / 2 < s.re) :
    qLFunction (1 : QChar 1) true 0 s = kappaL s := by
  have hf : AnalyticOnNhd ℂ (qLFunction (1 : QChar 1) true 0) {w : ℂ | 1 / 2 < w.re} :=
    fun w hw => qLFunction_kappa_analyticAt hw
  have hg : AnalyticOnNhd ℂ kappaL {w : ℂ | 1 / 2 < w.re} := fun w _ => kappaL_analyticAt w
  have hU : IsPreconnected {w : ℂ | 1 / 2 < w.re} :=
    (convex_halfSpace_re_gt (1 / 2 : ℝ)).isPreconnected
  have h2 : (2 : ℂ) ∈ {w : ℂ | 1 / 2 < w.re} := by
    simp only [Set.mem_ofPred_eq, Complex.re_ofNat]; norm_num
  have hopen : IsOpen {w : ℂ | 1 < w.re} := isOpen_lt continuous_const Complex.continuous_re
  have h2' : (2 : ℂ) ∈ {w : ℂ | 1 < w.re} := by
    simp only [Set.mem_ofPred_eq, Complex.re_ofNat]; norm_num
  have hev : qLFunction (1 : QChar 1) true 0 =ᶠ[nhds (2 : ℂ)] kappaL := by
    filter_upwards [hopen.mem_nhds h2'] with w hw
    rw [qLFunction_eq_LSeries one_ne_zero (1 : QChar 1) true 0 hw]
    exact LSeries_qDirCoeff_kappa_eq_kappaL hw
  exact hf.eqOn_of_preconnected_of_eventuallyEq hg hU h2 hev hs

theorem qLFunction_kappa_eq {s : ℂ} (hs : 1 / 2 < s.re) :
    qLFunction (1 : QChar 1) true 0 s = chi7.LFunction s * chi3.LFunction s := by
  rw [qLFunction_kappa_eq_kappaL hs, kappaL_apply]

lemma qLFunction_kappa_one : qLFunction (1 : QChar 1) true 0 1 = kappaL 1 :=
  qLFunction_kappa_eq_kappaL (by simp only [Complex.one_re]; norm_num)

theorem qLFunction_kappa_one_ne_zero : qLFunction (1 : QChar 1) true 0 1 ≠ 0 := by
  rw [qLFunction_kappa_one]; exact kappaL_one_ne_zero

lemma qLFunction_kappa_im {x : ℝ} (hx : 1 / 2 < x) :
    (qLFunction (1 : QChar 1) true 0 (x : ℂ)).im = 0 := by
  rw [qLFunction_kappa_eq_kappaL (by simpa using hx)]
  exact kappaL_im (by linarith)

set_option maxHeartbeats 800000 in
lemma qLFunction_kappa_re_pos {x : ℝ} (hx : 1 ≤ x) :
    0 < (qLFunction (1 : QChar 1) true 0 (x : ℂ)).re := by
  rw [qLFunction_kappa_eq_kappaL (by simp only [Complex.ofReal_re]; linarith)]
  exact kappaL_re_pos (x := x) hx

lemma qLFunction_kappa_one_pos :
    0 < (qLFunction (1 : QChar 1) true 0 1).re ∧ (qLFunction (1 : QChar 1) true 0 1).im = 0 := by
  rw [qLFunction_kappa_one]; exact kappaL_one_pos

end

end Q21Mitsui
