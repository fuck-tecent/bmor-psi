import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
open intervalIntegral

theorem Conjectures.TriangleLogSaving.F02d : (∀ (ε A N CΦ wmax a Ilen y y' : ℝ) (Φhat : ℝ → ℂ) (w : ℝ → ℝ),
  0 < ε → ε < 1 / 4 → 12 ≤ ε * A → 2 ≤ N →
  0 ≤ CΦ → 0 ≤ wmax → 0 ≤ Ilen →
  Real.rpow N (-1 + 2 * ε) ≤ |y - y'| →
  (∀ u : ℝ, ‖Φhat u‖ ≤ CΦ * Real.rpow (1 + |u|) (-A)) →
  (∀ x : ℝ, |w x| ≤ wmax) →
  IntervalIntegrable
    (fun x : ℝ => Φhat (N * (y - x)) * starRingEnd ℂ (Φhat (N * (y' - x))) * (w x : ℂ))
    MeasureTheory.volume a (a + Ilen) →
  ‖∫ x in a..(a + Ilen),
      Φhat (N * (y - x)) * starRingEnd ℂ (Φhat (N * (y' - x))) * (w x : ℂ)‖
    ≤ CΦ ^ 2 * wmax * Real.rpow 2 (A + 2) * Real.rpow N (-1 - 2 * ε * A)) := by
  intro ε A N C W a L y z F w he he' hea hn hc hw hl hsep hf hwin hint
  have pn : 0 < N := by linarith
  have pa : 2 ≤ A := by nlinarith
  let b := a+L
  have ab : a ≤ b := by unfold b;linarith
  let K := fun (u x : ℝ) => 1/(1+|N*(u-x)|)^2
  have kp (u x : ℝ) : 0 ≤ K u x := by unfold K; positivity
  have kc (u : ℝ) : Continuous (K u) := by
    unfold K
    exact continuous_const.div (show Continuous (fun x : ℝ => (1+|N*(u-x)|)^2) by fun_prop)
      (fun x => by change (1+|N*(u-x)|)^2 ≠ 0; positivity)
  have area (u : ℝ) : (∫ x in a..b, K u x) ≤ 2/N := by
    let c := min a u
    let d := max b u
    have cu : c ≤ u := min_le_right _ _
    have ud : u ≤ d := le_max_right _ _
    have left : (∫ x in c..u, K u x) ≤ 1/N := by
      let g := fun x => (1/N)/(1+N*(u-x))
      have h (x : ℝ) (hx : x ∈ Set.uIcc c u) : HasDerivAt g (K u x) x := by
        rw [Set.uIcc_of_le cu] at hx
        have p : 0 ≤ N*(u-x) := mul_nonneg pn.le (sub_nonneg.mpr hx.2)
        have t := (hasDerivAt_const x (1/N)).div
          ((((hasDerivAt_id' x).const_sub u).const_mul N).const_add 1)
          (by linarith : 1+N*(u-x) ≠ 0)
        unfold g K
        rw [abs_of_nonneg p]
        convert t using 1
        field_simp
        <;> ring
      rw [integral_eq_sub_of_hasDerivAt h ((kc u).intervalIntegrable _ _)]
      have p : 0 ≤ g c := by
        have h := sub_nonneg.mpr cu
        unfold g
        positivity
      rw [show g u = 1/N by simp [g]]
      exact sub_le_self _ p
    have right : (∫ x in u..d, K u x) ≤ 1/N := by
      let g := fun x => (-1/N)/(1+N*(x-u))
      have h (x : ℝ) (hx : x ∈ Set.uIcc u d) : HasDerivAt g (K u x) x := by
        rw [Set.uIcc_of_le ud] at hx
        have p : 0 ≤ N*(x-u) := mul_nonneg pn.le (sub_nonneg.mpr hx.1)
        have t := (hasDerivAt_const x (-1/N)).div
          ((((hasDerivAt_id' x).sub_const u).const_mul N).const_add 1)
          (by linarith : 1+N*(x-u) ≠ 0)
        unfold g K
        rw [show N*(u-x) = -(N*(x-u)) by ring,abs_neg,abs_of_nonneg p]
        convert t using 1
        field_simp
        <;> ring
      rw [integral_eq_sub_of_hasDerivAt h ((kc u).intervalIntegrable _ _)]
      have p : g d ≤ 0 := div_nonpos_of_nonpos_of_nonneg
        (div_nonpos_of_nonpos_of_nonneg (by norm_num) pn.le)
        (add_nonneg zero_le_one (mul_nonneg pn.le (sub_nonneg.mpr ud)))
      rw [show g u = -1/N by simp [g],neg_div]
      linarith
    have h := integral_mono_interval (μ:=MeasureTheory.volume) (min_le_left a u) ab (le_max_left b u)
      (Filter.Eventually.of_forall (kp u)) ((kc u).intervalIntegrable _ _)
    rw [← integral_add_adjacent_intervals ((kc u).intervalIntegrable c u)
      ((kc u).intervalIntegrable u d)] at h
    exact h.trans ((add_le_add left right).trans_eq (by ring))
  let R := (2:ℝ)^A * N^(-(2*ε*A))
  have pr : 0 ≤ R := by unfold R; positivity
  have near (u x : ℝ) : ‖F (N*(u-x))‖ ≤ C*K u x := by
    refine (hf _).trans (mul_le_mul_of_nonneg_left ?_ hc)
    unfold K
    have h := Real.rpow_le_rpow_of_exponent_le (show 1 ≤ 1+|N*(u-x)| by exact le_add_of_nonneg_right (abs_nonneg _))
      (show -A ≤ -((2:ℕ):ℝ) by norm_num;linarith)
    rw [Real.rpow_neg (by positivity) (↑(2:ℕ)),Real.rpow_natCast,← one_div] at h
    exact h
  have far (u x : ℝ) (h : N^(2*ε)/2 ≤ |N*(u-x)|) : ‖F (N*(u-x))‖ ≤ C*R := by
    refine (hf _).trans (mul_le_mul_of_nonneg_left ?_ hc)
    refine (Real.rpow_le_rpow_of_nonpos (by positivity : 0 < N^(2*ε)/2)
      (by linarith : N^(2*ε)/2 ≤ 1+|N*(u-x)|) (by linarith : -A ≤ 0)).trans_eq ?_
    unfold R
    rw [Real.div_rpow (by positivity) (by norm_num),← Real.rpow_mul pn.le,
      Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2) A,div_inv_eq_mul,
      show 2*ε*(-A) = -(2*ε*A) by ring,mul_comm]
  let D := C^2 * W * R
  have pd : 0 ≤ D := by unfold D;positivity
  have point (x : ℝ) :
      ‖F (N*(y-x))*starRingEnd ℂ (F (N*(z-x)))*(w x:ℂ)‖ ≤ D*(K y x+K z x) := by
    have e : N^(2*ε) ≤ |N*(y-x)| + |N*(z-x)| := by
      change N^(-1+2*ε) ≤ |y-z| at hsep
      have h := mul_le_mul_of_nonneg_left hsep pn.le
      rw [show -1+2*ε = 2*ε-1 by ring,Real.rpow_sub_one pn.ne',mul_div_cancel₀ _ pn.ne'] at h
      have u := abs_sub (N*(y-x)) (N*(z-x))
      rw [show N*(y-x) - N*(z-x) = N*(y-z) by ring,abs_mul] at u
      rw [abs_of_pos pn] at u
      exact h.trans u
    rw [norm_mul,norm_mul,Complex.norm_conj,Complex.norm_real,Real.norm_eq_abs]
    rcases le_total (N^(2*ε)/2) |N*(y-x)| with h|h
    · refine (mul_le_mul (mul_le_mul (far y x h) (near z x) (norm_nonneg _) (by positivity))
        (hwin x) (abs_nonneg _) (mul_nonneg (by positivity) (mul_nonneg hc (kp z x)))).trans ?_
      exact (le_of_eq (show C*R*(C*K z x)*W = D*K z x by unfold D;ring)).trans
        (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (kp y x)) pd)
    · refine (mul_le_mul (mul_le_mul (near y x) (far z x (by linarith)) (norm_nonneg _)
        (mul_nonneg hc (kp y x))) (hwin x) (abs_nonneg _)
        (mul_nonneg (mul_nonneg hc (kp y x)) (by positivity))).trans ?_
      exact (le_of_eq (show C*K y x*(C*R)*W = D*K y x by unfold D;ring)).trans
        (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (kp z x)) pd)
  refine (norm_integral_le_integral_norm ab).trans ?_
  refine (integral_mono_on ab hint.norm (((kc y).intervalIntegrable a b).add
    ((kc z).intervalIntegrable a b) |>.const_mul D) (fun x _ => point x)).trans ?_
  rw [integral_const_mul,integral_add ((kc y).intervalIntegrable a b) ((kc z).intervalIntegrable a b)]
  refine (mul_le_mul_of_nonneg_left (add_le_add (area y) (area z)) pd).trans_eq ?_
  unfold D R
  change _ = C^2*W*(2:ℝ)^(A+2)*N^(-1-2*ε*A)
  rw [Real.rpow_add (by norm_num : (0:ℝ) < 2),Real.rpow_two,sub_eq_add_neg,
    Real.rpow_add pn,Real.rpow_neg_one]
  ring
