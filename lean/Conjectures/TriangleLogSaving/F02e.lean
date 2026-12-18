import Mathlib.Algebra.QuadraticDiscriminant
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
open intervalIntegral

theorem Conjectures.TriangleLogSaving.F02e : (∀ (ε N θ D C1 C2 a b : ℝ) (Fle Fgt : ℝ → ℂ) (w : ℝ → ℝ),
  0 < ε → ε < 1 / 12 → 16 ≤ N →
  Real.rpow N (-1 / 2 + 3 * ε) ≤ θ → θ ≤ 1 / 8 →
  a ≤ b → 0 ≤ C1 → 0 ≤ C2 → 0 ≤ D →
  D ≤ C2 * N * θ ^ 3 →
  (∀ x ∈ Set.Icc a b, 0 ≤ w x) →
  IntervalIntegrable (fun x : ℝ => ‖Fle x‖ ^ 2 * w x) MeasureTheory.volume a b →
  IntervalIntegrable (fun x : ℝ => ‖Fgt x‖ ^ 2 * w x) MeasureTheory.volume a b →
  IntervalIntegrable (fun x : ℝ => ‖Fle x + Fgt x‖ ^ 2 * w x) MeasureTheory.volume a b →
  IntervalIntegrable (fun x : ℝ => (Fle x * starRingEnd ℂ (Fgt x)).re * w x) MeasureTheory.volume a b →
  |(∫ x in a..b, ‖Fle x‖ ^ 2 * w x) - D| ≤ C1 * N * θ ^ 3 * Real.rpow N (-3 * ε) →
  (∫ x in a..b, ‖Fgt x‖ ^ 2 * w x) ≤ C1 * N * θ ^ 3 * Real.rpow N (-3 * ε) →
  |(∫ x in a..b, ‖Fle x + Fgt x‖ ^ 2 * w x) - D|
    ≤ (2 * C1 + 2 * Real.sqrt (C1 * (C2 + C1))) * N * θ ^ 3 * Real.rpow N (-3 * ε / 2)) := by
  intro ε N θ D C B a b F G w he _ hn ht _ hab hc hb hd hd' hw fi gi _ xi hf hg
  have np : 0 < N := by linarith
  have tp := lt_of_lt_of_le (Real.rpow_pos_of_pos np _) ht
  let U := N*θ^3
  let r := N^(-3*ε/2)
  have up : 0 < U := by unfold U; positivity
  have rp : 0 < r := by unfold r; positivity
  have r1 : r ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by linarith)
  have re : Real.rpow N (-3*ε) = r^2 := by
    unfold r
    rw [← Real.rpow_mul_natCast np.le]
    congr 1
    norm_num
    <;> ring
  let f := fun x => ‖F x‖^2*w x
  let g := fun x => ‖G x‖^2*w x
  let h := fun x => (F x*starRingEnd ℂ (G x)).re*w x
  let I := ∫ x in a..b, f x
  let J := ∫ x in a..b, g x
  let X := ∫ x in a..b, h x
  have quad (t : ℝ) : 0 ≤ I*(t*t) + 2*X*t + J := by
    have e : I*(t*t) + 2*X*t + J =
        ∫ x in a..b, (f x*(t*t) + h x*(2*t) + g x) := by
      rw [integral_add ((fi.mul_const (t*t)).add (xi.mul_const (2*t))) gi,
        integral_add (fi.mul_const _) (xi.mul_const _),integral_mul_const,integral_mul_const]
      unfold I X J f g h
      ring
    rw [e]
    apply integral_nonneg hab
    intro x hx
    have hp := mul_nonneg (sq_nonneg ‖(t:ℂ)*F x+G x‖) (hw x hx)
    rw [← Complex.normSq_eq_norm_sq,Complex.normSq_add,Complex.normSq_eq_norm_sq,
      Complex.normSq_eq_norm_sq,norm_mul,Complex.norm_real,Real.norm_eq_abs,mul_pow,
      sq_abs,mul_assoc,Complex.re_ofReal_mul] at hp
    unfold f g h
    linarith only [hp]
  have cs : X^2 ≤ I*J := by
    have u := discrim_le_zero quad
    unfold discrim at u
    linarith
  have eq : (∫ x in a..b, ‖F x+G x‖^2*w x) = I+J+2*X := by
    have e (x : ℝ) : ‖F x+G x‖^2*w x = f x+g x+2*h x := by
      rw [← Complex.normSq_eq_norm_sq,Complex.normSq_add,Complex.normSq_eq_norm_sq,
        Complex.normSq_eq_norm_sq]
      unfold f g h
      ring
    simp_rw [e]
    rw [integral_add (fi.add gi) (xi.const_mul 2),integral_add fi gi,integral_const_mul]
  rw [re,mul_assoc C N] at hf hg
  change |I-D| ≤ C*U*r^2 at hf
  change J ≤ C*U*r^2 at hg
  rw [mul_assoc B N] at hd'
  change D ≤ B*U at hd'
  have jp : 0 ≤ J := integral_nonneg hab (fun x hx => mul_nonneg (sq_nonneg _) (hw x hx))
  have bound : I ≤ (B+C)*U := by
    nlinarith only [hd',(abs_le.mp hf).2,mul_le_mul_of_nonneg_left
      (show r^2 ≤ 1 by nlinarith) (by positivity : 0 ≤ C*U)]
  have xbound : |X| ≤ Real.sqrt (C*(B+C))*U*r := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [sq_abs,mul_pow,mul_pow,Real.sq_sqrt (by positivity)]
    exact cs.trans ((mul_le_mul bound hg jp (by positivity)).trans_eq (by ring))
  rw [eq]
  change |I+J+2*X-D| ≤ (2*C+2*Real.sqrt (C*(B+C)))*N*θ^3*r
  have er := mul_le_mul_of_nonneg_left (show r^2 ≤ r by nlinarith) (by positivity : 0 ≤ C*U)
  rw [mul_assoc _ N (θ^3)]
  change _ ≤ (2*C+2*Real.sqrt (C*(B+C)))*U*r
  rw [abs_le]
  constructor <;> linarith only [er,jp,hg,(abs_le.mp hf).1,(abs_le.mp hf).2,
    (abs_le.mp xbound).1,(abs_le.mp xbound).2, show 0 ≤ C*U*r by positivity]
