import Conjectures.Goldbach.AnfCesaroMossinghoffTrudgianOscillation.Basic
import Conjectures.Goldbach.AnfCesaroMossinghoffTrudgianOscillation.ExpInitial
import Conjectures.Goldbach.AnfCesaroMossinghoffTrudgianOscillation.ExpDouble

/-! Certified fixed-point cosine and negative phase. No sign assumption on the
target angle is needed. The input integer bounds the evaluation argument. -/

noncomputable section
namespace CesOsc.Fixed
open ExpEval

private theorem cosFinal (k z : ℕ) (y : ℝ) (hz : z ≤ S k + S k)
    (he : |(z : ℝ) - S k * (1 - y)| ≤ (2:ℝ)^132) :
    |v k (S k) (S k + S k - z) - y| ≤ (2:ℝ)^132 / S k := by
  have hs := cast_S_pos k
  rw [v, Nat.cast_sub hz, Nat.cast_add]
  rw [show (((S k : ℝ) + S k - z) - S k) / S k - y =
    -((z : ℝ) - S k * (1-y)) / S k by field_simp; ring]
  rw [abs_div, abs_neg, abs_of_pos hs]
  exact div_le_div_of_nonneg_right he hs.le

theorem cosNat_bound (k x : ℕ) (hx : (x : ℝ) / S k ≤ 65536) :
    |v k (S k) (cosNat k x) - Real.cos ((x : ℝ) / S k)| ≤ (2:ℝ)^132 / S k := by
  obtain ⟨hz,he⟩ := initial_bounds k x hx
  have b := iter_bounds k (cosInitial k x) 64 (smallAngle k x)
    (hz.trans (Nat.le_add_right _ _))
  have hy : (2:ℝ)^64 * smallAngle k x = (x : ℝ) / S k := by
    unfold smallAngle
    field_simp
  rw [hy] at b
  refine cosFinal k _ _ b.1 ?_
  linarith [b.2]

theorem cosNat_bound_of_near (k x : ℕ) {y ε : ℝ}
    (hx : (x : ℝ) / S k ≤ 65536) (he : |(x : ℝ) / S k - y| ≤ ε) :
    |v k (S k) (cosNat k x) - Real.cos y| ≤ (2:ℝ)^132 / S k + ε := by
  refine (abs_sub_le _ (Real.cos ((x : ℝ) / S k)) _).trans ?_
  exact add_le_add (cosNat_bound _ _ hx) ((Real.abs_cos_sub_cos_le _ _).trans he)

theorem phNeg_bound (k h x : ℕ) {u y ε : ℝ}
    (hx : (x : ℝ) / S k ≤ 30000)
    (he : |(x : ℝ) / S k - u * y| ≤ ε)
    (hh : |Real.pi / 2 - (h : ℝ) / S k| ≤ 10000 / S k) :
    ‖cv k (S k) (phNeg k h x) - ph (-u) y‖ ≤ 2*ε + (2:ℝ)^134 / S k := by
  have hs : (1 : ℝ) ≤ S k := by exact_mod_cast S_pos k
  have hp := cast_S_pos k
  have hbound : ((x+h : ℕ) : ℝ) / S k ≤ 65536 := by
    rw [Nat.cast_add, add_div]
    have hdiv : (10000 : ℝ) / S k ≤ 10000 := div_le_self (by norm_num) hs
    linarith [(abs_le.mp hh).1, Real.pi_lt_four]
  have hplus : |((x+h : ℕ) : ℝ) / S k - (u*y + Real.pi/2)| ≤ ε + 10000 / S k := by
    rw [Nat.cast_add, add_div, add_sub_add_comm]
    exact (abs_add_le _ _).trans (add_le_add he ((abs_sub_comm _ _).le.trans hh))
  have hr := cosNat_bound_of_near k x (by linarith : (x:ℝ) / S k ≤ 65536) he
  have hi := cosNat_bound_of_near k (x+h) hbound hplus
  rw [Real.cos_add_pi_div_two] at hi
  apply (Complex.norm_le_abs_re_add_abs_im _).trans
  rw [Complex.sub_re, Complex.sub_im, cv_re, cv_im, phNeg, ph, neg_mul,
    Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, Real.cos_neg, Real.sin_neg]
  refine (add_le_add hr hi).trans ?_
  field_simp
  linarith

end CesOsc.Fixed
