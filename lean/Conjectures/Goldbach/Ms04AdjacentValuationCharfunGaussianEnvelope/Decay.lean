import Mathlib
import Conjectures.Goldbach.Ms04AdjacentValuationCharfunGaussianEnvelope.Chord

namespace Sesame7.Envelope
noncomputable section

def mix (p : ℝ) (u v : ℂ) : ℂ :=
  ((1 - 2/p : ℝ) : ℂ) + ((1/p : ℝ) : ℂ)*(u+v)

lemma envelope {p s t : ℝ} (hp : 5 ≤ p) (hs : |s| ≤ Real.pi) (ht : |t| ≤ Real.pi)
    {u v : ℂ} (hu : ‖u‖ ≤ 1) (hv : ‖v‖ ≤ 1)
    (su : ‖phase s-1‖ ≤ 2*‖u-1‖) (tv : ‖phase t-1‖ ≤ 2*‖v-1‖) :
    ‖mix p u v‖ ≤ Real.exp (-(D/4) * (s^2+t^2) / p) := by
  have hpos : 0 < p := by linarith
  let r := 1 / p
  have hr : 0 < r := by unfold r; positivity
  have ha : 1 ≤ 2 * (1-2*r) := by
    have zr : r ≤ 1/5 := (div_le_div_iff₀ hpos (by norm_num : (0:ℝ)<5)).mpr (by linarith)
    linarith
  have q : ‖mix p u v‖^2 = (1-2*r)^2 + r^2*‖u+v‖^2 +
      2*(1-2*r)*r*(u.re+v.re) := by
    rw [mix,show 2/p = 2*r by unfold r; ring,
      ← Complex.normSq_eq_norm_sq,Complex.normSq_add,Complex.normSq_ofReal,
      Complex.normSq_mul,Complex.normSq_ofReal,Complex.normSq_eq_norm_sq,
      Complex.re_ofReal_mul,Complex.conj_re,Complex.re_ofReal_mul,Complex.add_re]
    unfold r
    ring
  have hsum : ‖u+v‖ ≤ 2 := (norm_add_le u v).trans (by linarith)
  have gap : D*(s^2+t^2)/2 ≤ 2-(u.re+v.re) := by
    linarith only [bound hs hu su,bound ht hv tv]
  have h1 : D*(s^2+t^2)/2 ≤ 2*(1-2*r)*(2-(u.re+v.re)) :=
    gap.trans (le_mul_of_one_le_left
      ((show 0 ≤ D*(s^2+t^2)/2 by have := Dpos; positivity).trans gap) ha)
  have h2 := mul_le_mul_of_nonneg_left h1 hr.le
  have h3 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hsum 2)
    (sq_nonneg r)
  apply le_of_sq_le_sq _ (Real.exp_pos _).le
  rw [sq (Real.exp _), ← Real.exp_add]
  apply le_trans _ (Real.add_one_le_exp _)
  rw [show -(D/4) * (s^2+t^2) / p = -(D/4)*(s^2+t^2)*r by unfold r; ring]
  linarith only [q,h2,h3]

lemma alt {p : ℝ} (hp : 2 ≤ p) (z w : ℂ) :
    ((1 - 2/p : ℝ) : ℂ) + ((1 - 1/p : ℝ) : ℂ)*(z/((p:ℂ)-z) + w/((p:ℂ)-w)) =
      mix p (adj p z) (adj p w) := by
  have h : (p:ℂ) ≠ 0 := by exact_mod_cast (show p ≠ 0 by linarith)
  rw [mix,adj,adj,Complex.ofReal_sub,Complex.ofReal_sub,Complex.ofReal_div,
    Complex.ofReal_div]
  push_cast
  have e : (1:ℂ)-1/p = 1/p*((p:ℂ)-1) := by field_simp
  rw [e]
  ring

lemma close {p : ℝ} (hp : 2 ≤ p) (s t : ℝ) :
    ‖mix p (adj p (phase s)) (adj p (phase t)) - mix p (phase s) (phase t)‖ ≤
      4 / (p*(p-1)) := by
  have hp' : 0 < p := by linarith
  have he (u v : ℂ) : mix p (adj p u) (adj p v) - mix p u v =
      ((1/p : ℝ) : ℂ) * ((adj p u-u)+(adj p v-v)) := by unfold mix; ring
  rw [he,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  exact le_trans (mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans
    (add_le_add (contract hp (unit s)).2.1 (contract hp (unit t)).2.1))
    (by positivity : (0:ℝ) ≤ 1/p)) (le_of_eq (by rw [← div_div]; ring))

end
end Sesame7.Envelope
