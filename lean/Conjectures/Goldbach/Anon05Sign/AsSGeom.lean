import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.LinearCombination

noncomputable section
open Real Finset
namespace Conjectures.Goldbach.Anon05Sign_aux

def asTaylor (ξ w : ℂ) (d : ℕ) : ℂ := ξ * (-(1 / w)) ^ d
def asCoeff (r : ℕ) (ξ w : ℂ) (j : Fin r) : ℝ :=
  -(asTaylor ξ w (j.val+1)).re / (2 * Real.pi) / (j.val+1)

theorem as_proj_pair {w : ℂ} (hw : w ≠ 0) (hang : ‖w‖ / 2 ≤ |w.im|) (y : ℂ) :
    ‖y * (-w)‖ / 8 ≤ |(y * (-w)).re| ∨ ‖y‖ / 8 ≤ |y.re| := by
  by_contra! h
  have hm : |y.im| * |w.im| ≤ |(y * (-w)).re| + |y.re| * |w.re| := by
    rw [←abs_mul, ←abs_mul]
    conv_lhs => rw [show y.im * w.im = (y * (-w)).re + y.re * w.re by
      simp only [Complex.mul_re, Complex.neg_re, Complex.neg_im]; ring]
    exact abs_add_le _ _
  obtain ⟨h1,h2⟩ := h
  rw [norm_mul, norm_neg] at h1
  have hw' : 0 < ‖w‖ := norm_pos_iff.mpr hw
  nlinarith only [h1, hm, mul_nonneg (norm_nonneg y) hw'.le,
    mul_le_mul_of_nonneg_left hang (abs_nonneg y.im),
    mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm w) (abs_nonneg y.re),
    mul_le_mul_of_nonneg_right (Complex.norm_le_abs_re_add_abs_im y) hw'.le,
    mul_lt_mul_of_pos_right h2 hw']

theorem as_good_pair {w : ℂ} (hw : w ≠ 0) (hang : ‖w‖ / 2 ≤ |w.im|) (ξ : ℂ) (m : ℕ) :
    ‖asTaylor ξ w m‖ / 8 ≤ |(asTaylor ξ w m).re| ∨
    ‖asTaylor ξ w (m+1)‖ / 8 ≤ |(asTaylor ξ w (m+1)).re| := by
  have he : asTaylor ξ w (m+1) * (-w) = asTaylor ξ w m := by
    unfold asTaylor
    rw [pow_succ, ←mul_assoc, mul_assoc _ (-(1/w)), neg_mul_neg, one_div, inv_mul_cancel₀ hw, mul_one]
  simpa only [he] using as_proj_pair hw hang (asTaylor ξ w (m+1))

theorem as_good_window {w : ℂ} (hw : w ≠ 0) (hang : ‖w‖ / 2 ≤ |w.im|) (ξ : ℂ)
    {l r : ℕ} (hr : 4*l ≤ r) :
    ∃ S : Finset (Fin r), S.card = l/2 ∧ ∀ j ∈ S, 3*l ≤ j.val ∧ j.val < 4*l ∧
      ‖asTaylor ξ w (j.val+1)‖ / 8 ≤ |(asTaylor ξ w (j.val+1)).re| := by
  classical
  let ok (j : ℕ) := ‖asTaylor ξ w (j+1)‖ / 8 ≤ |(asTaylor ξ w (j+1)).re|
  have he (i : Fin (l/2)) : ∃ j : Fin r, 3*l+2*i.val ≤ j.val ∧ j.val ≤ 3*l+2*i.val+1 ∧ ok j.val := by
    rcases as_good_pair hw hang ξ (3*l+2*i.val+1) with h|h
    · exact ⟨⟨3*l+2*i.val,by omega⟩,by simp,by simp,h⟩
    · exact ⟨⟨3*l+2*i.val+1,by omega⟩,by simp,by simp,h⟩
  choose f hf using he
  have hi : Function.Injective f := by
    intro i j e
    have h := hf i
    rw [e] at h
    have h' := hf j
    apply Fin.ext
    omega
  refine ⟨univ.image f, by rw [card_image_of_injective _ hi,card_univ,Fintype.card_fin], ?_⟩
  intro j hj
  obtain ⟨i, _, rfl⟩ := mem_image.mp hj
  have h := hf i
  exact ⟨by omega, by omega, h.2.2⟩

end Conjectures.Goldbach.Anon05Sign_aux
