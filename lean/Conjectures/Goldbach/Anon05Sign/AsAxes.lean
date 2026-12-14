import Conjectures.Goldbach.Anon05Sign.AsKernel
import Conjectures.Goldbach.Anon05Sign.AsAverage
open Finset Real Filter GaussianChen GaussDisk
open scoped Classical ComplexConjugate
noncomputable section
namespace As05


def perp (k : G) : G := k * (⟨0,1⟩ : G)

lemma perp_eq (k : G) : ι (perp k) = ι k * Complex.I := by
  have he : ι (⟨0,1⟩ : G) = Complex.I := by
    change ((⟨0,1⟩ : GaussianInt) : ℂ) = Complex.I
    simp [GaussianInt.toComplex_def']
  rw [perp,map_mul,he]

lemma perp_norm (k : G) : ‖ι (perp k)‖ = ‖ι k‖ := by
  rw [perp_eq,norm_mul,Complex.norm_I,mul_one]

def good (z k : G) : Prop :=
  2 * ‖ι z / ι k‖ ≤ 3 * |(ι z / ι k).im|

lemma good_or (z k : G) : good z k ∨ good z (perp k) := by
  rw [good,good,perp_eq,div_mul_eq_div_div,Complex.div_I,Complex.neg_im,Complex.mul_I_im,
    norm_neg,norm_mul,Complex.norm_I,mul_one,abs_neg]
  generalize ι z / ι k = w
  have hs : |w.re|^2 + |w.im|^2 = ‖w‖^2 := by
    rw [sq_abs,sq_abs,← Complex.normSq_eq_norm_sq,Complex.normSq_apply,sq,sq]
  by_contra! hn
  have h1 := pow_lt_pow_left₀ hn.1 (by positivity) (show 2 ≠ (0:ℕ) by decide)
  have h2 := pow_lt_pow_left₀ hn.2 (by positivity) (show 2 ≠ (0:ℕ) by decide)
  nlinarith [sq_nonneg ‖w‖]

lemma perturbed {z k u : G} (hg : good z k) (hu : 12 * ‖ι u‖ ≤ ‖ι z‖) :
    ‖ι (u+z) / ι k‖ / 2 ≤ |(ι (u+z) / ι k).im| := by
  have he : 12 * ‖ι u / ι k‖ ≤ ‖ι z / ι k‖ := by
    rw [norm_div,norm_div, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right hu (norm_nonneg _)
  rw [map_add,add_div]
  unfold good at hg
  generalize ι z / ι k = w at *
  generalize ι u / ι k = v at *
  have h : |w.im| ≤ |(v+w).im| + ‖v‖ := by
    simpa using (abs_add_le (v+w).im (-v.im)).trans (add_le_add le_rfl
      ((abs_neg v.im).le.trans (Complex.abs_im_le_norm v)))
  linarith [norm_add_le v w,norm_nonneg v]

def doubleAxis (k : G) (p : AxisIndex × AxisIndex) : G :=
  offset k p.1 + offset (perp k) p.2

lemma double_bound (k z : G) (a : ℕ) (F : Fn) (E : ℝ)
    (h : ∀ u v : G, (u = k ∧ v = perp k ∨ u = perp k ∧ v = k) → good z u →
      ∀ p ∈ axes a, ‖∑ r ∈ axes a, F (offset u r + (offset v p + z))‖ ≤ (a:ℝ)^2 * E) :
    ‖∑ p ∈ axes a ×ˢ axes a, F (doubleAxis k p + z)‖ ≤
      ((axes a ×ˢ axes a).card : ℝ) * E := by
  rw [sum_product,card_product,Nat.cast_mul,mul_assoc]
  rcases good_or z k with hg|hg
  · rw [sum_comm]
    apply block_le
    intro p hp
    rw [card_axes]
    simpa only [doubleAxis,add_assoc] using h k (perp k) (Or.inl ⟨rfl,rfl⟩) hg p hp
  · apply block_le
    intro p hp
    rw [card_axes]
    simpa only [doubleAxis,add_assoc,add_left_comm (offset k p)] using
      h (perp k) k (Or.inr ⟨rfl,rfl⟩) hg p hp

end As05
