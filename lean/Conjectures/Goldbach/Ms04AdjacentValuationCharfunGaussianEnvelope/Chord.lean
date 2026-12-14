import Mathlib

namespace Sesame7.Envelope
noncomputable section
open scoped ComplexConjugate

def phase (s : ℝ) : ℂ := Complex.exp (s * Complex.I)
def D := ((1:ℝ)/Real.pi)^2
def adj (p : ℝ) (z : ℂ) : ℂ := ((p:ℂ)-1)*z / ((p:ℂ)-z)

lemma Dpos : 0 < D := by unfold D; positivity

lemma unit (s : ℝ) : ‖phase s‖ = 1 := Complex.norm_exp_ofReal_mul_I _

lemma qnorm (z : ℂ) :
    ‖z-1‖^2 = ‖z‖^2+1-2*z.re := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_sub, Complex.normSq_eq_norm_sq,
    Complex.normSq_one,map_one,mul_one]

lemma chord {s : ℝ} (hs : |s| ≤ Real.pi) :
    4 * D * s^2 ≤ ‖phase s-1‖^2 := by
  have h := Real.mul_le_sin (show 0 ≤ |s|/2 by positivity)
    (show |s|/2 ≤ Real.pi/2 by linarith)
  have hx := pow_le_pow_left₀ (by positivity) h 2
  rw [Real.sin_sq_eq_half_sub,show 2*(|s|/2) = |s| by ring,Real.cos_abs] at hx
  rw [mul_pow,div_pow,div_pow,sq_abs] at hx
  rw [qnorm, unit,phase, Complex.exp_ofReal_mul_I_re,D,div_pow]
  simp only [div_eq_mul_inv] at hx ⊢
  linarith only [hx]

lemma den {p : ℝ} (hp : 2 ≤ p) {z : ℂ} (hz : ‖z‖ = 1) :
    p-1 ≤ ‖(p:ℂ)-z‖ ∧ (p:ℂ)-z ≠ 0 := by
  have h := norm_sub_norm_le (p:ℂ) z
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by linarith),hz] at h
  exact ⟨h,norm_pos_iff.mp (by linarith)⟩

lemma contract {p : ℝ} (hp : 2 ≤ p) {z : ℂ} (hz : ‖z‖ = 1) :
    ‖adj p z‖ ≤ 1 ∧ ‖adj p z-z‖ ≤ 2/(p-1) ∧ ‖z-1‖ ≤ 2*‖adj p z-1‖ := by
  obtain ⟨hd,ne⟩ := den hp hz
  have hd' := norm_pos_iff.mpr ne
  have hpc : 0 < p := by linarith
  have h : ‖(p:ℂ)‖ = p := by
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos hpc]
  refine ⟨?_,?_,?_⟩
  · have hh : ‖(p:ℂ)-1‖ = p-1 := by
      rw [← Complex.ofReal_one,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,
          abs_of_nonneg (by linarith)]
    rw [adj,norm_div,norm_mul,hz,mul_one,hh]
    exact (div_le_one hd').mpr hd
  · have eq : adj p z-z = z*(z-1)/((p:ℂ)-z) := by unfold adj; field_simp; ring
    rw [eq,norm_div,norm_mul,hz,one_mul]
    have h1 : ‖z-1‖ ≤ 2 := (norm_sub_le z 1).trans (by rw [hz,norm_one]; norm_num)
    rw [div_le_div_iff₀ hd' (by linarith)]
    exact (mul_le_mul_of_nonneg_right h1 (by linarith)).trans
      (mul_le_mul_of_nonneg_left hd (by norm_num))
  · have eq : adj p z-1 = (p:ℂ)*(z-1)/((p:ℂ)-z) := by unfold adj; field_simp; ring
    rw [eq,norm_div,norm_mul,h,← mul_div_assoc,le_div_iff₀ hd']
    have h1 : ‖(p:ℂ)-z‖ ≤ 2*p := (norm_sub_le _ _).trans (by rw [h,hz]; linarith)
    nlinarith only [mul_le_mul_of_nonneg_left h1 (norm_nonneg (z-1))]

lemma bound {s : ℝ} (hs : |s| ≤ Real.pi) {z : ℂ}
    (hz : ‖z‖ ≤ 1) (h : ‖phase s-1‖ ≤ 2 * ‖z-1‖) :
    D*s^2 / 2 ≤ 1-z.re := by
  have q := (chord hs).trans (pow_le_pow_left₀ (by positivity) h 2)
  rw [mul_pow,qnorm] at q
  linarith only [q,pow_le_pow_left₀ (norm_nonneg _) hz 2]

end
end Sesame7.Envelope
