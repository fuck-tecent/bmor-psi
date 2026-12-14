import Conjectures.Goldbach.Ogp05Divisor.AdAData
import Conjectures.Goldbach.Anon05Sign.AsALow
import Conjectures.Goldbach.Anon05Sign.AsLoss

open Finset Real Filter GaussianChen GaussDisk As05 As05.Radial
open scoped Classical ComplexConjugate
noncomputable section
namespace Dv05Aux
namespace Repel

lemma phase_abs (u : ℝ) : ‖phase u‖ = 1 := by
  simp [phase,Complex.norm_exp]

def gap (u : ℝ) := ‖phase u - 1‖^2

lemma gap_upper (u : ℝ) : gap u ≤ 4 := by
  have h := norm_sub_le (phase u) 1
  rw [phase_abs,norm_one] at h
  exact (pow_le_pow_left₀ (norm_nonneg _) h 2).trans_eq (by norm_num)

lemma sq_chord {z : ℂ} (hz : ‖z‖ = 1) : ‖z - 1‖ ^ 2 = 2*(1-z.re) := by
  have hh := Complex.sq_norm_sub_sq_re z
  rw [hz] at hh
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp only [Complex.sub_re,Complex.one_re,Complex.sub_im,Complex.one_im]
  linarith

lemma pair_chord (u : ℝ) {z : ℂ} (hz : ‖z‖ = 1) :
    gap u / 40 ≤ 1 - (phase u * z).re - gap u / 1000 +
      (1 - (phase u * z^2).re - gap u / 1000) := by
  have h1 : ‖phase u * z‖ = 1 := by rw [norm_mul,phase_abs,hz,one_mul]
  have h2 : ‖phase u * z^2‖ = 1 := by rw [norm_mul,phase_abs,norm_pow,hz,one_pow,one_mul]
  have hh : ‖phase u - 1‖ ≤ ‖phase u * z^2 - 1‖ + 2 * ‖phase u * z - 1‖ := by
    refine (norm_sub_le_norm_sub_add_norm_sub _ ((phase u*z)^2) _).trans (add_le_add ?_ ?_)
    · rw [norm_sub_rev, show (phase u*z)^2 - phase u = phase u*(phase u*z^2 - 1) by ring,
        norm_mul,phase_abs,one_mul]
    · rw [show (phase u*z)^2 - 1 = (phase u*z+1)*(phase u*z-1) by ring,norm_mul]
      exact mul_le_mul_of_nonneg_right ((norm_add_le _ _).trans_eq (by rw [h1,norm_one];norm_num))
        (norm_nonneg _)
  have hsq := pow_le_pow_left₀ (norm_nonneg _) hh 2
  have haux : gap u ≤ 10 * (‖phase u*z-1‖^2 + ‖phase u*z^2-1‖^2) := by
    unfold gap
    nlinarith [sq_nonneg (‖phase u*z^2-1‖ - 2 * ‖phase u*z-1‖)]
  rw [sq_chord h1,sq_chord h2] at haux
  linarith [show 0 ≤ gap u by unfold gap; positivity]

lemma gap_width {u L t : ℝ} (hl : 1000 ≤ L) (ht : |t| ≤ L^10)
    (hu : 1/L ≤ gap u) : |t| * width L ≤ gap u / 1000 := by
  have hL : 0 < L := by linarith
  refine le_trans ?_ (div_le_div_of_nonneg_right hu (by norm_num))
  calc
    _ ≤ L^10 * (L^12)⁻¹ := mul_le_mul_of_nonneg_right ht (by positivity)
    _ = 1/L/L := by field_simp
    _ ≤ _ := div_le_div_of_nonneg_left (by positivity) (by norm_num) hl

lemma ph_variation {d t y v : ℝ} (hv : y ≤ v) (hv' : v ≤ y+d) :
    ‖ph t y - ph t v‖ ≤ |t| * d := by
  have h' : ph t v = ph t y * ph t (v-y) := by
    rw [ph,ph,ph,← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [norm_sub_rev, h', ← mul_sub_one, norm_mul, ph_norm, one_mul]
  rw [ph,neg_mul, ← mul_neg, ← Complex.ofReal_neg]
  refine Real.norm_exp_I_mul_ofReal_sub_one_le.trans ?_
  rw [Real.norm_eq_abs, abs_neg, abs_mul, abs_of_nonneg (sub_nonneg.mpr hv)]
  exact mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)

lemma phase_loss (u : ℝ) (χ : Fn) (m : ℤ) (t X : ℝ) (hx : 0 ≤ X) :
    B2.twistLoss X (F u) 0 χ m t =
    (∑ p ∈ gPrimeBall ⌊X⌋₊, (1 - (phase u * star (wave χ m t p)).re) / N p) / 4 := by
  have hi (p : G) : p ∈ gPrimeBall ⌊X⌋₊ ↔ Prime p ∧ B2.N p ≤ X := by
    change p ∈ gPrimeBall ⌊X⌋₊ ↔ Prime p ∧ N p ≤ X
    rw [mem_gPrimeBall, N_nat, Nat.le_floor_iff hx]
  unfold B2.twistLoss
  rw [tsum_eq_sum (s := gPrimeBall ⌊X⌋₊) (fun p h => ite_eq_right (mt (hi p).mpr h))]
  congr 1
  apply sum_congr rfl
  intro p hp
  have h := (hi p).mp hp
  rw [ite_eq_left h,F_prime u h.1,wave,ite_eq_right h.1.ne_zero,rot_eq]
  have ht : -Complex.I * (((↑((0:ℕ):ℝ) : ℂ) + ↑m) * ↑(Complex.arg (ι p)) +
      (t:ℂ) * ↑(log (B2.N p))) =
      star (Complex.I * (↑((m:ℝ)*(ι p).arg + 2*t*log ‖ι p‖) : ℂ)) := by
    rw [show B2.N p = ‖ι p‖^2 from N_sq p, Real.log_pow]
    simp
    ring
  rw [ht,mul_assoc, Complex.star_def,Complex.exp_conj, map_mul]
  rfl

end Repel
end Dv05Aux
