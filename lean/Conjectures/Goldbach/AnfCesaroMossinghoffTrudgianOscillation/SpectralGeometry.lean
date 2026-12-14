import Conjectures.Goldbach.AnfCesaroMossinghoffTrudgianOscillation.Basic

/-!
Geometry of the Fourier coefficients on the critical line.
The identity for the real part at phase zero turns a bound on a single
atom of the total zero mass into a uniform bound on that coefficient.
-/

noncomputable section

open scoped ComplexConjugate
namespace CesOsc.Spectral

def mass (u : ℝ) : ℝ := (mult u : ℝ) / ‖rho u‖ ^ 2

def kernel (u t : ℝ) : ℂ := ph u t / (rho u * (rho u + 1))

theorem rho_re (u : ℝ) : (rho u).re = 1 / 2 := by
  norm_num [rho]

theorem rho_im (u : ℝ) : (rho u).im = u := by
  norm_num [rho]

theorem rho_ne_zero (u : ℝ) : rho u ≠ 0 := by
  intro h
  have := congrArg Complex.re h
  norm_num [rho_re] at this

theorem norm_sq_pos (u : ℝ) : 0 < ‖rho u‖ ^ 2 :=
  pow_pos (norm_pos_iff.mpr (rho_ne_zero u)) 2

theorem mass_nonneg (u : ℝ) : 0 ≤ mass u :=
  div_nonneg (Nat.cast_nonneg _) (sq_nonneg _)

theorem rho_sq (u : ℝ) : ‖rho u‖ ^ 2 = 1 / 4 + u ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, rho_re, rho_im]
  ring

theorem rho_add_sq (u : ℝ) : ‖rho u + 1‖ ^ 2 = ‖rho u‖ ^ 2 + 2 := by
  rw [rho_sq, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp only [Complex.add_re, Complex.one_re, rho_re, Complex.add_im, Complex.one_im, rho_im]
  ring

theorem norm_ph (u t : ℝ) : ‖ph u t‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

theorem norm_kernel_le (u t : ℝ) : ‖kernel u t‖ ≤ 1 / ‖rho u‖ ^ 2 := by
  have h : ‖rho u‖ ≤ ‖rho u + 1‖ := by
    nlinarith [rho_add_sq u, norm_nonneg (rho u + 1)]
  rw [kernel, norm_div, norm_ph, norm_mul]
  apply one_div_le_one_div_of_le (norm_sq_pos u)
  rw [sq]
  exact mul_le_mul_of_nonneg_left h (norm_nonneg _)

theorem gain_nonneg (u t : ℝ) : 0 ≤ gain u t := by
  have h := (Complex.abs_re_le_norm (kernel u t)).trans (norm_kernel_le u t)
  change 0 ≤ 1 / ‖rho u‖ ^ 2 + (kernel u t).re
  linarith [(abs_le.mp h).1]

theorem rho_neg (u : ℝ) : rho (-u) = conj (rho u) := by
  apply Complex.ext <;> simp [rho_re, rho_im]

theorem ph_neg (u t : ℝ) : ph (-u) t = conj (ph u t) := by
  simp [ph, ← Complex.exp_conj]

theorem gain_neg (u t : ℝ) : gain (-u) t = gain u t := by
  have h : kernel (-u) t = conj (kernel u t) := by
    rw [kernel, kernel, rho_neg, ph_neg, map_div₀, map_mul, map_add, map_one]
  change 1 / ‖rho (-u)‖ ^ 2 + (kernel (-u) t).re = 1 / ‖rho u‖ ^ 2 + (kernel u t).re
  rw [rho_neg, Complex.norm_conj, h, Complex.conj_re]

theorem zeta_neg {u : ℝ} (h : riemannZeta (rho u) = 0) :
    riemannZeta (rho (-u)) = 0 := by
  rw [rho_neg, riemannZeta_conj, h, map_zero]

/-- A nontrivial zero contributes at least one copy, regardless of its multiplicity.
The order is finite by analytic continuation in the complement of the pole. -/
theorem one_le_mult {u : ℝ} (h : riemannZeta (rho u) = 0) : 1 ≤ (mult u : ℝ) := by
  have hu : rho u ∈ ({1} : Set ℂ)ᶜ := by
    change rho u ≠ 1
    intro e
    have := congrArg Complex.re e
    norm_num [rho_re] at this
  have htwo : (2 : ℂ) ∈ ({1} : Set ℂ)ᶜ := by simp
  have hfinite : analyticOrderAt riemannZeta (rho u) ≠ ⊤ := by
    apply analyticOn_riemannZeta.analyticOrderAt_ne_top_of_isPreconnected
      (isConnected_compl_singleton_of_one_lt_rank (by simp) (1 : ℂ)).isPreconnected htwo hu
    rw [(analyticOn_riemannZeta _ htwo).analyticOrderAt_eq_zero.mpr
      (riemannZeta_ne_zero_of_one_le_re (by norm_num))]
    simp
  have hp : mult u ≠ 0 := by
    intro hz
    have hc := Nat.cast_analyticOrderNatAt hfinite
    rw [← mult, hz, Nat.cast_zero] at hc
    exact (analyticOn_riemannZeta _ hu).analyticOrderAt_eq_zero.mp hc.symm h
  exact_mod_cast Nat.one_le_iff_ne_zero.mpr hp

theorem kernel_zero_re (u : ℝ) :
    (kernel u 0).re = (1 - ‖rho u‖ ^ 2) / (‖rho u‖ ^ 2 * (‖rho u‖ ^ 2 + 2)) := by
  have h : (rho u * (rho u + 1)).re = 1 - ‖rho u‖ ^ 2 := by
    simp only [Complex.mul_re, Complex.add_re, Complex.add_im, Complex.one_re,
      Complex.one_im, rho_re, rho_im, rho_sq]
    ring
  have hp : ph u 0 = 1 := by simp [ph]
  rw [kernel, hp, Complex.div_re, h, Complex.normSq_mul, Complex.normSq_eq_norm_sq,
    Complex.normSq_eq_norm_sq, rho_add_sq]
  simp

theorem kernel_ratio {u : ℝ} (hm : mass u ≤ 0.0462) (hu : mult u ≠ 0) :
    (kernel u 0).re ≤ -0.872 / ‖rho u‖ ^ 2 := by
  have hd := norm_sq_pos u
  have h1 : (1 : ℝ) ≤ (mult u : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hu
  have h2 : (mult u : ℝ) ≤ 0.0462 * ‖rho u‖ ^ 2 := (div_le_iff₀ hd).mp hm
  have h3 : 1 - ‖rho u‖ ^ 2 ≤ -0.872 * (‖rho u‖ ^ 2 + 2) := by linarith
  rw [kernel_zero_re]
  apply (div_le_div_iff₀ (by positivity) hd).mpr
  linarith [mul_le_mul_of_nonneg_right h3 hd.le]

end CesOsc.Spectral
