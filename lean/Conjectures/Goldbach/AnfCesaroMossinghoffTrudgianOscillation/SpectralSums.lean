import Conjectures.Goldbach.AnfCesaroMossinghoffTrudgianOscillation.SpectralGeometry
import Conjectures.Goldbach.AnfCesaroMossinghoffTrudgianOscillation.Bohr

/-!
A discrete Fourier sum inequality for the Cesàro error.

For the negative sign, subtract the Fourier series from a pointwise upper bound.
The remainder at a frequency is twice its multiplicity times the nonnegative
gain there. Restricting to a finite set of positive zeros and their conjugates
retains at least four times the requested finite sum of gains.
-/

noncomputable section

namespace CesOsc.Spectral
variable {m : ℝ}

theorem mass_le (hs : HasSum mass m) (u : ℝ) : mass u ≤ m := by
  rw [← hs.tsum_eq]
  exact hs.summable.le_tsum u fun i _ => mass_nonneg i

theorem mult_zero (hs : HasSum mass m) (hm : m ≤ 0.0462) : mult 0 = 0 := by
  by_contra hn
  have h1 : (1 : ℝ) ≤ (mult 0 : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
  have h := (mass_le hs 0).trans hm
  rw [mass, rho_sq] at h
  norm_num at h
  linarith

private def delta (u : ℝ) : ℝ := if u = 0 then 2 / 25 else 0

private theorem hasSum_delta : HasSum delta (2 / 25) :=
  hasSum_ite_eq (0 : ℝ) (2 / 25 : ℝ)

private theorem phased_eq (hz : mult 0 = 0) (s u t : ℝ) :
    A s u * ph u t = (delta u : ℂ) + ((2 * s * mult u : ℝ) : ℂ) * kernel u t := by
  by_cases hu : u = 0
  · subst u
    simp [delta, A, hz, ph]
  · simp only [A, ite_eq_right hu, delta, Complex.ofReal_zero, zero_add, kernel]
    push_cast
    ring

private theorem phased_re (hz : mult 0 = 0) (s u t : ℝ) :
    (A s u * ph u t).re = delta u + 2 * s * mult u * (kernel u t).re := by
  rw [phased_eq hz]
  simp

theorem summable_A (hs : HasSum mass m) (hm : m ≤ 0.0462) (s : ℝ) : Summable (A s) := by
  apply (hasSum_delta.add (hs.mul_left |2 * s|)).summable.of_norm_bounded
  intro u
  have hd : 0 ≤ delta u := by unfold delta; split <;> norm_num
  calc
    ‖A s u‖ = ‖A s u * ph u 0‖ := by rw [norm_mul, norm_ph, mul_one]
    _ ≤ ‖(delta u : ℂ)‖ + ‖((2 * s * mult u : ℝ) : ℂ) * kernel u 0‖ := by
      rw [phased_eq (mult_zero hs hm)]
      exact norm_add_le _ _
    _ = delta u + |2 * s| * (mult u : ℝ) * ‖kernel u 0‖ := by
      rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg hd, abs_mul, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (mult u))]
    _ ≤ delta u + |2 * s| * (mult u : ℝ) * (1 / ‖rho u‖ ^ 2) := by
      exact add_le_add_right (mul_le_mul_of_nonneg_left (norm_kernel_le u 0) (by positivity)) _
    _ = delta u + |2 * s| * mass u := by unfold mass; ring

theorem contradiction_one (hs : HasSum mass m) (hl : 0.0460 < m) (hm : m ≤ 0.0462)
    (ha : Positive (A 1)) : False := by
  have hpoint (u : ℝ) :
      (A 1 u * ph u 0).re ≤ delta u - 2 * 0.872 * mass u := by
    rw [phased_re (mult_zero hs hm)]
    by_cases hn : mult u = 0
    · simp [mass, hn]
    have hk := kernel_ratio ((mass_le hs u).trans hm) hn
    calc
      _ ≤ delta u + 2 * 1 * mult u * (-0.872 / ‖rho u‖ ^ 2) := by
        exact add_le_add_right (mul_le_mul_of_nonneg_left hk (by positivity)) _
      _ = _ := by unfold mass; ring
  have hA := summable_A hs hm 1
  have hbound := hasSum_le hpoint (Complex.hasSum_re (Bohr.summable_ph hA 0).hasSum)
    (hasSum_delta.sub (hs.mul_left (2 * 0.872)))
  have hnonneg := ha.tsum_ph_nonneg hA 0
  linarith

private def remainder (t u : ℝ) : ℝ := delta u + 2 * mass u - (A (-1) u * ph u t).re

private theorem remainder_eq (hz : mult 0 = 0) (t u : ℝ) :
    remainder t u = 2 * (mult u : ℝ) * gain u t := by
  rw [remainder, phased_re hz]
  change delta u + 2 * mass u - (delta u + 2 * -1 * mult u * (kernel u t).re) =
    2 * (mult u : ℝ) * (1 / ‖rho u‖ ^ 2 + (kernel u t).re)
  unfold mass
  ring

private theorem remainder_nonneg (hz : mult 0 = 0) (t u : ℝ) : 0 ≤ remainder t u := by
  rw [remainder_eq hz]
  exact mul_nonneg (by positivity) (gain_nonneg u t)

private theorem twice_gain_le (hz : mult 0 = 0) {u : ℝ} (hu : riemannZeta (rho u) = 0)
    (t : ℝ) : 2 * gain u t ≤ remainder t u := by
  rw [remainder_eq hz]
  exact mul_le_mul_of_nonneg_right (by linarith [one_le_mult hu]) (gain_nonneg u t)

theorem bound_neg (hs : HasSum mass m) (hm : m ≤ 0.0462) (ha : Positive (A (-1)))
    (S : Finset ℝ) (hS : ∀ u ∈ S, 0 < u ∧ riemannZeta (rho u) = 0) (t : ℝ) :
    ∑ u ∈ S, gain u t ≤ 1 / 50 + m / 2 := by
  classical
  have hz := mult_zero hs hm
  have hA := summable_A hs hm (-1)
  have htotal : HasSum (remainder t)
      (2 / 25 + 2 * m - (∑' u : ℝ, A (-1) u * ph u t).re) :=
    (hasSum_delta.add (hs.mul_left 2)).sub (Complex.hasSum_re (Bohr.summable_ph hA t).hasSum)
  have hdisjoint : Disjoint S (S.image (fun u => -u)) := by
    apply Finset.disjoint_left.mpr
    intro u hu hneg
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hneg
    linarith [(hS v hv).1, (hS (-v) hu).1]
  have hfinite : 4 * ∑ u ∈ S, gain u t ≤ ∑' u : ℝ, remainder t u := by
    calc
      _ = ∑ u ∈ S, 4 * gain u t := Finset.mul_sum ..
      _ ≤ ∑ u ∈ S, (remainder t u + remainder t (-u)) := by
        refine Finset.sum_le_sum fun u hu => ?_
        have hp := twice_gain_le hz (hS u hu).2 t
        have hn := twice_gain_le hz (zeta_neg (hS u hu).2) t
        rw [gain_neg] at hn
        linarith
      _ = ∑ u ∈ S ∪ S.image (fun v => -v), remainder t u := by
        rw [Finset.sum_union hdisjoint, Finset.sum_image (neg_injective.injOn),
          Finset.sum_add_distrib]
      _ ≤ ∑' u : ℝ, remainder t u :=
        htotal.summable.sum_le_tsum _ (fun u _ => remainder_nonneg hz t u)
  rw [htotal.tsum_eq] at hfinite
  have hnonneg := ha.tsum_ph_nonneg hA t
  linarith

end CesOsc.Spectral
