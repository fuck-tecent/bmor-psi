import Conjectures.Goldbach.Ogp12ErdosDistinct.SmoothDisk
import Conjectures.Goldbach.Ogp12ErdosDistinct.Energy

namespace Conjectures.Goldbach.Ogp12ErdosDistinct_fi

open Finset GaussianChen Filter ArithmeticFunction
noncomputable section

lemma wave_add (a b : ℝ) : wave (a + b) = wave a * wave b := by
  rw [wave, wave, wave, Complex.ofReal_add, mul_add, Complex.exp_add]

lemma wave_unit (a : ℝ) : ‖wave a‖ = 1 := by simp [wave, Complex.norm_exp]

lemma wave_integer (n : ℤ) : wave n = 1 := by
  rw [wave, Complex.ofReal_intCast, mul_comm, Complex.exp_int_mul_two_pi_mul_I]

lemma wave_lipschitz (a b : ℝ) : ‖wave a - wave b‖ ≤ 2 * Real.pi * |a - b| := by
  have h : wave a - wave b = wave b * (wave (a - b) - 1) := by
    rw [mul_sub, ← wave_add, mul_one, add_sub_cancel]
  rw [h, norm_mul, wave_unit, one_mul]
  have he : wave (a - b) = Complex.exp (Complex.I * ↑(2 * Real.pi * (a - b))) := by
    unfold wave; push_cast; congr 1; ring
  rw [he]
  refine Real.norm_exp_I_mul_ofReal_sub_one_le.trans_eq ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * Real.pi)]

def linearPhase (x y : ℝ) (z : ℂ) := wave (z.re * x + z.im * y)

theorem linear_test (x y : ℝ) : Polar.Test (linearPhase x y) (2 * Real.pi * (|x| + |y|)) := by
  refine ⟨fun z => (wave_unit _).le, fun z w => (wave_lipschitz _ _).trans ?_⟩
  rw [mul_assoc (2 * Real.pi), add_sub_add_comm, ← sub_mul, ← sub_mul]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, ← Complex.sub_re, ← Complex.sub_im]
  rw [add_mul, mul_comm |x|, mul_comm |y|]
  gcongr
  · exact Complex.abs_re_le_norm _
  · exact Complex.abs_im_le_norm _

def rationalPhase (u : ℕ) (a b : ℤ) (z : GaussianInt) :=
  wave ((z.re : ℝ) * (a / (u : ℝ)) + (z.im : ℝ) * (b / (u : ℝ)))

lemma periodic_rational {u : ℕ} (hu : 0 < u) (a b : ℤ) : PeriodicWeight u (rationalPhase u a b) := by
  refine ⟨fun z => (wave_unit _).le, ?_⟩
  intro x y hxy
  obtain ⟨v, hv⟩ := gModMk_eq_iff.mp hxy
  have he : x = y + u * v := by rw [← hv, add_sub_cancel]
  have hu' : 0 < (u : ℝ) := Nat.cast_pos.mpr hu
  rw [he, rationalPhase, rationalPhase]
  have h : ((y + (u : GaussianInt) * v).re : ℝ) * (a / (u : ℝ)) +
      ((y + (u : GaussianInt) * v).im : ℝ) * (b / (u : ℝ)) =
      ((y.re : ℝ) * (a / (u : ℝ)) + (y.im : ℝ) * (b / (u : ℝ))) + ↑(v.re * a + v.im * b) := by
    simp only [Zsqrtd.re_add, Zsqrtd.im_add, Zsqrtd.re_mul, Zsqrtd.im_mul]
    simp; field_simp; ring
  rw [h, wave_add, wave_integer, mul_one]

def oddPhase (u : ℕ) (a b : ℤ) (z : GaussianInt) :=
  if Odd (gnorm z) then rationalPhase u a b z else 0

lemma periodic_odd {u : ℕ} (hu : 0 < u) (a b : ℤ) : PeriodicWeight (2 * u) (oddPhase u a b) := by
  have hf := periodic_rational hu a b
  refine ⟨?_, ?_⟩
  · intro z; unfold oddPhase; split
    · exact hf.1 _
    · simp
  intro x y hxy
  have hd := gModMk_eq_iff.mp hxy
  have hue := hf.2 x y (gModMk_eq_iff.mpr ((Nat.cast_dvd_cast (dvd_mul_left u 2)).trans hd))
  have htwo : (2 : GaussianInt) ∣ x - y := by
    rw [Nat.cast_mul, Nat.cast_ofNat] at hd; exact (dvd_mul_right _ _).trans hd
  obtain ⟨v, hv⟩ := htwo
  have hre : x.re ≡ y.re [ZMOD 2] := by
    apply Int.ModEq.symm
    rw [Int.modEq_iff_dvd]
    exact ⟨v.re, by simpa using congrArg Zsqrtd.re hv⟩
  have him : x.im ≡ y.im [ZMOD 2] := by
    apply Int.ModEq.symm
    rw [Int.modEq_iff_dvd]
    exact ⟨v.im, by simpa using congrArg Zsqrtd.im hv⟩
  have hn : Nat.ModEq 2 (gnorm x) (gnorm y) := by
    rw [← Int.natCast_modEq_iff, gnorm_eq_int, gnorm_eq_int]
    exact (hre.pow 2).add (him.pow 2)
  simp only [oddPhase, Nat.odd_iff, show gnorm x % 2 = gnorm y % 2 from hn, hue]

def fourier (f : ℤ × ℤ → ℂ) (x y : ℝ) := ∑' z : ℤ × ℤ, f z * wave (z.1 * x + z.2 * y)

lemma fourier_annulus (X : ℝ) {w : ℤ × ℤ} (hw : 0 < rad w) (u : ℕ) (a b : ℤ) (x y : ℝ) :
    fourier (amplitude X w) (a / (u : ℝ) + x) (b / (u : ℝ) + y) =
    ∑ z ∈ (gBallPos (⌊X⌋₊ / rad w)).filter (fun z => largeCut X < gnorm z),
      twistedMu (oddPhase u a b) z * linearPhase x y z := by
  rw [fourier, ← lattice.tsum_eq]
  let S := (gBallPos (⌊X⌋₊ / rad w)).filter fun z => largeCut X < gnorm z
  have hmem (z : GaussianInt) : z ∈ S ↔ largeCut X < gnorm z ∧ rad w * gnorm z ≤ ⌊X⌋₊ := by
    unfold S; rw [mem_filter, mem_gBallPos, Nat.le_div_iff_mul_le hw, mul_comm (gnorm z)]
    exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨(gnorm_pos_iff _).mp ((Nat.zero_le _).trans_lt h.1), h.2⟩, h.1⟩⟩
  rw [tsum_eq_sum (s := S) (fun z hz => ?_)]
  · refine sum_congr rfl fun z hz => ?_
    obtain ⟨hn, hp⟩ := (hmem z).mp hz
    change amplitude X w (lattice z) * wave ((z.re : ℝ) * _ + (z.im : ℝ) * _) = _
    have hphase : (z.re : ℝ) * (a / (u : ℝ) + x) + (z.im : ℝ) * (b / (u : ℝ) + y) =
        ((z.re : ℝ) * (a / (u : ℝ)) + (z.im : ℝ) * (b / (u : ℝ))) + (z.re * x + z.im * y) := by ring
    rw [hphase, wave_add, linearPhase, GaussianInt.toComplex_def₂]
    by_cases ho : Odd (gnorm z) <;>
      simp [amplitude, show rad (lattice z) = gnorm z from rfl, hn, hp, ho, twistedMu, oddPhase,
        rationalPhase, mul_assoc]
  · have h : amplitude X w (lattice z) = 0 := by
      by_contra hne
      obtain ⟨_, hn, hp, _⟩ := amplitude_bound hne
      exact hz ((hmem z).mpr ⟨hn, hp⟩)
    rw [h, zero_mul]

theorem small_disks (E J : ℕ) : ∀ᶠ Y : ℝ in atTop,
    ∀ X : ℝ, ∀ w : ℤ × ℤ, 0 < rad w → (↑(⌊X⌋₊ / rad w : ℕ) : ℝ) ≤ Y →
    ∀ u : ℕ, 0 < u → (u : ℝ) ≤ Real.log Y ^ E → ∀ a b : ℤ, ∀ x y : ℝ,
    (|x| + |y|) * Real.sqrt Y ≤ Real.log Y ^ E →
    ‖fourier (amplitude X w) (a / (u : ℝ) + x) (b / (u : ℝ) + y)‖ ≤ Y / Real.log Y ^ J := by
  filter_upwards [eventually_gt_atTop 1, log_large 8, annulus_saving (E + 1) J] with Y hy hl he
  intro X w hw hwY u hu hu' a b x y hxy
  have hlog := Real.log_pos hy
  rw [fourier_annulus X hw]
  apply he _ _ hwY (2 * u) (by omega) _ _ (periodic_odd hu a b) _ (by positivity) _ _ (linear_test x y)
  · rw [Nat.cast_mul, Nat.cast_ofNat, pow_succ, mul_comm (Real.log Y ^ E)]
    gcongr; linarith
  · rw [mul_assoc, pow_succ, mul_comm (Real.log Y ^ E)]
    gcongr; linarith [Real.pi_lt_four]

end
end Conjectures.Goldbach.Ogp12ErdosDistinct_fi
