import Conjectures.Goldbach.Ogp12ErdosDistinct.RationalDisks

namespace Conjectures.Goldbach.Ogp12ErdosDistinct_fi

open Finset Filter ArithmeticFunction GaussianChen
noncomputable section

def mobiusBand (oddOnly : Bool) (lower upper : ℕ) (z : ℤ × ℤ) : ℂ :=
  if (oddOnly = true → Odd (rad z)) ∧ lower < rad z ∧ rad z ≤ upper
  then (moebius (rad z) : ℂ) else 0

lemma amplitude_eq_band (X : ℝ) {w : ℤ × ℤ} (hw : 0 < rad w) :
    amplitude X w = mobiusBand true (largeCut X) (⌊X⌋₊ / rad w) := by
  funext z
  simp [amplitude, mobiusBand, Nat.le_div_iff_mul_le hw, mul_comm (rad z)]

lemma band_bound (oddOnly : Bool) (lower upper : ℕ) (z : ℤ × ℤ) :
    ‖mobiusBand oddOnly lower upper z‖ ≤ 1 := by
  unfold mobiusBand
  split
  · rw [Complex.norm_intCast]; exact_mod_cast abs_moebius_le_one
  · simp

lemma band_support (oddOnly : Bool) (lower upper : ℕ) :
    (Function.support (mobiusBand oddOnly lower upper)).Finite := by
  apply (disc upper).finite_toSet.subset
  intro z hz
  rw [Function.mem_support, mobiusBand] at hz
  rw [mem_coe, mem_disc, Nat.floor_natCast]
  split at hz
  next h => exact h.2.2
  next => exact (hz rfl).elim

def bandPhase (oddOnly : Bool) (u : ℕ) (a b : ℤ) : GaussianInt → ℂ :=
  if oddOnly then oddPhase u a b else rationalPhase u a b

lemma periodic_band (oddOnly : Bool) {u : ℕ} (hu : 0 < u) (a b : ℤ) :
    PeriodicWeight (2 * u) (bandPhase oddOnly u a b) := by
  cases oddOnly
  · refine ⟨(periodic_rational hu a b).1, fun x y h => (periodic_rational hu a b).2 x y ?_⟩
    exact gModMk_eq_iff.mpr ((Nat.cast_dvd_cast (dvd_mul_left u 2)).trans (gModMk_eq_iff.mp h))
  · exact periodic_odd hu a b

lemma fourier_band (oddOnly : Bool) (lower upper u : ℕ) (a b : ℤ) (x y : ℝ) :
    fourier (mobiusBand oddOnly lower upper) (a / (u : ℝ) + x) (b / (u : ℝ) + y) =
    ∑ z ∈ (gBallPos upper).filter (fun z => lower < gnorm z),
      twistedMu (bandPhase oddOnly u a b) z * linearPhase x y z := by
  rw [fourier, ← lattice.tsum_eq]
  let S := (gBallPos upper).filter fun z => lower < gnorm z
  have hmem (z : GaussianInt) : z ∈ S ↔ lower < gnorm z ∧ gnorm z ≤ upper := by
    unfold S; rw [mem_filter, mem_gBallPos]
    exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨(gnorm_pos_iff _).mp ((Nat.zero_le _).trans_lt h.1), h.2⟩, h.1⟩⟩
  rw [tsum_eq_sum (s := S) (fun z hz => ?_)]
  · refine sum_congr rfl fun z hz => ?_
    obtain ⟨hl, hu⟩ := (hmem z).mp hz
    change mobiusBand oddOnly lower upper (lattice z) * wave ((z.re : ℝ) * _ + (z.im : ℝ) * _) = _
    have hphase : (z.re : ℝ) * (a / (u : ℝ) + x) + (z.im : ℝ) * (b / (u : ℝ) + y) =
        ((z.re : ℝ) * (a / (u : ℝ)) + (z.im : ℝ) * (b / (u : ℝ))) + (z.re * x + z.im * y) := by ring
    rw [hphase, wave_add, linearPhase, GaussianInt.toComplex_def₂]
    cases oddOnly <;> by_cases ho : Odd (gnorm z) <;>
      simp [mobiusBand, show rad (lattice z) = gnorm z from rfl, hl, hu, ho, twistedMu, bandPhase,
        oddPhase, rationalPhase, mul_assoc]
  · simp only [mobiusBand, show rad (lattice z) = gnorm z from rfl,
      mt (hmem z).mpr hz, and_false, ↓reduceIte, zero_mul]

def diskSaving (V D Y : ℝ) (f : ℤ × ℤ → ℂ) : Prop :=
  ∀ u : ℕ, 0 < u → (u : ℝ) ≤ V → ∀ a b : ℤ, ∀ x y : ℝ, |x| ≤ D → |y| ≤ D →
    ‖fourier f (a / (u : ℝ) + x) (b / (u : ℝ) + y)‖ ≤ Y

theorem band_saving (E J : ℕ) : ∀ᶠ Y : ℝ in atTop,
    ∀ oddOnly : Bool, ∀ lower upper : ℕ, (upper : ℝ) ≤ Y →
    diskSaving (Real.log Y ^ E) (Real.log Y ^ E / Real.sqrt Y) (Y / Real.log Y ^ J)
      (mobiusBand oddOnly lower upper) := by
  filter_upwards [eventually_gt_atTop 1, log_large 16, annulus_saving (E + 1) J] with Y hy hl he
  intro oddOnly lower upper huY u hu hu' a b x y hx hy'
  have hl' := Real.log_pos hy
  have hs : 0 < Real.sqrt Y := Real.sqrt_pos.mpr (by linarith)
  rw [fourier_band]
  apply he _ _ huY (2 * u) (by omega) _ _ (periodic_band oddOnly hu a b) _ (by positivity) _ _ (linear_test x y)
  · rw [Nat.cast_mul, Nat.cast_ofNat, pow_succ, mul_comm (Real.log Y ^ E)]
    gcongr; linarith
  · rw [mul_assoc, pow_succ, mul_comm (Real.log Y ^ E)]
    have hsum : (|x| + |y|) * Real.sqrt Y ≤ 2 * Real.log Y ^ E := by
      rw [add_mul, two_mul]; exact add_le_add ((le_div_iff₀ hs).mp hx) ((le_div_iff₀ hs).mp hy')
    refine (mul_le_mul_of_nonneg_left hsum (by positivity : 0 ≤ 2 * Real.pi)).trans ?_
    rw [← mul_assoc]; gcongr; linarith [Real.pi_lt_four]

end
end Conjectures.Goldbach.Ogp12ErdosDistinct_fi
