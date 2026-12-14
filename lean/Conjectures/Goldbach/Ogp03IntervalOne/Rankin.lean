import Mathlib
import Conjectures.Goldbach.Ogp03IntervalOne.Scale
import Conjectures.Goldbach.ChowlaMajorArcRoughMoebius

open Finset Filter Topology ChowlaPoolTypeI
open scoped Classical
noncomputable section
namespace Ogp


/- Compared with a harmonic estimate for every integer, using the
reciprocal sum over primes saves a factor exponential in log Z.
That distinction allows Z to go beyond exp of a square root. -/

lemma tail_bound {ε A K : ℝ} (he : 0 < ε) (hk : 0 < K) :
    ∀ᶠ H : ℕ in atTop, let L := Real.log (H:ℝ)
      ∀ Z T : ℕ, 8 ≤ Z → (Z:ℝ) ≤ Real.exp (L ^ (1-ε/8)) →
        Real.exp (L ^ (1-ε/16) / 4000) ≤ (T:ℝ) →
        K * (Real.log (Z:ℝ)) ^ 6 * (T:ℝ) ^ (-(1/Real.log (Z:ℝ))) ≤ L ^ (-A) := by
  obtain ⟨L₀,_,hgood⟩ := exp_rpow_beats_poly
    (C:=K) (α:=A+6) (c:=1/4000) (β:=ε/16) hk.le (by norm_num) (by positivity)
  filter_upwards [log_up.eventually_ge_atTop L₀,log_up.eventually_ge_atTop 1]
    with H hH hL L Z T hZ hz ht
  change 1 ≤ L at hL
  have hl : 0 < L := by linarith
  have hp : 1 < (Z:ℝ) := by exact_mod_cast (by omega : 1 < Z)
  have hzp := Real.log_pos hp
  have htp := (Real.exp_pos _).trans_le ht
  have hu : Real.log (Z:ℝ) ≤ L ^ (1-ε/8) := (Real.log_le_iff_le_exp (by linarith)).mpr hz
  have hu' : Real.log (Z:ℝ) ≤ L :=
    hu.trans (Real.rpow_le_self_of_one_le hL (by linarith))
  have hv : 1/4000 * L ^ (ε/16) ≤ Real.log (T:ℝ) / Real.log Z := by
    rw [le_div_iff₀ hzp]
    apply le_trans (mul_le_mul_of_nonneg_left hu (by positivity))
    rw [mul_assoc,← Real.rpow_add hl,show ε/16+(1-ε/8) = 1-ε/16 by ring,one_div_mul_eq_div]
    exact (Real.le_log_iff_exp_le htp).mpr ht
  have hw := hgood L hH
  rw [Real.rpow_add hl,show (6:ℝ) = (↑(6:ℕ):ℝ) by norm_num, Real.rpow_natCast] at hw
  apply le_trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hzp.le hu' 6) hk.le) (by positivity))
  rw [Real.rpow_def_of_pos htp,mul_neg,← mul_div_assoc,mul_one,Real.exp_neg,
    Real.rpow_neg hl.le,← div_eq_mul_inv,div_le_iff₀ (Real.exp_pos _),
    ← div_eq_inv_mul,le_div_iff₀ (by positivity)]
  exact le_trans (by apply le_of_eq;ring) (hw.trans (Real.exp_le_exp.mpr hv))

lemma thin_smooth {ε A : ℝ} (he : 0 < ε) :
    ∀ᶠ H : ℕ in atTop, let L := Real.log (H:ℝ)
      ∀ Z T N : ℕ, 8 ≤ Z → (Z:ℝ) ≤ Real.exp (L ^ (1-ε/8)) →
        Real.exp (L ^ (1-ε/16) / 4000) ≤ (T:ℝ) →
        (∑ a ∈ (Ioc T N).filter (GoldbachQuasiRh.q3i Z), (1/(a:ℝ))) ≤ L ^ (-A) := by
  obtain ⟨K,hK,h⟩ := ChowlaMajorArcRM.cm_rankin
  filter_upwards [tail_bound (A:=A) he hK] with H ht L Z T N hz hz' hT
  have hp : 1 ≤ T := Nat.cast_pos (α:=ℝ) |>.mp ((Real.exp_pos _).trans_le hT)
  exact (h Z T N hz hp).trans (ht Z T hz hz' hT)

end Ogp
end
