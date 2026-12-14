import Mathlib
import Conjectures.Goldbach.Anon03Single.AsIFundPool

open Finset Filter Topology ChowlaPoolTypeI
open scoped Classical
noncomputable section
namespace Ogp


/- The marked bands stop below a square root of log H in logarithmic
scale. The cut for the factor assigned to the arbitrary coefficient
must be higher, to contain all exceptional values on primes. -/
def bigZ (ε : ℝ) (H : ℕ) : ℕ := ⌊Real.exp ((Real.log H) ^ (1-ε/8))⌋₊

open ASingle.TI

lemma log_up : Tendsto (fun H : ℕ => Real.log (H : ℝ)) atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

lemma big_lower {ε : ℝ} (he : 0 < ε) (he1 : ε < 1) :
    ∀ᶠ H : ℕ in atTop, 8 ≤ Zed ε H ∧ Zed ε H ≤ bigZ ε H ∧ bigZ ε H ≤ Cut ε H := by
  have h := (tendsto_rpow_atTop (show 0 < 1/2-ε/16 by linarith)).comp log_up
  filter_upwards [log_up.eventually_ge_atTop 1,h.eventually_ge_atTop 10] with H hL he'
  change 10 ≤ Real.log (H:ℝ) ^ (1/2-ε/16) at he'
  refine ⟨Nat.le_floor ?_,Nat.floor_mono ?_,Nat.floor_mono ?_⟩
  · push_cast
    linarith only [he', Real.add_one_le_exp (Real.log (H:ℝ) ^ (1/2-ε/16))]
  · exact Real.exp_le_exp.mpr (Real.rpow_le_rpow_of_exponent_le hL (by linarith))
  exact Real.exp_le_exp.mpr (Real.rpow_le_rpow_of_exponent_le hL (by linarith))

lemma large_cut {ε : ℝ} (he : 0 < ε) (he1 : ε < 1) :
    ∀ᶠ H : ℕ in atTop, Real.exp ((Real.log (H:ℝ)) ^ (1-ε/16) / 4000) ≤
      ((Cut ε H - 1:ℕ) : ℝ) := by
  have h := (tendsto_rpow_atTop (show 0 < 1-ε/16 by linarith)).comp log_up
  filter_upwards [h.eventually_ge_atTop 20] with H hL
  set L := Real.log (H:ℝ) ^ (1-ε/16)
  change 20 ≤ L at hL
  have hl : Real.exp L < (Cut ε H:ℝ)+1 := Nat.lt_floor_add_one _
  have hu : 3 ≤ Real.exp (L/2) := by linarith [Real.add_one_le_exp (L/2)]
  have hv : Real.exp (L/2) ^ 2 = Real.exp L := by rw [sq,← Real.exp_add,add_halves]
  have hw : 1 ≤ Cut ε H := Nat.le_floor (by push_cast;linarith [Real.add_one_le_exp L])
  rw [Nat.cast_sub hw,Nat.cast_one]
  apply (Real.exp_le_exp.mpr (show L/4000 ≤ L/2 by linarith)).trans
  nlinarith

end Ogp
end
