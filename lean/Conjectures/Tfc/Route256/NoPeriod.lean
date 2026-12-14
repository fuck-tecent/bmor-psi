import Conjectures.Tfc.Route256.ReconstructedMass
import Mathlib.Algebra.Ring.Periodic
namespace GroundTilt
open TfcRoute251
theorem no_period {f : X3 → ℝ} (M : ℝ) (hM : ∀ x, |f x| * (1+‖x‖^2/100) ≤ M)
    {x : X3} (hx : f x ≠ 0) {a : X3} (hp : Function.Periodic f a) : a = 0 := by
  by_contra ha
  have hpos := abs_pos.mpr hx
  have na := norm_pos_iff.mpr ha
  let B := 100*(|M|/|f x|+1)
  obtain ⟨n, hn⟩ := exists_nat_gt ((B+‖x‖)/‖a‖)
  have hn' := (div_lt_iff₀ na).mp hn
  let z := x+n • a
  have hnorm : ‖(n • a)‖ = (n:ℝ)*‖a‖ := by
    rw [←Nat.cast_smul_eq_nsmul ℝ, norm_smul_of_nonneg (by positivity)]
  have hsub : ‖n • a‖ ≤ ‖z‖ + ‖x‖ := by simpa [z] using norm_sub_le z x
  have hlarge : B < ‖z‖ := by linarith
  have hB : 1 ≤ B := by dsimp [B]; linarith [div_nonneg (abs_nonneg M) hpos.le]
  have hr : M < |f x| * B /100 := by
    dsimp [B]
    field_simp
    nlinarith [le_abs_self M]
  have hz := hM z
  rw [show f z = f x from hp.nsmul n x] at hz
  have hsq : B < ‖z‖^2 := by nlinarith [mul_nonneg (norm_nonneg z) (show 0 ≤ ‖z‖-1 by linarith)]
  nlinarith [mul_lt_mul_of_pos_left hsq hpos]
end GroundTilt
