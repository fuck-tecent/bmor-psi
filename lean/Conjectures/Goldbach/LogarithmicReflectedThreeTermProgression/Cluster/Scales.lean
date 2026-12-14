import Conjectures.Goldbach.LogarithmicReflectedThreeTermProgression.Cluster.EulerTail
import Conjectures.Goldbach.LogarithmicReflectedThreeTermProgression.Cluster.Starts

/- Derived from FixedDiameterClusterPowerExceptions.Scales in the same project. -/

/-! A common power scale for the wheel, the sieve and the Fourier truncation. -/

namespace FixedCluster
open Finset Filter
noncomputable section

def cut (X : ℕ) := ⌊Real.log X / 100000⌋₊
def scale (X : ℕ) := (X : ℝ) ^ (1/1000 : ℝ)
def lev (X : ℕ) := ⌊scale X⌋₊
def lg (X : ℕ) := 1 + Nat.log 2 X
def wh (X : ℕ) := primorial (cut X)

theorem scale_pow (X n : ℕ) : (scale X)^n = (X:ℝ)^((n:ℝ)/1000) := by
  rw [scale, ← Real.rpow_mul_natCast (by positivity)]
  congr 1
  ring

theorem scale_pow_full (X : ℕ) : (scale X)^1000 = (X : ℝ) := by
  rw [scale_pow]
  norm_num

theorem scale_tendsto : Tendsto scale atTop atTop :=
  (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/1000)).comp tendsto_natCast_atTop_atTop

theorem cut_tendsto : Tendsto cut atTop atTop := euler_cut_tendsto

theorem wh_pos (X : ℕ) : 0 < wh X := by
  exact primorial_pos _

theorem lev_le_scale (X : ℕ) : (lev X : ℝ) ≤ scale X :=
  Nat.floor_le (by unfold scale; positivity)

theorem pow_cut_le_scale {X : ℕ} (hX : 1 ≤ X) : (4:ℝ)^cut X ≤ scale X := by
  have hx : 1 ≤ (X:ℝ) := by exact_mod_cast hX
  have hxl := Real.log_nonneg hx
  have hD : (cut X : ℝ) ≤ Real.log X / 100000 := Nat.floor_le (by positivity)
  apply (Real.log_le_log_iff (by positivity) (by unfold scale; positivity)).mp
  rw [Real.log_pow, scale, Real.log_rpow (by positivity)]
  have h4 := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 4)
  have h := mul_le_mul_of_nonneg_left h4 (Nat.cast_nonneg (α := ℝ) (cut X))
  linarith

theorem wh_le_scale {X : ℕ} (hX : 1 ≤ X) : (wh X : ℝ) ≤ scale X :=
  le_trans (by exact_mod_cast primorial_le_four_pow (cut X)) (pow_cut_le_scale hX)

theorem cut_le_log {X : ℕ} (hX : 1 ≤ X) : cut X ≤ Nat.log 2 X := by
  apply Nat.le_log_of_pow_le (by decide)
  have hx : 1 ≤ (X:ℝ) := by exact_mod_cast hX
  have ht : (2:ℝ)^cut X ≤ X := calc
    _ ≤ (4:ℝ)^cut X := by gcongr; norm_num
    _ ≤ scale X := pow_cut_le_scale hX
    _ ≤ (X:ℝ)^((1:ℝ)) := Real.rpow_le_rpow_of_exponent_le hx (by norm_num)
    _ = _ := Real.rpow_one _
  exact_mod_cast ht

theorem lg_tendsto : Tendsto lg atTop atTop := by
  apply tendsto_atTop_mono' _ _ cut_tendsto
  filter_upwards [eventually_ge_atTop 1] with X hX
  exact (cut_le_log hX).trans (Nat.le_add_left _ _)

theorem wh_ratio {X : ℕ} :
    (1:ℝ) ≤ (wh X : ℝ) / (wh X).totient := by
  have ht := Nat.totient_pos.mpr (wh_pos X)
  rw [one_le_div (by positivity)]
  exact_mod_cast Nat.totient_le (wh X)

theorem scale_linear {X : ℕ} (ht : 100 ≤ scale X) : 100 * scale X ≤ X := by
  have ht1 : 1 ≤ scale X := by linarith
  calc
    _ ≤ scale X * scale X := by gcongr
    _ = (scale X)^2 := (sq _).symm
    _ ≤ (scale X)^1000 := pow_le_pow_right₀ ht1 (by decide)
    _ = _ := scale_pow_full _

theorem wh_linear {X : ℕ} (hX : 1 ≤ X) (ht : 100 ≤ scale X) : 100 * wh X ≤ X := by
  have hb := (mul_le_mul_of_nonneg_left (wh_le_scale hX) (by norm_num : (0:ℝ) ≤ 100)).trans
    (scale_linear ht)
  exact_mod_cast hb

theorem lev_linear {X : ℕ} (ht : 100 ≤ scale X) : 100 * lev X ≤ X := by
  have hb := (mul_le_mul_of_nonneg_left (lev_le_scale X) (by norm_num : (0:ℝ) ≤ 100)).trans
    (scale_linear ht)
  exact_mod_cast hb

theorem starts_many {X b : ℕ} (hX : 1 ≤ X) (ht : 100 ≤ scale X) (hb : b < wh X) :
    (scale X)^998 ≤ ((starts X (wh X) b).card : ℝ) := by
  have ht1 : 1 ≤ scale X := by linarith
  have ht0 : 0 < scale X := by linarith
  have hb' := starts_lower (wh_pos X) hb (wh_linear hX ht)
  apply le_of_mul_le_mul_left _ (show 0 < 30 * scale X by positivity)
  calc
    _ ≤ (scale X * scale X) * (scale X)^998 := by gcongr; linarith
    _ = (scale X)^1000 := by rw [← sq, ← pow_add]
    _ = (X:ℝ) := scale_pow_full _
    _ ≤ 30 * (wh X : ℝ) * (starts X (wh X) b).card := by exact_mod_cast hb'
    _ ≤ _ := by gcongr; exact wh_le_scale hX

end
end FixedCluster
