import Mathlib
namespace FourBox
open Real

lemma compare {X H C : ℝ} {b n : ℕ} (hb : 2 ≤ b) (hc : (b:ℝ)^2 ≤ C)
    (hx : 16 ≤ X) (hcx : C^4 ≤ X) (hh : √X ≤ H) (hu : H ≤ C * X)
    (hlo : H/C ≤ (b:ℝ)^n) (hhi : (b:ℝ)^n ≤ C * H) :
    1 ≤ log X ∧ 0 ≤ log (H/√X) ∧ log (H/√X) ≤ log X ∧
    (n:ℝ) ≤ 4*log X ∧ log X ≤ 4*log b*n := by
  have hb' : 2 ≤ (b:ℝ) := by exact_mod_cast hb
  have hc' : 4 ≤ C := by nlinarith
  have cp : 0 < C := by linarith
  have xp : 0 < X := by linarith
  have bp : 0 < (b:ℝ) := by linarith
  have hp : 0 < H := (sqrt_pos.mpr xp).trans_le hh
  have hl : 1 ≤ log X := by
    have h := log_le_log (by norm_num : (0:ℝ)<2^4) (show (2:ℝ)^4 ≤ X by linarith)
    rw [log_pow] at h
    norm_num at h
    linarith [log_two_gt_d9]
  have hlc := log_le_log (by positivity) hcx
  rw [log_pow] at hlc
  norm_num at hlc
  have hll := log_le_log (by positivity) hlo
  have hlh := log_le_log (by positivity) hhi
  have hlx := log_le_log (by positivity) hh
  have hlu := log_le_log hp hu
  rw [log_div hp.ne' cp.ne',log_pow] at hll
  rw [log_pow,log_mul cp.ne' hp.ne'] at hlh
  rw [log_mul cp.ne' xp.ne'] at hlu
  rw [log_sqrt xp.le] at hlx
  rw [log_div hp.ne' (by positivity),log_sqrt xp.le]
  refine ⟨hl,by linarith,by linarith,?_,by linarith⟩
  have hbl : 1/2 ≤ log b := by linarith [log_le_log (by norm_num) hb', log_two_gt_d9]
  nlinarith [Nat.cast_nonneg (α:=ℝ) n]
end FourBox
