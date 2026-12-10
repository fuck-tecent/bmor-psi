import Conjectures.Goldbach.PostgrhRudnevIncidenceAndSumProduct.FordUpperSummation
import Conjectures.Goldbach.PostgrhRudnevIncidenceAndSumProduct.FordUpperOrderMoment

namespace Conjectures.Goldbach.Ford.Order

open Real Erdos859Verification Filter

private noncomputable def profile (a v : ℝ) : ℝ :=
  (1 + (a-v)^2) / ((a+1)*(1 + exp (log 2 * (a-v))))

private theorem profile_nonneg {a v : ℝ} (ha : 0 ≤ a) : 0 ≤ profile a v := by
  unfold profile
  positivity

private theorem deficit_to_profile {k : ℕ} (hk : 0 < k) {v : ℝ} (hv : 0 ≤ v) :
    fordDeficitMoment k v ≤ 55296 * profile k v := by
  have ha : (1:ℝ) ≤ k := by exact_mod_cast hk
  have hd := fordDeficitMoment_bound hk hv
  rw [rpow_def_of_pos (by norm_num : (0:ℝ)<2)] at hd
  apply hd.trans
  unfold profile
  rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
  have hprod : 0 ≤ (1 + ((k:ℝ)-v)^2) * (1 + exp (log 2 * ((k:ℝ)-v))) := by positivity
  nlinarith only [mul_nonneg (sub_nonneg.mpr ha) hprod]

private theorem profile_shift {a v : ℝ} (ha : 1 ≤ a) :
    profile a v ≤ 18 * profile (a+1) v := by
  let t := a + 1 - v
  have heq : exp (log 2 * t) = 2 * exp (log 2 * (a-v)) := by
    rw [show log 2 * t = log 2 + log 2*(a-v) by dsimp [t]; ring, exp_add, exp_log (by norm_num)]
  have hn : 1 + (a-v)^2 ≤ 3*(1+t^2) := by
    dsimp [t]
    nlinarith only [sq_nonneg (a-v+2), sq_nonneg (a-v+1)]
  have ha' : a+1+1 ≤ 3*(a+1) := by linarith
  have he : 1 + exp (log 2 * t) ≤ 2*(1+exp (log 2*(a-v))) := by rw [heq]; linarith
  unfold profile
  rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
  change (1+(a-v)^2)*((a+1+1)*(1+exp (log 2*t))) ≤ _
  calc
    _ ≤ (3*(1+t^2)) * ((3*(a+1)) * (2*(1+exp (log 2*(a-v))))) := by gcongr
    _ = _ := by dsimp [t]; ring

/-- The marked-coordinate recurrence transfers the deficit estimate to the envelope. -/
theorem sharpEnvelopeMoment : SharpEnvelope := by
  let K : ℝ := 55296 * (2+80*18)
  have hK : 4 ≤ K := by norm_num [K]
  refine ⟨K, by linarith, ?_⟩
  unfold envelopeBound
  filter_upwards [eventually_ge_atTop 1] with v hv
  intro k hk hcap
  have hv0 : 0 < (v:ℝ) := by exact_mod_cast hv
  have hv1 : (1:ℝ) ≤ v := by exact_mod_cast hv
  have hl : 0 < log (2:ℝ) := log_pos (by norm_num)
  rw [mul_div_assoc]
  change fordUnitEnvelopeMoment k v ≤ K * profile k v
  cases k with
  | zero => omega
  | succ k =>
    by_cases h : k = 0
    · subst k
      apply (fordUnitEnvelopeMoment_le_one _ _).trans
      unfold profile
      norm_num only [Nat.zero_add, Nat.cast_one, Nat.cast_zero, zero_add, Nat.reduceAdd]
      rw [← mul_div_assoc, le_div_iff₀ (by positivity)]
      have he : exp (log 2*(1-(v:ℝ))) ≤ 1 := exp_le_one_iff.mpr
        (mul_nonpos_of_nonneg_of_nonpos hl.le (by linarith))
      nlinarith only [he,hK,mul_nonneg (show 0 ≤ K by linarith) (sq_nonneg (1-(v:ℝ)))]
    have hkpos : 0 < k := Nat.pos_of_ne_zero h
    have hpre := (deficit_to_profile hkpos hv0.le).trans
      (mul_le_mul_of_nonneg_left (profile_shift (v := (v:ℝ)) (show (1:ℝ) ≤ k by exact_mod_cast hkpos))
        (by norm_num : (0:ℝ) ≤ 55296))
    have hcur := deficit_to_profile (Nat.succ_pos k) hv0.le
    have hcap' : (k:ℝ)+1 ≤ 10*(v:ℝ) := by exact_mod_cast hcap
    have hcoef : ((k:ℝ)+1)*(4/((v:ℝ)*log 2)) ≤ 80 := by
      rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
      have hl' : (1:ℝ)/2 ≤ log 2 := by linarith [log_two_gt_d9]
      linarith [mul_le_mul_of_nonneg_left hl' hv0.le]
    have hprof := profile_nonneg (v := (v:ℝ)) (show 0 ≤ (k:ℝ)+1 by positivity)
    have hrec := envelope_recurrence (k := k) (v := v) hv
    have hparts := add_le_add (mul_le_mul_of_nonneg_left hcur (by norm_num : (0:ℝ) ≤ 2))
      (mul_le_mul_of_nonneg_left hpre (by positivity : 0 ≤ ((k:ℝ)+1)*(4/((v:ℝ)*log 2))))
    have hmain := hrec.trans hparts
    push_cast at hmain ⊢
    have hb := mul_le_mul_of_nonneg_right hcoef
      (mul_nonneg (by norm_num : (0:ℝ) ≤ 55296) (mul_nonneg (by norm_num : (0:ℝ) ≤ 18) hprof))
    dsimp [K]
    linarith only [hmain,hb]

end Conjectures.Goldbach.Ford.Order