import Mathlib

/-!
Costs of the three pointwise estimates from Heath-Brown, *The divisor
function d₃(n) in arithmetic progressions*, Acta Arith. 47 (1986), §§4–7,
when the target level is 9/17. We multiply the error by the modulus
before comparison, so a harmonic sum will suffice in the mean estimate.
-/

noncomputable section
namespace Dwork.Tau.Mean.Outer

variable {X q U V W e C D : ℝ}

private lemma cost {M : ℝ} (hx : 0 < X) (hq : 0 < q) (hM : 0 < M)
    (h : Real.log q + Real.log M ≤ (1 - e) * Real.log X) :
    q * (X ^ (e / 2) * M) ≤ X ^ (1 - e / 2) := by
  apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
  rw [Real.log_mul hq.ne' (by positivity), Real.log_mul (by positivity) hM.ne',
    Real.log_rpow hx, Real.log_rpow hx]
  linarith only [h]

lemma small_cost (hX : 1 ≤ X) (hq : 0 < q) (hU : 0 < U) (he : 0 < e)
    (hQ : q ≤ X ^ (9 / 17 - e)) (hu : U ≤ X ^ (7 / 34 : ℝ)) :
    q * (X ^ (e / 2) * (Real.sqrt q * U)) ≤ X ^ (1 - e / 2) := by
  have hx : 0 < X := by positivity
  have h₁ := Real.log_le_log hq hQ
  have h₂ := Real.log_le_log hU hu
  rw [Real.log_rpow hx] at h₁ h₂
  apply cost hx hq (by positivity)
  rw [Real.log_mul (by positivity) hU.ne', Real.log_sqrt hq.le]
  linarith only [h₁, h₂, mul_nonneg he.le (Real.log_nonneg hX)]

lemma principal_cost (hX : 1 ≤ X) (hq : 0 < q) (hU : 0 < U) (hV : 0 < V)
    (hW : 0 < W) (he : 0 < e) (hQ : q ≤ X ^ (9 / 17 - e)) (huv : U ≤ V) (hvw : V ≤ W)
    (hp : U * V * W ≤ X) (hw : W ≤ X ^ (7 / 17 : ℝ)) :
    q * (X ^ (e / 2) * (q ^ (5 / 6 : ℝ) + q ^ (1 / 4 : ℝ) * Real.sqrt (U * V) +
      Real.sqrt (q * W))) ≤ 3 * X ^ (1 - e / 2) := by
  have hx : 0 < X := by positivity
  have h₁ := Real.log_le_log hq hQ
  have h₂ := Real.log_le_log hW hw
  rw [Real.log_rpow hx] at h₁ h₂
  have hx₀ := Real.log_nonneg hX
  have he₀ := mul_nonneg he.le hx₀
  have ht := Real.log_le_log (by positivity) hp
  rw [Real.log_mul (by positivity) hW.ne', Real.log_mul hU.ne' hV.ne'] at ht
  have h₃ : Real.log U + Real.log V ≤ 2 / 3 * Real.log X := by
    linarith only [ht, Real.log_le_log hU huv, Real.log_le_log hV hvw]
  have hmain (x : ℝ) : 3 * x = x + x + x := by ring
  rw [hmain, mul_add, mul_add, mul_add, mul_add]
  refine add_le_add (add_le_add (cost hx hq (by positivity) ?_)
    (cost hx hq (by positivity) ?_)) (cost hx hq (by positivity) ?_)
  · rw [Real.log_rpow hq]
    linarith only [h₁, he₀, hx₀]
  · rw [Real.log_mul (by positivity) (by positivity), Real.log_rpow hq,
      Real.log_sqrt (by positivity), Real.log_mul hU.ne' hV.ne']
    linarith only [h₁, h₃, he₀, hx₀]
  · rw [Real.log_sqrt (by positivity), Real.log_mul hq.ne' hW.ne']
    linarith only [h₁, h₂, he₀]

/-- This range leaves precisely seven copies of the gap e before the
eighth-power loss of 3e. The bound uses U ≤ V and U V W ≤ X. -/
lemma large_cost (hX : 1 ≤ X) (hq : 0 < q) (hU : 0 < U) (hV : 0 < V) (hW : 0 < W)
    (hQ : q ≤ X ^ (9 / 17 - e)) (huv : U ≤ V) (hp : U * V * W ≤ X)
    (hw : X ^ (25 / 51 : ℝ) ≤ W) (hC : 0 < C)
    (hb : q * D ^ 8 ≤ C * X ^ (3 * e) * V ^ 6 * W ^ 2 * U ^ 7) :
    q * D ≤ max 1 C * X ^ (1 - e / 2) := by
  have hx : 0 < X := by positivity
  rcases le_or_gt D 0 with hd | hd
  · exact (mul_nonpos_of_nonneg_of_nonpos hq.le hd).trans (by positivity)
  have h₁ := Real.log_le_log hq hQ
  have h₂ := Real.log_le_log (by positivity) hw
  rw [Real.log_rpow hx] at h₁ h₂
  have ht := Real.log_le_log (by positivity) hp
  rw [Real.log_mul (by positivity) hW.ne', Real.log_mul hU.ne' hV.ne'] at ht
  have h₃ : 7 * Real.log q + 6 * Real.log V + 2 * Real.log W + 7 * Real.log U ≤
      (8 - 7 * e) * Real.log X := by
    linarith only [ht, h₁, h₂, Real.log_le_log hU huv]
  have h₄ : Real.log C ≤ 8 * Real.log (max 1 C) := by
    linarith only [Real.log_le_log hC (le_max_right (1 : ℝ) C),
      Real.log_nonneg (le_max_left (1 : ℝ) C)]
  have h₅ := Real.log_le_log (by positivity) hb
  rw [Real.log_mul hq.ne' (by positivity), Real.log_pow,
    Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity), Real.log_mul hC.ne' (by positivity),
    Real.log_rpow hx, Real.log_pow, Real.log_pow, Real.log_pow] at h₅
  push_cast at h₅
  apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
  rw [Real.log_mul hq.ne' hd.ne', Real.log_mul (by positivity) (by positivity), Real.log_rpow hx]
  linarith only [h₃, h₄, h₅]

end Dwork.Tau.Mean.Outer
