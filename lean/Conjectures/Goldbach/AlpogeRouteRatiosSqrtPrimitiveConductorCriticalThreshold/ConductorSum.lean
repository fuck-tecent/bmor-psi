import Conjectures.Goldbach.AlpogeRouteRatiosSqrtPrimitiveConductorCriticalThreshold.Threshold
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.FieldSimp

open Finset
namespace RatiosThreshold

private theorem normalize_power (n q a s : ℝ) (hn : 0 < n) (hq : 0 ≤ q) :
    n^a*q^s = n^(a+s-1)*n*(q/n)^s := by
  rw [Real.div_rpow hq hn.le, Real.rpow_sub hn, Real.rpow_add hn, Real.rpow_one]
  field_simp [hn.ne', (Real.rpow_pos_of_pos hn s).ne']

theorem weighted_sum {n φ X : ℝ} (hn : 0 < n) (hφ : 0 < φ) (hX : 0 < X)
    (D : Finset ℕ) (a t : ℝ)
    (limit : n/φ * ∑ q ∈ D, ((q:ℝ)/n)^t ≤ 646*(n/X)^(1/24 : ℝ)) :
    n^a/φ * ∑ q ∈ D, (q:ℝ)^t ≤
      646*X^(-(1/24:ℝ))*n^(a+t+1/24-1) := by
  calc
    _ = n^(a+t-1)*(n/φ * ∑ q ∈ D, ((q:ℝ)/n)^t) := by
      simp only [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro q _
      have h := normalize_power n q a t hn (by positivity)
      calc
        n^a/φ * (q:ℝ)^t = (n^a*(q:ℝ)^t)/φ := by ring
        _ = _ := by rw [h]; ring
    _ ≤ n^(a+t-1)*(646*(n/X)^(1/24 : ℝ)) :=
      mul_le_mul_of_nonneg_left limit (Real.rpow_nonneg hn.le _)
    _ = _ := by
      rw [Real.div_rpow hn.le hX.le, Real.rpow_neg hX.le,
        show a+t+1/24-1 = (a+t-1)+(1/24:ℝ) by ring,Real.rpow_add hn]
      ring

theorem two_weight_bound {n φ X : ℝ} (hn : 0 < n) (hφ : 0 < φ) (hx : 0 < X)
    (hxn : X ≤ n) (D : Finset ℕ) (a s v : ℝ) (hv : 0 ≤ v)
    (hs : 1/2 ≤ s) (ht : 1/2 ≤ s-v)
    (wgt : ∀ t : ℝ, 1/2 ≤ t →
      n/φ * ∑ q ∈ D, ((q:ℝ)/n)^t ≤ 646*(n/X)^(1/24 : ℝ)) :
    n^a/φ * (64*(∑ q ∈ D, (q:ℝ)^(s-v)) + (1/8)*(∑ q ∈ D, (q:ℝ)^s)) ≤
      (64*X^(-v)+1/8)*646*X^(-(1/24:ℝ))*n^(a+s+1/24-1) := by
  let C := 646*X^(-(1/24:ℝ))*n^(a+s+1/24-1)
  have cpos : 0 ≤ C := by dsimp [C]; positivity
  have main := weighted_sum hn hφ hx D a s (wgt s hs)
  have decay := weighted_sum hn hφ hx D a (s-v) (wgt (s-v) ht)
  have fac : n^(a+(s-v)+1/24-1) = n^(a+s+1/24-1)*n^(-v) := by
    rw [← Real.rpow_add hn]; ring_nf
  rw [fac] at decay
  have mono : n^(-v) ≤ X^(-v) :=
    Real.rpow_le_rpow_of_nonpos hx hxn (by linarith)
  have dec' : n^a/φ*(∑ q ∈ D, (q:ℝ)^(s-v)) ≤ C*X^(-v) :=
    decay.trans (by dsimp [C]; rw [←mul_assoc]; exact mul_le_mul_of_nonneg_left mono cpos)
  have h := add_le_add (mul_le_mul_of_nonneg_left dec' (by norm_num : (0:ℝ)≤64))
    (mul_le_mul_of_nonneg_left main (by norm_num : (0:ℝ)≤1/8))
  dsimp [C] at h
  linarith only [h]

end RatiosThreshold
