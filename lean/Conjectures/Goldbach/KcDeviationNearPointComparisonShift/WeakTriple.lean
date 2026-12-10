import Conjectures.Goldbach.KcDeviationNearPointComparisonShift.WeakProduct

noncomputable section
open Finset
namespace KcNpcShift

/-- The exponent and the constant are fixed before the grid, scales and samples. -/
theorem grid_triple_gain {ι : Type*} (w B F G K : ℝ) (hw : 0 < w) (hw1 : w ≤ 1)
    (hB : 0 ≤ B) (hF : 0 ≤ F) (hG : 0 ≤ G) (hK : 0 ≤ K) :
    ∃ C : ℝ, 0 < C ∧ ∀ (S : Finset ι) (f g k : ι → ℝ) (h z L : ℝ),
      0 < h → 1 ≤ z → 0 ≤ L →
      (∀ i ∈ S, 0 ≤ f i) → (∀ i ∈ S, 0 ≤ g i) → (∀ i ∈ S, 0 ≤ k i) →
      (∀ i ∈ S, f i ≤ B * h * z ^ (-(1/2 : ℝ))) →
      GridWeak S f (F * h * z ^ (w/128)) (1/2 - 2*(w/128)) →
      GridWeak S g (G * h) (1/2 - 2*(w/128)) →
      GridWeak S k (K * L) w →
      (∑ i ∈ S, f i * g i * k i) ≤ C * h ^ 2 * L * z ^ (-(w/4)) := by
  let a := 1/2 - 2*(w/128)
  let b := a * (1-w)
  let t := b + a + w
  let p := -(1/2 : ℝ) * w + (w/128) * (1-w)
  let D := B ^ w * F ^ (1-w)
  let Z := ∑' n : ℕ, 1 / (n : ℝ) ^ t
  let H := ((D * (2:ℝ)^b * (G * (2:ℝ)^a)) * (2:ℝ)^(b+a)) * (K * (2:ℝ)^w) * Z
  have ha : 0 ≤ a := by unfold a; linarith
  have hb : 0 ≤ b := mul_nonneg ha (sub_nonneg.mpr hw1)
  have ht : 1 < t := by unfold t b a; nlinarith [sq_nonneg w]
  have hp : p ≤ -(w/4) := by unfold p; nlinarith [sq_nonneg w]
  have hD : 0 ≤ D := by unfold D; positivity
  have hZ : 0 ≤ Z := tsum_nonneg (fun _ => by positivity)
  have hH : 0 ≤ H := by unfold H; positivity
  refine ⟨max 1 H, lt_of_lt_of_le zero_lt_one (le_max_left _ _), ?_⟩
  intro S f g k h z L hh hz hL fnn gnn knn hcap hf hg hk
  have hz0 : 0 < z := zero_lt_one.trans_le hz
  have factor :
      (B * h * z ^ (-(1/2 : ℝ))) ^ w * (F * h * z ^ (w/128)) ^ (1-w) =
        D * h * z ^ p := by
    have he : h ^ w * h ^ (1-w) = h := by
      rw [← Real.rpow_add hh, show w + (1-w) = 1 by ring, Real.rpow_one]
    unfold D p
    rw [Real.mul_rpow (mul_nonneg hB hh.le) (by positivity),
      Real.mul_rpow hB hh.le,
      Real.mul_rpow (mul_nonneg hF hh.le) (by positivity),
      Real.mul_rpow hF hh.le, Real.rpow_add hz0,
      Real.rpow_mul hz0.le (-(1/2 : ℝ)) w,
      Real.rpow_mul hz0.le (w/128) (1-w)]
    calc
      _ = B ^ w * F ^ (1-w) * (h ^ w * h ^ (1-w)) *
          ((z ^ (-(1/2 : ℝ))) ^ w * (z ^ (w/128)) ^ (1-w)) := by ring
      _ = _ := by rw [he]
  have hf' : GridWeak S f (D * h * z ^ p) b := by
    rw [← factor]
    exact hf.cap fnn hcap hw.le hw1
  have hfg := hf'.mul hg fnn gnn (by positivity) hb ha
  have hall := hfg.mul hk (fun i hi => mul_nonneg (fnn i hi) (gnn i hi)) knn
    (by positivity) (add_nonneg hb ha) hw.le
  have hsum := hall.sum_le (by positivity) ht
  calc
    _ ≤ _ := hsum
    _ = H * h ^ 2 * L * z ^ p := by
      change (((D * h * z ^ p * (2:ℝ)^b * (G * h * (2:ℝ)^a)) *
        (2:ℝ)^(b+a)) * (K * L * (2:ℝ)^w)) * Z = _
      unfold H
      ring
    _ ≤ H * h ^ 2 * L * z ^ (-(w/4)) :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hz hp) (by positivity)
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_right 1 H) (sq_nonneg h)) hL) (by positivity)

end KcNpcShift
end
