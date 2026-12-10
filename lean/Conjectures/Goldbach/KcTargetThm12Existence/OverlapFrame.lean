import Mathlib
import Conjectures.Goldbach.KcTargetThm12Existence.StoreAllCounts

open ChowlaRUON ChowlaRMC
open KcThm26.CM

namespace KCSevenOverlap

theorem det_dvd_of_common_frame {g : ℤ} {w v z : Point}
    (hv : Int.gcd v.1 v.2 = 1) (hwv : g ∣ det w v) (hzv : g ∣ det z v) :
    g ∣ det w z := by
  have h₁ : g ∣ det v w := by
    rw [det_flip w v]
    exact dvd_neg.mpr hwv
  have h₂ : g ∣ det v z := by
    rw [det_flip z v]
    exact dvd_neg.mpr hzv
  rw [det_in_basis hv]
  exact (h₂.mul_left _).sub (h₁.mul_right _)

theorem coord_gcd_one {w z : Point} (hw : Int.gcd w.1 w.2 = 1)
    (hz : Int.gcd z.1 z.2 = 1) (g t : ℤ) (hdet : det w z = g * t) :
    Int.gcd (coord w z) t = 1 := by
  let d := Int.gcd (coord w z) t
  have hd1 : (d : ℤ) ∣ coord w z := Int.gcd_dvd_left _ _
  have hd2 : (d : ℤ) ∣ t := Int.gcd_dvd_right _ _
  obtain ⟨h₁, h₂⟩ := COORDS_decomp w z (COORDS_det_wstar w hw)
  change z.1 = coord w z * w.1 + det w z * (wstar w).1 at h₁
  change z.2 = coord w z * w.2 + det w z * (wstar w).2 at h₂
  have hdz1 : (d : ℤ) ∣ z.1 := by
    rw [h₁, hdet]
    exact (hd1.mul_right _).add ((hd2.mul_left _).mul_right _)
  have hdz2 : (d : ℤ) ∣ z.2 := by
    rw [h₂, hdet]
    exact (hd1.mul_right _).add ((hd2.mul_left _).mul_right _)
  exact Nat.dvd_one.mp (hz ▸ Int.dvd_gcd hdz1 hdz2)

def frameHeight (w z : Point) (g : ℤ) : ℤ := -det w z / g

/-- The determinant equations give the scaled coordinates and their primitivity. -/
theorem changed_coordinates {w v z : Point} (hw : Int.gcd w.1 w.2 = 1)
    (hv : Int.gcd v.1 v.2 = 1) (hz : Int.gcd z.1 z.2 = 1)
    {g e e' s b b' : ℤ} (hg : g ≠ 0)
    (h₁ : det w v = -g * (e * (b - e' * s)))
    (h₂ : det z v = -g * (e' * (b' - e * s))) :
    let u := frameHeight w z g
    det w z = -g * u ∧ Int.gcd (coord w z) u = 1 ∧
      Int.gcd (coord w v) (e * (b - e' * s)) = 1 ∧
      coord w z * e * (b - e' * s) - u * coord w v = e' * (b' - e * s) := by
  dsimp only
  have h₁d : -g ∣ det w v := ⟨_, h₁⟩
  have h₂d : -g ∣ det z v := ⟨_, h₂⟩
  obtain ⟨u, hu⟩ := det_dvd_of_common_frame hv h₁d h₂d
  have hU : frameHeight w z g = u := by
    rw [frameHeight, hu, neg_mul, neg_neg, Int.mul_ediv_cancel_left _ hg]
  rw [hU]
  refine ⟨hu, coord_gcd_one hw hz (-g) u hu, coord_gcd_one hw hv (-g) _ h₁, ?_⟩
  have hframe := det_in_basis hw z v
  rw [h₁, h₂, hu] at hframe
  apply mul_left_cancel₀ (neg_ne_zero.mpr hg)
  linear_combination -hframe

/-- The determinant bound in (C.22) follows from the common strip of the three positions. -/
theorem overlap_det_bound {r s₀ Y e e' : ℝ} {w v z : Point} {g : ℤ}
    (hY : 0 ≤ Y) (he : 0 ≤ e) (he' : 0 ≤ e') (hg : 0 < g)
    (hws : 1 ≤ s₀ * tau r w) (hws' : s₀ * tau r w ≤ 16)
    (hvs : 1 ≤ s₀ * tau r v)
    (hzs : 1 ≤ s₀ * tau r z) (hzs' : s₀ * tau r z ≤ 16)
    (h₁ : |(det w v : ℝ)| ≤ 3 * (g : ℝ) * e * Y)
    (h₂ : |(det z v : ℝ)| ≤ 3 * (g : ℝ) * e' * Y)
    {u : ℤ} (hu : det w z = -g * u) :
    |(u : ℝ)| ≤ 48 * Y * (e + e') := by
  have hv0 : 0 ≤ s₀ * tau r v := zero_le_one.trans hvs
  have hw0 : 0 ≤ s₀ * tau r w := zero_le_one.trans hws
  have hz0 : 0 ≤ s₀ * tau r z := zero_le_one.trans hzs
  have hframe :
      (det w z : ℝ) * (s₀ * tau r v) =
        (det w v : ℝ) * (s₀ * tau r z) - (det z v : ℝ) * (s₀ * tau r w) := by
    unfold tau det
    push_cast
    ring
  have hA : |(det w v : ℝ)| * (s₀ * tau r z) ≤ (3 * (g : ℝ) * e * Y) * 16 :=
    mul_le_mul h₁ hzs' hz0 (by positivity)
  have hB : |(det z v : ℝ)| * (s₀ * tau r w) ≤ (3 * (g : ℝ) * e' * Y) * 16 :=
    mul_le_mul h₂ hws' hw0 (by positivity)
  have h :
      |(det w v : ℝ) * (s₀ * tau r z) - (det z v : ℝ) * (s₀ * tau r w)| ≤
        |(det w v : ℝ) * (s₀ * tau r z)| + |(det z v : ℝ) * (s₀ * tau r w)| := by
    simpa only [← sub_eq_add_neg, abs_neg] using
      abs_add_le ((det w v : ℝ) * (s₀ * tau r z)) (-((det z v : ℝ) * (s₀ * tau r w)))
  rw [← hframe, abs_mul, abs_of_nonneg hv0, abs_mul, abs_of_nonneg hz0, abs_mul, abs_of_nonneg hw0] at h
  have hd : |(det w z : ℝ)| ≤ (g : ℝ) * (48 * Y * (e + e')) := by
    calc
      _ ≤ |(det w z : ℝ)| * (s₀ * tau r v) := le_mul_of_one_le_right (abs_nonneg _) hvs
      _ ≤ _ := by nlinarith only [h, hA, hB]
  rw [hu, Int.cast_mul, Int.cast_neg, abs_mul, abs_neg, abs_of_pos (by exact_mod_cast hg)] at hd
  exact le_of_mul_le_mul_left hd (by exact_mod_cast hg)

end KCSevenOverlap
