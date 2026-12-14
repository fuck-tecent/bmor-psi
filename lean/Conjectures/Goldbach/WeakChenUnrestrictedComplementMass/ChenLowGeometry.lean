import Conjectures.Goldbach.WeakChenUnrestrictedComplementMass.ChenLowBase

/-! Length, cardinality and exponent bounds for one switched box. -/
noncomputable section
namespace ChenBox
open Finset Filter Goldbach.Dyadic2k.HighModulus Dyadic2k.P3star

theorem log_pos_of_k {k : ℕ} (hk : 0 < k) : 0 < Real.log (radius k) := by
  apply Real.log_pos
  unfold radius
  exact_mod_cast (one_lt_pow₀ (by decide : (1:ℕ) < 2) hk.ne')

theorem log_dyadic_bound {k r : ℕ} (hr : 0 < r) (h : r ≤ 2^k) :
    (Nat.log 2 r : ℝ) ≤ (Real.log 2)⁻¹ * Real.log (radius k) := by
  have ht : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hh : (2:ℝ) ^ (Nat.log 2 r) ≤ radius k := by
    unfold radius
    exact_mod_cast (Nat.pow_log_le_self 2 hr.ne').trans h
  rw [← div_eq_inv_mul, le_div_iff₀ ht]
  simpa only [Real.log_pow] using Real.log_le_log (by positivity) hh

theorem primeInterval_card (D X : ℕ) : (primeInterval D X).card ≤ X := by
  exact (card_filter_le _ _).trans (by rw [Nat.card_Ioc]; exact Nat.sub_le ..)

namespace Box
variable {k L : ℕ} (B : Box k L)

theorem short_sq :
    ((min (B.D₁ * B.D₂) B.D₃ : ℕ):ℝ) * min (B.D₁ * B.D₂) B.D₃ ≤ radius k := by
  let S := min (B.D₁ * B.D₂) B.D₃
  have hhigh : S*S ≤ 2^k :=
    (Nat.mul_le_mul (min_le_left _ _) (min_le_right _ _)).trans
      ((Nat.mul_le_mul (Nat.mul_le_mul B.ord₁ B.ord₂) B.ord₃).trans
        (B.inside.le.trans B.upper))
  have hhi : (S:ℝ) * S ≤ radius k := by
    unfold radius
    exact_mod_cast hhigh
  exact hhi

theorem short_le :
    ((min (B.D₁ * B.D₂) B.D₃ : ℕ):ℝ) ≤ ((2^k:ℕ):ℝ)^(1/2:ℝ) := by
  rw [← Real.sqrt_eq_rpow]
  exact (Real.le_sqrt (by positivity) (by positivity)).mpr (by rw [sq]; exact B.short_sq)

theorem nu_eq : B.ν = Real.log ((min (B.D₁ * B.D₂) B.D₃ : ℕ):ℝ) /
    Real.log ((2^k:ℕ):ℝ) := by
  simp only [ν, Nat.cast_min, Nat.cast_mul]

theorem nu_bounds (hk : 0 < k) : 333/1000 ≤ B.ν ∧ B.ν ≤ 1/2 := by
  let S := min (B.D₁ * B.D₂) B.D₃
  have hx := radius_pos k
  have hl := log_pos_of_k hk
  have hD₁ : 1 ≤ B.D₁ := le_trans (by decide) B.lo₁
  have hlow : radius k ^ (333/1000:ℝ) ≤ (S:ℝ) := by
    by_cases h : B.D₁ * B.D₂ ≤ B.D₃
    · rw [show S = B.D₁ * B.D₂ from min_eq_left h]
      exact B.size₂.trans (Nat.cast_le.mpr (Nat.le_mul_of_pos_left B.D₂ hD₁))
    · rw [show S = B.D₃ from min_eq_right (le_of_not_ge h)]
      exact B.size₃
  have hp : 0 < (S:ℝ) := lt_of_lt_of_le (Real.rpow_pos_of_pos hx _) hlow
  have hhi : (S:ℝ) * S ≤ radius k := B.short_sq
  rw [B.nu_eq]
  change 333/1000 ≤ Real.log (S:ℝ) / Real.log (radius k) ∧
    Real.log (S:ℝ) / Real.log (radius k) ≤ 1/2
  rw [le_div_iff₀ hl, div_le_iff₀ hl]
  constructor
  · simpa only [Real.log_rpow hx] using Real.log_le_log (by positivity) hlow
  · have h := Real.log_le_log (mul_pos hp hp) hhi
    rw [Real.log_mul hp.ne' hp.ne'] at h
    linarith

theorem volume : (B.X₁:ℝ) * B.X₂ * B.X₃ ≤ radius k := by
  unfold radius
  exact_mod_cast B.inside.le.trans B.upper

theorem sqrt_volume :
    Real.sqrt B.X₁ * Real.sqrt B.X₂ * Real.sqrt B.X₃ ≤ radius k ^ (1/2:ℝ) := by
  rw [← Real.sqrt_mul (by positivity), ← Real.sqrt_mul (by positivity), ← Real.sqrt_eq_rpow]
  exact Real.sqrt_le_sqrt B.volume

private theorem pair_bound {D X Y Z : ℕ}
    (hd : radius k ^ (9/100:ℝ) ≤ (D:ℝ)) (ho : D ≤ X)
    (hv : (X:ℝ) * Y * Z ≤ radius k) :
    (Y:ℝ) * Z ≤ radius k ^ (91/100:ℝ) := by
  have hx := radius_pos k
  apply le_of_mul_le_mul_left _ (Real.rpow_pos_of_pos hx (9/100:ℝ))
  rw [← Real.rpow_add hx, show (9/100:ℝ) + 91/100 = 1 by norm_num, Real.rpow_one]
  calc
    _ ≤ (X:ℝ) * (Y*Z) := mul_le_mul_of_nonneg_right (hd.trans (Nat.cast_le.mpr ho))
      (by positivity)
    _ ≤ _ := by rwa [← mul_assoc]

theorem pair_volume :
    (B.Q₂.card:ℝ) * B.Q₃.card + (B.Q₁.card:ℝ) * B.Q₃.card +
      (B.Q₁.card:ℝ) * B.Q₂.card ≤ 3 * radius k ^ (91/100:ℝ) := by
  have h12 : radius k ^ (9/100:ℝ) ≤ (B.D₂:ℝ) :=
    (Real.rpow_le_rpow_of_exponent_le (radius_one k) (by norm_num : (9/100:ℝ) ≤ 333/1000)).trans
      B.size₂
  have h13 : radius k ^ (9/100:ℝ) ≤ (B.D₃:ℝ) :=
    (Real.rpow_le_rpow_of_exponent_le (radius_one k) (by norm_num : (9/100:ℝ) ≤ 333/1000)).trans
      B.size₃
  have h1 : (B.Q₁.card:ℝ) ≤ B.X₁ := Nat.cast_le.mpr (primeInterval_card _ _)
  have h2 : (B.Q₂.card:ℝ) ≤ B.X₂ := Nat.cast_le.mpr (primeInterval_card _ _)
  have h3 : (B.Q₃.card:ℝ) ≤ B.X₃ := Nat.cast_le.mpr (primeInterval_card _ _)
  have ha := pair_bound (k:=k) B.size₁ B.ord₁ B.volume
  have hb := pair_bound (k:=k) (Y:=B.X₁) (Z:=B.X₃) h12 B.ord₂
    (by rw [mul_comm (B.X₂:ℝ)]; exact B.volume)
  have hc := pair_bound (k:=k) (Y:=B.X₁) (Z:=B.X₂) h13 B.ord₃
    (by rw [mul_assoc, mul_comm (B.X₃:ℝ)]; exact B.volume)
  calc
    _ ≤ (B.X₂:ℝ) * B.X₃ + (B.X₁:ℝ) * B.X₃ + (B.X₁:ℝ) * B.X₂ := by gcongr
    _ ≤ _ := by linarith

end Box
end ChenBox
end
