import Mathlib

open Finset Filter
open scoped Topology

namespace ChenP3Mass

noncomputable section

def diagonalTriples (X : ℕ) : Finset (ℕ × (ℕ × ℕ)) :=
  ((Icc 1 ⌊(X : ℝ)^(1/3 : ℝ)⌋₊) ×ˢ (Icc 1 ⌊(X : ℝ)^(1/2 : ℝ)⌋₊)).image
    fun p => (p.1,p.2,p.2)

theorem mem_diagonalTriples {X q r : ℕ} (hq : 0 < q) (hr : 0 < r)
    (hlo : (q : ℝ) ≤ (X : ℝ)^(1/3 : ℝ)) (hprod : q*r*r ≤ X) :
    (q,r,r) ∈ diagonalTriples X := by
  have hh : r*r ≤ X := by
    rw [mul_assoc] at hprod
    exact (Nat.le_mul_of_pos_left (r*r) hq).trans hprod
  have hrR : (r : ℝ)^2 ≤ X := by exact_mod_cast (by simpa [sq] using hh : r^2 ≤ X)
  have hrup : (r : ℝ) ≤ (X : ℝ)^(1/2 : ℝ) := by
    rw [← Real.sqrt_eq_rpow]
    exact (Real.le_sqrt (Nat.cast_nonneg r) (Nat.cast_nonneg X)).mpr hrR
  exact mem_image.mpr ⟨(q,r),mem_product.mpr ⟨mem_Icc.mpr ⟨hq,Nat.le_floor hlo⟩,
    mem_Icc.mpr ⟨hr,Nat.le_floor hrup⟩⟩,rfl⟩

theorem diagonal_card (X : ℕ) :
    ((diagonalTriples X).card : ℝ) ≤ (X : ℝ)^(5/6 : ℝ) := by
  have hNat : (diagonalTriples X).card ≤
      ⌊(X : ℝ)^(1/3 : ℝ)⌋₊ * ⌊(X : ℝ)^(1/2 : ℝ)⌋₊ := by
    unfold diagonalTriples
    refine Finset.card_image_le.trans ?_
    simp [Finset.card_product,Nat.card_Icc]
  have h : (((diagonalTriples X).card : ℝ)) ≤
      (⌊(X : ℝ)^(1/3 : ℝ)⌋₊ : ℝ) * (⌊(X : ℝ)^(1/2 : ℝ)⌋₊ : ℝ) := by exact_mod_cast hNat
  rcases Nat.eq_zero_or_pos X with rfl | hX
  · simpa using h
  have hx : 0 < (X : ℝ) := by exact_mod_cast hX
  calc ((diagonalTriples X).card : ℝ) ≤ _ := h
       _ ≤ (X : ℝ)^(1/3 : ℝ) * (X : ℝ)^(1/2 : ℝ) :=
         mul_le_mul (Nat.floor_le (by positivity)) (Nat.floor_le (by positivity))
           (by positivity) (by positivity)
       _ = _ := by rw [← Real.rpow_add hx]; norm_num

theorem diagonal_vanish :
    Tendsto (fun X : ℕ => (Real.log X/X) * ((diagonalTriples X).card : ℝ)) atTop (𝓝 0) := by
  have ht := ((isLittleO_log_rpow_atTop (show (0:ℝ)<1/6 by norm_num)).tendsto_div_nhds_zero).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  apply squeeze_zero' (Eventually.of_forall fun X =>
      mul_nonneg (div_nonneg (Real.log_natCast_nonneg X) (Nat.cast_nonneg X)) (Nat.cast_nonneg _)) _ ht
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with X hX
  have hX0 : 0 < (X : ℝ) := by exact_mod_cast hX
  have hp : (X : ℝ)^(5/6 : ℝ) * (X : ℝ)^(1/6 : ℝ) = (X : ℝ) := by
    rw [← Real.rpow_add hX0]; norm_num
  have h := mul_le_mul_of_nonneg_left (diagonal_card X)
    (div_nonneg (Real.log_natCast_nonneg X) hX0.le)
  refine h.trans_eq ?_
  change (Real.log X / X) * (X : ℝ)^(5/6 : ℝ) = Real.log X / (X : ℝ)^(1/6 : ℝ)
  field_simp [hX0.ne', (Real.rpow_pos_of_pos hX0 (1/6:ℝ)).ne']
  nlinarith [congrArg (Real.log X * ·) hp]

end

end ChenP3Mass
