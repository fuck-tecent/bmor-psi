import Conjectures.Goldbach.AlpogeWangTwoSmoothSideSpectrum.DSGroupTuple
import Conjectures.Goldbach.AlpogeWangTwoSmoothSideSpectrum.DSAssigned
import Conjectures.Goldbach.AlpogeWangTwoSmoothSideSpectrum.LongPower

private alias wangPackAddLeAdd := add_le_add

/- CoreCost -/
section SourceCoreCost

namespace WangBoxBudget
open WangDS WangSieve WangDS.DoubleSieve5TypeI2Shell WangDS.DS5Plan WangWide

theorem height_cost {X a r ρ m η l : ℝ} (hx : 1 ≤ X) (ha : ρ ≤ a) (hr : 0 < r)
    (hr' : 4*r ≤ ρ) (hη : 0 < η) (hm : X^a ≤ m) (hl : 0 ≤ l) (hl' : l ≤ X^r) :
    16*l^2*(η^2)⁻¹*X*(m⁻¹+X^r/X^ρ) ≤ 32*(η^2)⁻¹*X^(1-r) := by
  have hx0 := zero_lt_one.trans_le hx
  have hm0 := (Real.rpow_pos_of_pos hx0 a).trans_le hm
  have hi : m⁻¹ ≤ X^(r-ρ) := by
    refine (inv_anti₀ (Real.rpow_pos_of_pos hx0 a) hm).trans ?_
    rw [← Real.rpow_neg hx0.le]
    exact Real.rpow_le_rpow_of_exponent_le hx (by linarith)
  rw [← Real.rpow_sub hx0]
  calc
    _ ≤ 16*(X^r)^2*(η^2)⁻¹*X*(X^(r-ρ)+X^(r-ρ)) := by gcongr
    _ = 32*(η^2)⁻¹*(X^r*X^r*X^(1:ℝ)*X^(r-ρ)) := by rw [Real.rpow_one]; ring
    _ ≤ _ := by
      rw [← Real.rpow_add hx0,← Real.rpow_add hx0,← Real.rpow_add hx0]
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hx (by linarith)) (by positivity)

set_option maxHeartbeats 500000 in
theorem combined_cost {X a y r η W Y C B : ℝ} (hx : 1 ≤ X) (ha : a ≤ 1/6)
    (hy : y ≤ 1/4+9*a/50) (hr : 0 < r) (hr' : 100*r ≤ a/200)
    (hη : 0 < η) (hη' : η ≤ 1) (hY : Y ≤ X^y*X^r)
    (hC : 0 < C) (hB : 0 < B) (hw : W ≤ 32*(η^2)⁻¹*X^(1-r)) :
    C*X^(r/2)*(W+Real.sqrt X*Y+X^(1-r)) + 8*(B/η^2*X^(1-a/25)) ≤
    (34*C+8*B)/η^2*X^(1-r/2) := by
  have hx0 := zero_lt_one.trans_le hx
  have he : X^(1-r) ≤ (η^2)⁻¹*X^(1-r) := by
    refine le_mul_of_one_le_left (by positivity) ?_
    rw [← one_div, le_div_iff₀ (by positivity), one_mul]
    exact pow_le_one₀ hη.le hη'
  have hs : Real.sqrt X*Y ≤ (η^2)⁻¹*X^(1-r) := by
    refine (mul_le_mul_of_nonneg_left hY (Real.sqrt_nonneg _)).trans (le_trans ?_ he)
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hx0, ← Real.rpow_add hx0]
    exact Real.rpow_le_rpow_of_exponent_le hx (by linarith)
  have ht : W+Real.sqrt X*Y+X^(1-r) ≤ 34*(η^2)⁻¹*X^(1-r) := by
    linarith only [hw,hs,he]
  have hb : X^(1-a/25) ≤ X^(1-r/2) :=
    Real.rpow_le_rpow_of_exponent_le hx (by linarith)
  calc
    _ ≤ C*X^(r/2)*(34*(η^2)⁻¹*X^(1-r)) + 8*(B/η^2*X^(1-r/2)) :=
      wangPackAddLeAdd (mul_le_mul_of_nonneg_left ht (by positivity))
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hb (by positivity)) (by norm_num))
    _ = 34*C*(η^2)⁻¹*(X^(r/2)*X^(1-r)) + 8*(B/η^2*X^(1-r/2)) := by ring
    _ = _ := by rw [← Real.rpow_add hx0,show r/2+(1-r)=1-r/2 by ring]; ring

end WangBoxBudget

end SourceCoreCost
