import Conjectures.Goldbach.WeakChenUnrestrictedComplementMass.ChenBinsScale
import Conjectures.Goldbach.RefinedChenCount17693.DuetBox
import Conjectures.Goldbach.RefinedChenCount17693.DuetPairs

/-!
# Locating boxes with the exceptional sieve constant

SPDX-License-Identifier: Apache-2.0
Either prime can be the shorter factor. When the second is the longer
side, the lower volume estimate controls its position from below.
-/
noncomputable section
namespace DuetMass.Bins
open ChenMass.Bins (Good R height)
open Finset Dyadic2k.P3star
variable {N k : ℕ} (h : Good k N) (B : DuetBox.Box k N)

include h B

private theorem short_range (hb : B.belt) :
    (N:ℝ)^(4347/10000:ℝ) ≤ min (B.D₂:ℝ) B.D₃ ∧
    min (B.D₂:ℝ) B.D₃ ≤ 2 * (N:ℝ)^(448/1000:ℝ) := by
  let S : ℝ := min (B.D₂:ℝ) B.D₃
  have h₂ : 0 < B.D₂ := lt_of_lt_of_le (by decide) B.lo₂
  have h₃ : 0 < B.D₃ := lt_of_lt_of_le (by decide) B.lo₃
  have hs : 0 < S := lt_min (by positivity) (by positivity)
  have hh := h.npos.trans_le h.height_ge
  change 4348/10000 ≤ Real.log S / R k ∧ Real.log S / R k < 448/1000 at hb
  rw [le_div_iff₀ h.rpos, div_lt_iff₀ h.rpos] at hb
  constructor
  · refine (Real.rpow_le_rpow h.npos.le h.height_ge (by norm_num : (0:ℝ) ≤ 4347/10000)).trans ?_
    apply (Real.log_le_log_iff (Real.rpow_pos_of_pos hh _) hs).mp
    rw [Real.log_rpow hh]
    exact (mul_le_mul_of_nonneg_right (by norm_num : (4347:ℝ)/10000 ≤ 4348/10000) h.rpos.le).trans hb.1
  · refine le_trans ?_ (h.height_pow (by norm_num : (448:ℝ)/1000 ≤ 1))
    apply (Real.log_le_log_iff hs (Real.rpow_pos_of_pos hh _)).mp
    rw [Real.log_rpow hh]
    exact hb.2.le

private theorem longer_lower {r : ℕ}
    (hD : (B.D₂:ℝ) ≤ 2*(N:ℝ)^(448/1000:ℝ)) (hr : B.D₃ ≤ r) :
    (N:ℝ)^(5519/10000:ℝ) ≤ r := by
  have hl : 8 * R k ^ 6 ≤ (N:ℝ)^(1/10000:ℝ) := by
    linarith [h.slack (by norm_num : (1:ℝ)/10000 ≤ 1/10000),sq_nonneg (R k ^ 3)]
  apply le_of_mul_le_mul_left _ (Real.rpow_pos_of_pos h.npos (4481/10000))
  calc
    _ = (N:ℝ) := by rw [← Real.rpow_add h.npos]; norm_num
    _ ≤ height k := h.height_ge
    _ ≤ 4*(B.D₂:ℝ)*B.D₃*(R k)^6 := B.thick
    _ ≤ 4*(2*(N:ℝ)^(448/1000:ℝ))*r*(R k)^6 := by gcongr
    _ = (8*R k^6)*(N:ℝ)^(448/1000:ℝ)*r := by ring
    _ ≤ (N:ℝ)^(1/10000:ℝ)*(N:ℝ)^(448/1000:ℝ)*r := by gcongr
    _ = _ := by rw [← Real.rpow_add h.npos]; norm_num

private theorem longer_upper {r : ℕ}
    (hl : (N:ℝ)^(4347/10000:ℝ) ≤ (B.D₂:ℝ)) (hr : r ≤ B.X₃) :
    (r:ℝ) ≤ (N:ℝ)^(5653/10000:ℝ) := by
  apply le_of_mul_le_mul_left _ (Real.rpow_pos_of_pos h.npos (4347/10000))
  calc
    _ ≤ (B.D₂:ℝ)*r := by gcongr
    _ ≤ (N:ℝ) := by
      exact_mod_cast (Nat.mul_le_mul B.ord₂ hr).trans B.inside.le
    _ = _ := by rw [← Real.rpow_add h.npos]; norm_num

theorem box_transition (hb : B.belt) {v : ℕ × ℕ} (hv : v ∈ B.pool) :
    transition N v.2 := by
  have hr := mem_Ioc.mp (mem_filter.mp (mem_product.mp hv).2).1
  obtain ⟨hl,hu⟩ := short_range h B hb
  rcases le_total (B.D₂:ℝ) (B.D₃:ℝ) with he | he
  · rw [min_eq_left he] at hl hu
    exact Or.inr ⟨longer_lower h B hu hr.1.le,longer_upper h B hl hr.2⟩
  · rw [min_eq_right he] at hl hu
    refine Or.inl ⟨hl.trans (Nat.cast_le.mpr hr.1.le),?_⟩
    have hr' : 4*(v.2:ℝ) ≤ 5*(B.D₃:ℝ) :=
      by exact_mod_cast (Nat.mul_le_mul_left 4 hr.2).trans B.span₃
    have hm := mul_le_mul_of_nonneg_right (h.fixed_slack (by norm_num : (1:ℝ)/10000 ≤ 1/10000))
      (Real.rpow_nonneg h.npos.le (448/1000))
    rw [← Real.rpow_add h.npos,show (1:ℝ)/10000 + 448/1000 = 4481/10000 by norm_num] at hm
    linarith [Real.rpow_nonneg h.npos.le (448/1000)]

end DuetMass.Bins
end
