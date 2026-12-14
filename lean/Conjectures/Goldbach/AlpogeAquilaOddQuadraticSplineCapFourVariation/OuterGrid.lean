import Conjectures.Goldbach.AlpogeAquilaOddQuadraticSplineCapFourVariation.OuterCells

noncomputable section

open Set MeasureTheory

namespace AquilaSpline
namespace Mesh

def gridNumber (k : ℕ) := 2^(k/32)*(32+Nat.mod k 32)

def gridQ (k : ℕ) : ℚ := gridNumber k / 131072

def stepQ (k : ℕ) : ℚ := 1/(32+(Nat.mod k 32:ℚ))

def gridReal (k : ℕ) : ℝ := gridQ k

def ratioReal (k : ℕ) : ℝ := stepQ k

theorem grid_bounds_checked : ∀ k : Fin 457, (1/4096:ℚ) ≤ gridQ k ∧ gridQ k ≤ 5 := by decide +kernel

theorem grid_steps_checked : ∀ k : Fin 456, gridQ (k+1) = gridQ k*(1+stepQ k) := by decide +kernel

theorem grid_real_bounds (k : ℕ) (hk : k ≤ 456) : 1/4096 ≤ gridReal k ∧ gridReal k ≤ 5 := by
  have hh := grid_bounds_checked ⟨k, by omega⟩
  change (1/4096:ℚ) ≤ gridQ k ∧ gridQ k ≤ 5 at hh
  change (1/4096:ℝ) ≤ (gridQ k:ℝ) ∧ (gridQ k:ℝ) ≤ 5
  constructor
  · have h : ((1/4096:ℚ):ℝ) ≤ (gridQ k:ℝ) := Rat.cast_le.mpr hh.1
    simpa only [Rat.cast_div,Rat.cast_one,Rat.cast_ofNat] using h
  · exact_mod_cast hh.2

theorem grid_real_step (k : ℕ) (hk : k < 456) :
    gridReal (k+1) = gridReal k*(1+ratioReal k) := by
  have h := grid_steps_checked ⟨k,hk⟩
  change gridQ (k+1) = gridQ k*(1+stepQ k) at h
  unfold gridReal ratioReal
  exact_mod_cast h

theorem grid_ends : gridReal 0 = 1/4096 ∧ gridReal 456 = 5 := by
  have he : Nat.mod 456 32 = 8 := by decide
  norm_num [gridReal,gridQ,gridNumber,he]

theorem ratio_pos (k : ℕ) : 0 < ratioReal k := by
  unfold ratioReal stepQ
  push_cast
  positivity

theorem split_grid {F : ℝ → ℝ} (h : IntegrableOn F (Ioo 0 5)) :
    (∫ x in Ioo 0 5, F x) = (∫ x in Ioo 0 (1/4096:ℝ), F x)+
      ∑ k ∈ Finset.range 456, ∫ x in Ioo (gridReal k) (gridReal (k+1)), F x := by
  have zeroFive : (0:ℝ) ≤ 5 := by norm_num
  have hi := (intervalIntegrable_iff_integrableOn_Ioo_of_le zeroFive).mpr h
  have sub {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ 5) :
      IntervalIntegrable F volume s t := by
    apply hi.mono_set
    rw [uIcc_of_le zeroFive,uIcc_of_le hst]
    exact Icc_subset_Icc hs ht
  have inc (k : ℕ) (hk : k < 456) : gridReal k ≤ gridReal (k+1) := by
    have hb := (grid_real_bounds k hk.le).1
    rw [grid_real_step k hk]
    nlinarith only [mul_nonneg (show 0 ≤ gridReal k by linarith) (ratio_pos k).le]
  have hcell (k : ℕ) (hk : k < 456) : IntervalIntegrable F volume (gridReal k) (gridReal (k+1)) :=
    sub (le_trans (by norm_num) (grid_real_bounds k hk.le).1) (inc k hk) (grid_real_bounds _ hk).2
  have hsum := intervalIntegral.sum_integral_adjacent_intervals hcell
  have eqn (k : ℕ) (hk : k ∈ Finset.range 456) : (∫ x in gridReal k..gridReal (k+1), F x) =
      ∫ x in Ioo (gridReal k) (gridReal (k+1)), F x := by
    rw [intervalIntegral.integral_of_le (inc _ (Finset.mem_range.mp hk)),integral_Ioc_eq_integral_Ioo]
  rw [Finset.sum_congr rfl eqn,grid_ends.1,grid_ends.2] at hsum
  rw [hsum,← integral_Ioc_eq_integral_Ioo,← intervalIntegral.integral_of_le zeroFive,
    ← integral_Ioc_eq_integral_Ioo,← intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1/4096)]
  exact (intervalIntegral.integral_add_adjacent_intervals (sub le_rfl (by norm_num) (by norm_num))
    (sub (by norm_num) (by norm_num) le_rfl)).symm

theorem grid_majorant {F : ℝ → ℝ} (h : IntegrableOn F (Ioo 0 5)) {T : ℝ} {V : ℕ → ℝ}
    (h₀ : (∫ s in Ioo 0 (1/4096:ℝ), F s) ≤ T)
    (hc : ∀ k < 456, (∫ s in Ioo (gridReal k) (gridReal k*(1+ratioReal k)), F s) ≤ V k) :
    (∫ s in Ioo 0 5, F s) ≤ T+∑ k ∈ Finset.range 456, V k := by
  rw [split_grid h]
  apply add_le_add h₀
  apply Finset.sum_le_sum
  intro k hk
  simpa only [← grid_real_step k (Finset.mem_range.mp hk)] using hc k (Finset.mem_range.mp hk)

end Mesh
end AquilaSpline
