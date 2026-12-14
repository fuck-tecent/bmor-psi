import Conjectures.Goldbach.BeyondSquareRootDiagonalSummandResidues.Core

/- Row decomposition of a compactly supported autocorrelation. -/
namespace GBDiag
open Finset

private theorem shift_row {H Y r : ℕ} [NeZero r] (hr : H ≤ r * (Y + 1))
    {F : ℤ → ℝ} (hF : ∀ x, x ∉ seg H → F x = 0)
    {x : ℤ} (hx : x ∈ seg H) :
    (∑ h ∈ rad Y, F (x + (r : ℤ)*h)) =
      ∑ y ∈ seg H, if (y : ZMod r) = x then F y else 0 := by
  have hp : (0 : ℤ) < r := by exact_mod_cast NeZero.pos r
  have hhr : (H : ℤ) ≤ r * ((Y : ℤ) + 1) := by exact_mod_cast hr
  rw [← sum_filter]
  calc
    _ = ∑ h ∈ (rad Y).filter (fun h => x + (r : ℤ)*h ∈ seg H), F (x + (r : ℤ)*h) := by
      symm
      apply sum_subset (filter_subset _ _)
      intro h hh hh'
      exact hF _ fun hm => hh' (mem_filter.mpr ⟨hh, hm⟩)
    _ = _ := by
      refine sum_bij (fun h _ => x + (r : ℤ)*h) ?_ ?_ ?_ (fun _ _ => rfl)
      · intro h hh
        refine mem_filter.mpr ⟨(mem_filter.mp hh).2, ?_⟩
        exact Eq.symm ((ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mpr
          ⟨h, by ring⟩)
      · intro h _ h' _ he
        exact mul_left_cancel₀ hp.ne' (add_left_cancel he)
      · intro y hy
        obtain ⟨hy, hxy⟩ := mem_filter.mp hy
        obtain ⟨h, hh⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp hxy.symm
        have he : x + (r : ℤ)*h = y := by omega
        refine ⟨h, mem_filter.mpr ⟨?_, he.symm ▸ hy⟩, he⟩
        rw [seg, mem_Icc] at hx hy
        rw [rad, mem_Icc]
        constructor
        · by_contra! hlt
          have hm := mul_le_mul_of_nonneg_left
            (show h ≤ -((Y:ℤ)+1) by omega) hp.le
          rw [mul_neg] at hm
          omega
        · by_contra! hlt
          have hm := mul_le_mul_of_nonneg_left
            (show (Y:ℤ)+1 ≤ h by omega) hp.le
          omega

theorem row_square {H Y r : ℕ} [NeZero r] (hr : H ≤ r * (Y + 1))
    {F : ℤ → ℝ} (hF : ∀ x, x ∉ seg H → F x = 0) :
    (∑ x ∈ seg H, ∑ h ∈ rad Y, F x * F (x + (r : ℤ)*h)) =
      ∑ a : ZMod r, (∑ x ∈ seg H, if (x : ZMod r) = a then F x else 0)^2 := by
  simp_rw [sq, Finset.sum_mul, ← Finset.mul_sum]
  rw [Finset.sum_comm (s := (univ : Finset (ZMod r)))]
  refine sum_congr rfl fun x hx => ?_
  rw [shift_row hr hF hx, Finset.sum_eq_single (x : ZMod r)]
  · rw [ite_eq_left rfl]
  · intro a _ ha
    rw [ite_eq_right (Ne.symm ha), zero_mul]
  · exact fun hn => False.elim (hn (mem_univ _))

end GBDiag
