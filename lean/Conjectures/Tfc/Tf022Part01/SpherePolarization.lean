import Conjectures.Tfc.Tf022Part01.KelvinCovariance
open TfcTf000 EuclideanGeometry MeasureTheory
namespace CriticalScale
noncomputable def spherePolar {N : ℕ} (s : ℝ) (c : Space N) (R : ℝ)
    (f : Profile N) (x : Space N) :=
  if R ≤ dist x c then max (f x) (kelvin s c R f x) else min (f x) (kelvin s c R f x)

theorem spherePolar_bounds {N : ℕ} {s R : ℝ} (hs : 0 ≤ s) (hR : 0<R) (c : Space N)
    {f : Profile N} (hf : ∀ y, 0≤f y ∧ f y≤1) (x : Space N) :
    0 ≤ spherePolar s c R f x ∧ spherePolar s c R f x≤1 := by
  have hkn : 0≤kelvin s c R f x :=
    mul_nonneg (Real.rpow_nonneg (div_nonneg hR.le dist_nonneg) _) (hf _).1
  unfold spherePolar
  split_ifs with h
  · have hk : (R/dist x c)^s ≤ 1 :=
      Real.rpow_le_one (div_nonneg hR.le dist_nonneg) ((div_le_one (hR.trans_le h)).2 h) hs
    exact ⟨le_max_of_le_left (hf x).1, max_le (hf x).2
      ((mul_le_mul_of_nonneg_right hk (hf _).1).trans (by simpa using (hf (inversion c R x)).2))⟩
  · exact ⟨le_min (hf x).1 hkn, (min_le_left _ _).trans (hf x).2⟩
end CriticalScale
