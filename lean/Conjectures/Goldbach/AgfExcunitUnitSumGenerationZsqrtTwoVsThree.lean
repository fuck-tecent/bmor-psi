import Mathlib.NumberTheory.Zsqrtd.Basic
import Mathlib.Algebra.Ring.Int.Parity
import Mathlib.Tactic.NormNum

theorem Conjectures.Goldbach.AgfExcunitUnitSumGenerationZsqrtTwoVsThree : (by
  classical
  exact
    (∃ u v : Zsqrtd 2, IsUnit u ∧ IsUnit v ∧ u + v = ⟨0, 1⟩) ∧
    (¬ ∃ u v : Zsqrtd 3, IsUnit u ∧ IsUnit v ∧ u + v = ⟨0, 1⟩) ∧
    (∃ u₁ u₂ u₃ : Zsqrtd 3, IsUnit u₁ ∧ IsUnit u₂ ∧ IsUnit u₃ ∧ u₁ + u₂ + u₃ = ⟨0, 1⟩)) := by
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨⟨1,1⟩, -1, ?_, isUnit_neg_one, ?_⟩
    · rw [Zsqrtd.isUnit_iff_norm_isUnit]
      change IsUnit ((1:ℤ)*1-2*1*1)
      norm_num
    · decide
  · have hpar (z : Zsqrtd 3) (hz : IsUnit z) : Odd (z.re+z.im) := by
      have hunit := (Zsqrtd.isUnit_iff_norm_isUnit z).mp hz
      have hn : Odd z.norm := by
        rcases Int.isUnit_iff.mp hunit with h | h
        · rw [h]
          decide
        · rw [h]
          decide
      rw [Zsqrtd.norm_def] at hn
      have h3 : Odd (3:ℤ) := by decide
      simpa only [Int.odd_sub, Int.odd_add, ← Int.not_odd_iff_even,
        Int.odd_mul, h3, and_self, true_and] using hn
    rintro ⟨u,v,hu,hv,hs⟩
    have hRe : u.re+v.re = 0 := congrArg Zsqrtd.re hs
    have hIm : u.im+v.im = 1 := congrArg Zsqrtd.im hs
    have hpu := Int.odd_iff.mp (hpar u hu)
    have hpv := Int.odd_iff.mp (hpar v hv)
    omega
  · refine ⟨⟨2,1⟩, -1, -1, ?_, isUnit_neg_one, isUnit_neg_one, ?_⟩
    · rw [Zsqrtd.isUnit_iff_norm_isUnit]
      change IsUnit ((2:ℤ)*2-3*1*1)
      norm_num
    · decide
