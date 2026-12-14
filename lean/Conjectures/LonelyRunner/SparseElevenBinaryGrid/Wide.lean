import Mathlib
namespace SGrid

private lemma fracBound (x y : ℝ) (k : ℤ) (h : (k:ℝ) ≤ x) (hu : x - k ≤ y) :
    Int.fract x ≤ y := by
  have he : (k:ℝ) ≤ (⌊x⌋:ℝ) := by exact_mod_cast Int.le_floor.mpr h
  rw [Int.fract]
  exact (sub_le_sub_left he x).trans hu

lemma wide (t : ℝ) (h : Int.fract (t - (-(1:ℝ)/20)) ≤ (19:ℝ)/190) :
    Int.fract (t - (-(50001:ℝ)/1000000)) ≤ (100002:ℝ)/1000000 := by
  apply fracBound _ _ ⌊t - (-(1:ℝ)/20)⌋
  · linarith [Int.floor_le (t - (-(1:ℝ)/20))]
  · rw [Int.fract] at h
    linarith

lemma good (t : ℝ) (h : ¬ Int.fract (t - (-(50001:ℝ)/1000000)) ≤ (100002:ℝ)/1000000) :
    50001/1000000 < Int.fract t ∧ Int.fract t < 949999/1000000 := by
  constructor
  · by_contra! he
    apply h
    apply fracBound _ _ ⌊t⌋
    · linarith [Int.floor_le t]
    · rw [Int.fract] at he
      linarith
  · by_contra! he
    apply h
    apply fracBound _ _ (⌊t⌋+1)
    · push_cast
      rw [Int.fract] at he
      linarith
    · push_cast
      linarith [Int.lt_floor_add_one t]

end SGrid
