import Conjectures.LonelyRunner.SparseElevenBinaryGrid.Cube
import Conjectures.LonelyRunner.SparseElevenBinaryGrid.Phase
import Conjectures.LonelyRunner.ThreeSupportRelationRanks

namespace SGrid

theorem narrow : ∃ v q : ℤ → ℂ,
    (∀ k, v (-k) = star (v k)) ∧ (∀ k, q (-k) = star (q k)) ∧
    v 0 = ((1/10:ℝ):ℂ) ∧ q 0 = ((1/190:ℝ):ℂ) ∧
    (∑ k ∈ Finset.Icc (-189 : ℤ) 189, ‖v k‖^3) ≤ 31/4000 ∧
    ∀ t : ℝ, 0 ≤ poly v t ∧ poly v t ≤ 1 ∧
      |(if Int.fract (t - (-(1:ℝ)/20)) ≤ (19:ℝ)/190 then 1 else 0) - poly v t| ≤ poly q t := by
  obtain ⟨v,q,hv,hq,hs,-,hb,ht⟩ :=
    RankThree.Sandwich.1 190 19 (by decide) (by decide) (-1/20)
  have he : v 0 = 1/10 := by rw [hv]; norm_num
  refine ⟨v,q,fun k => (hs k).1, fun k => (hs k).2, ?_, ?_, cube v he ?_, ?_⟩
  · rw [he]; norm_num
  · rw [hq]; norm_num
  · intro k hk
    have h := (hb k hk).1
    rw [show ((19:ℕ):ℝ) / ((190:ℕ):ℝ) = 1/10 by norm_num] at h
    exact h
  · intro t
    simpa only [poly, Nat.cast_ofNat, show (1:ℤ) - 190 = -189 by decide,
      show (190:ℤ) - 1 = 189 by decide] using ht t

end SGrid
