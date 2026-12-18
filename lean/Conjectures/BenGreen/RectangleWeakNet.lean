import Mathlib
import Conjectures.BenGreen.RectangleWeakNet.Part1
import Conjectures.BenGreen.RectangleWeakNet.Part2

/- ## 9. Finishing the weak net bound -/

/- The geometric premise, proved for all finite families, and its consequences. -/
namespace G76
open MS
open scoped Finset

theorem portion_estimate : PortionEstimate := by
  intro F D hd hx hy ha hD
  obtain ⟨g,hf,he,v⟩ := scene_exists F D hd hx hy ha hD
  subst F D
  obtain ⟨a,h⟩ := assign g v (Scene.step v)
  apply number_parts g.pieces boxOf sizeOfPart (wt a) dirOf resOf g.labOf g.F g.D
    (fun _ hi => Scene.rect_mem hi) (fun i _ => Nat.two_pow_pos i.1) _
    (fun _ hi => Scene.wt_nn h hi) (fun i _ => Nat.mod_lt i.1 (by decide : 0 < 3))
    (fun _ hi => v.labels _ (Scene.rect_mem hi)) (Scene.wt_fiber h)
    (fun _ _ _ _ hh => Scene.gap hh)
  · exact (Scene.charge_total v h).trans (mul_le_mul_of_nonneg_right (by norm_num)
      (Nat.cast_nonneg g.F.card))
  · intro i hi
    have hk := (g.mem_pieces.mp hi).1
    exact le_trans (Nat.mul_le_mul_left 4 (Nat.pow_le_pow_right (by decide : 0 < 2) hk)) v.cap

end G76


theorem Conjectures.BenGreen.RectangleWeakNet : (by
  classical
  exact
    ∃ C : ℝ, ∀ k : ℕ, 0 < k → ∀ A : Finset (ℝ × ℝ), ∃ T : Finset (ℝ × ℝ), (T.card : ℝ) ≤ C*A.card/k ∧ ∀ x y : ℝ × ℝ, k ≤ (A.filter (fun p => p ∈ Set.Icc x y)).card → ∃ t ∈ T, t ∈ Set.Icc x y) := by
  classical
  exact G76.portions_to_weak_net G76.portion_estimate
