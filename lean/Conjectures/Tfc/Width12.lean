import Mathlib.Order.Bounds.Basic
import Mathlib.Order.Interval.Set.Basic
import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

theorem Conjectures.Tfc.Width12 : (by
    classical
    exact let K := Set.Icc (1 : ℝ) 2; let A := fun x : ℝ => 1 + (x - 1)^2; (∀ x : ℝ, (x ∈ K ∧ A x = 1) ↔ x = 1) ∧ (∀ t : ℝ, 0 < t → t ≤ 2 → IsLeast (Set.image (fun x => A x + t*x) K) (1+t) ∧ IsLeast (Set.image (fun x => A x - t*x) K) (1-t-t^2/4))) := by
  dsimp only
  refine ⟨fun x => ?_, fun t ht0 ht2 => ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩⟩
  · constructor
    · rintro ⟨_, hA⟩
      nlinarith [sq_nonneg (x - 1)]
    · rintro rfl
      exact ⟨⟨le_rfl, by norm_num⟩, by ring⟩
  · exact ⟨1, ⟨le_rfl, by norm_num⟩, by ring⟩
  · rintro y ⟨x, ⟨hx1, _⟩, rfl⟩
    nlinarith [sq_nonneg (x - 1)]
  · exact ⟨1 + t / 2, ⟨by linarith, by linarith⟩, by ring⟩
  · rintro y ⟨x, _, rfl⟩
    nlinarith [sq_nonneg (x - (1 + t / 2))]
