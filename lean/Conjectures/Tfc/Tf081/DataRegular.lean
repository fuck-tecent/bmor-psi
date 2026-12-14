import Conjectures.Tfc.Tf081.Data
import Conjectures.Tfc.Tf081.Ground

/- Adapted from Tf082SmoothTests.GroundProfile for a variable kernel order. -/
open MeasureTheory Metric Set Function Filter Topology Real TF082Q
noncomputable section
namespace TF081

theorem profile_regular {a b : ℝ} {k e s : ℕ → ℝ} {u : ℕ → X → ℝ} {y : ℕ → X}
    (ha : 0 < a) (hd : data a b k e s u y) (j : ℕ) :
    TF082.valid (profile e u y j) ∧ TF082.centered (profile e u y j) ∧
    (∀ x, 0 ≤ profile e u y j x) ∧ TF082.Density.powers (e j) (s j*e j) (profile e u y j) := by
  obtain ⟨hk,hk',he,he',hs,_,hu,hr⟩ := hd j
  have hg := (ground hk hk' he he' (ha.trans_le hs) hu).isSolution
  exact TF082.Density.density_valid he (by linarith) (mul_pos (ha.trans_le hs) he) rfl
    hg.1.1 hg.1.2 hg.2.2.1 hg.2.1 hr

theorem profile_positive {a b : ℝ} {k e s : ℕ → ℝ} {u : ℕ → X → ℝ} {y : ℕ → X}
    (ha : 0 < a) (hd : data a b k e s u y) (j : ℕ) :
    0 < quotient (k j) (e j) (s j) (profile e u y j) := by
  obtain ⟨hk,hk',he,he',hs,_,hu,_⟩ := hd j
  exact density_positive hk hk' he he' (ha.trans_le hs) hu (y j)

end TF081
