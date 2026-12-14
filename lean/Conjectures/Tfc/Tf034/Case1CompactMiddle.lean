import Conjectures.Tfc.Tf034.Case1RigidityOne
import Conjectures.Tfc.Tf034.Case1Occupation
import Conjectures.Tfc.Tf034.Case1Blowup

open MeasureTheory Set Filter Topology Real
open Tf031Proof Transfer031

noncomputable section

namespace Tf034Case1

theorem compact_middle_nhds {N : ℕ} {α q₀ : ℝ}
    (hN : 1 ≤ N) (hα : 0 < α) (ha : α < min 2 (N : ℝ))
    (hq : 4 * (N : ℝ) / ((N : ℝ) + α) < q₀) (hq' : q₀ < 4) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ p q : ℝ, 2 < p → p < 2 + δ → |q - q₀| < δ →
      ∀ u v : TfcTf000.Profile N,
        Strict.target N α p q u → Strict.target N α p q v →
        ∃ a : TfcTf000.Space N, ∀ᵐ x ∂volume, u x = v (x - a) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have haN : α < (N : ℝ) := (lt_min_iff.mp ha).2
  have hq2 : 2 < q₀ := lt_trans
    ((lt_div_iff₀ (by positivity)).mpr (show 2 * ((N : ℝ) + α) < 4 * (N : ℝ) by linarith)) hq
  obtain ⟨e, T, η, ε, C, he, hT, hk, hη, hε, hC, hbox⟩ := occupied_box hN hα ha hq hq'
  obtain ⟨hpr, hjac⟩ := p2_rigidity_allN hN hα ha (Scalar.n_gt le_rfl hq2 hq') he hT hk
  obtain ⟨τ, hτ, huniq⟩ := joint_state_unique hq2 hq' hC hk hpr hjac
  refine ⟨min η (min ε τ), lt_min hη (lt_min hε hτ), ?_⟩
  intro p q hp hp' hq_dist u v hu hv
  have hη' : p < 2 + η := by linarith [min_le_left η (min ε τ)]
  have hε' : |q - q₀| < ε := lt_of_lt_of_le hq_dist ((min_le_right _ _).trans (min_le_left _ _))
  have hτp : p < 2 + τ := by linarith [(min_le_right η (min ε τ)).trans (min_le_right ε τ)]
  have hτq : |q - q₀| < τ := lt_of_lt_of_le hq_dist ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨hadm, hstate⟩ := hbox p q hp hη' hε'
  by_contra hne
  obtain ⟨c, d, x, y, hx, hy, hxy⟩ := hstate u v
    (Strict.ground_from_target hadm hu) (Strict.ground_from_target hadm hv) hne
  exact hxy (huniq p q hp hτp hτq c d x y hx hy)

end Tf034Case1
