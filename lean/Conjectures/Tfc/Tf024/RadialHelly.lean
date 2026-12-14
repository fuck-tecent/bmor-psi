import Conjectures.Tfc.Tf039.CriticalProfileHelly
import Conjectures.Tfc.Tf039.CriticalProfileRadialEnvelope
open TfcTf000 CriticalProfile RadialBoundary MeasureTheory Filter Set
open scoped Topology
namespace HardCap
theorem radial_ae_subsequence {N : ℕ} (hn : 1 ≤ N) {v : ℕ → Profile N}
    (hw : ∀ j, Nonempty (WeakRadialWitness (v j))) (hnn : ∀ j, NonnegativeAE (v j))
    (hb : ∀ᶠ j in atTop, ∀ᵐ x ∂lebesgue N, v j x ≤ 2) :
    ∃ (σ : ℕ → ℕ) (F : ℝ → ℝ), StrictMono σ ∧ AntitoneOn F (Ioi 0) ∧
    (∀ r, 0 < r → 0 ≤ F r) ∧
    (∀ᵐ x ∂lebesgue N, Tendsto (fun j => v (σ j) x) atTop (𝓝 (F ‖x‖))) := by
  classical
  let w (j : ℕ) := (hw j).some
  let f (j : ℕ) (r : ℝ) := min 2 ((w j).radial r)
  have hanti j : AntitoneOn (f j) (Ioi 0) := fun _ hx _ hy h => min_le_min le_rfl ((w j).antitone hx hy h)
  have hpos j r (hr : 0 < r) : 0 ≤ f j r := le_min (by norm_num) ((w j).nonnegative r hr)
  obtain ⟨σ,hσ,F,hF,hFpos,hcount,hl⟩ := positive_radius_helly_subsequence hanti hpos
    (fun r _ => ⟨2,fun j => min_le_left _ _⟩)
  refine ⟨σ,F,hσ,hF,hFpos,?_⟩
  letI : Nonempty (Fin N) := ⟨⟨0,by omega⟩⟩
  have hnz : ∀ᵐ x ∂lebesgue N, x ≠ (0:Space N) := volume.ae_ne _
  obtain ⟨J,hJ⟩ := eventually_atTop.1 hb
  have he : ∀ᵐ x ∂lebesgue N, ∀ j, J ≤ j → v j x=f j ‖x‖ := by
    apply ae_all_iff.2
    intro j
    by_cases hj : J ≤ j
    · filter_upwards [(w j).ae_eq,hJ j hj] with x hx hbx hjs
      exact hx.trans (min_eq_right (hx ▸ hbx)).symm
    · exact ae_of_all _ fun _ hh => (hj hh).elim
  filter_upwards [he,hnz,ae_norm_not_mem_countable hn hcount] with x hx hz hcont
  have hr := norm_pos_iff.mpr hz
  apply (hl _ hr (by by_contra H; exact hcont ⟨hr,H⟩)).congr'
  filter_upwards [hσ.tendsto_atTop.eventually_ge_atTop J] with j hj using (hx _ hj).symm
end HardCap
