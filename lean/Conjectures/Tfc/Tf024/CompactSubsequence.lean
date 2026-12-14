import Conjectures.Tfc.Tf024.IntegrableEnvelope
import Conjectures.Tfc.Tf024.DominatedPowers
import Conjectures.Tfc.Tf024.RadialHelly
open TfcTf000 RadialBoundary MeasureTheory Filter Set
open scoped Topology
namespace HardCap
theorem centered_witness {N : ℕ} {v : Profile N} (hn : NonnegativeAE v)
    (h : ∃ f : ℝ → ℝ, AntitoneOn f (Ici 0) ∧ v =ᵐ[lebesgue N] fun x => f ‖x‖) :
    Nonempty (WeakRadialWitness v) := by
  obtain ⟨f,hf,he⟩ := h
  refine ⟨{radial := fun r => max 0 (f r)
           antitone := fun _ hx _ hy hxy => max_le_max le_rfl (hf (Set.mem_Ioi.mp hx).le (Set.mem_Ioi.mp hy).le hxy)
           nonnegative := fun _ _ => le_max_left _ _
           ae_eq := ?_}⟩
  filter_upwards [he,hn] with x hx hnx
  rw [←hx,max_eq_right hnx]

theorem compact_subsequence {N : ℕ} {α p : ℝ} (hn : 1 ≤ N) (ha : 0 < α) (han : α < N)
    (hp : 1+α/N < p) (hp2 : p < 2) {q : ℕ → ℝ} (hq : Tendsto q atTop atTop)
    {v : ℕ → Profile N} (hg : ∀ j, IsGroundState ⟨N,α,p,q j⟩ (v j))
    (hw : ∀ j, Nonempty (WeakRadialWitness (v j))) (hc : ∀ j, Continuous (v j)) :
    ∃ (σ : ℕ → ℕ) (F : ℝ → ℝ), StrictMono σ ∧ AntitoneOn F (Ioi 0) ∧
      (∀ᵐ x ∂lebesgue N, Tendsto (fun j => v (σ j) x) atTop (𝓝 (F ‖x‖))) ∧
      Tendsto (fun j => ∫ x, |v (σ j) x-F ‖x‖|^2 ∂lebesgue N) atTop (𝓝 0) ∧
      Tendsto (fun j => ∫ x, |(|v (σ j) x|^p)-(|F ‖x‖|^p)| ∂lebesgue N) atTop (𝓝 0) := by
  obtain ⟨G,hG,hb⟩ := integrable_envelope hn ha han hp hp2 hq hg hw
  have hcap := eventual_cap hn ha han hp hp2 hq hg 1 zero_lt_one
  obtain ⟨σ,F,hσ,hF,_,hlim⟩ := radial_ae_subsequence hn hw (fun j => (hg j).isSolution.2.1)
    (by simpa only [one_add_one_eq_two] using hcap)
  have hn0 : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have hp0 : 0<p := by linarith [div_pos ha hn0]
  exact ⟨σ,F,hσ,hF,hlim,integral_power_differences hp0 hG
    (fun j => (hc (σ j)).aestronglyMeasurable) hlim (hσ.tendsto_atTop.eventually hb)⟩
end HardCap
