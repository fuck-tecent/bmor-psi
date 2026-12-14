import Conjectures.Tfc.Tf024.IntegrableEnvelope
import Conjectures.Tfc.Tf024.GroundBalance
open TfcTf000 MeasureTheory Filter Set RadialBoundary
open scoped Topology
namespace HardCap
set_option maxHeartbeats 700000 in
theorem limit_moments {N : ℕ} {α p : ℝ} (hn : 1≤N) (ha : 0<α) (han : α<N)
    (hp : 1+α/N<p) (hp2 : p<2) {q : ℕ → ℝ} (hq : Tendsto q atTop atTop)
    {v : ℕ → Profile N} (hg : ∀ j, IsGroundState ⟨N,α,p,q j⟩ (v j))
    (hw : ∀ j, Nonempty (WeakRadialWitness (v j))) (hm : ∀ j, Continuous (v j))
    {u : Profile N} (hv : ∀ᵐ x ∂lebesgue N, Tendsto (fun j => v j x) atTop (𝓝 (u x))) :
    let H := (N:ℝ)*(p-1)-α
    Tendsto (fun j => massL2 (v j)) atTop (𝓝 (massL2 u)) ∧
    Tendsto (fun j => localLq (q j) (v j)) atTop (𝓝 (H/((N:ℝ)+α)*massL2 u)) ∧
    Tendsto (fun j => interaction ⟨N,α,p,q j⟩ (v j)) atTop (𝓝 ((N:ℝ)*p/((N:ℝ)+α)*massL2 u)) := by
  intro H
  obtain ⟨G,hG,hb⟩ := integrable_envelope hn ha han hp hp2 hq hg hw
  have hA : Tendsto (fun j => massL2 (v j)) atTop (𝓝 (massL2 u)) := by
    unfold massL2
    apply tendsto_integral_filter_of_dominated_convergence G
    · exact Eventually.of_forall fun j => ((hm j).abs.pow 2).aestronglyMeasurable
    · exact hb.mono fun j hj => hj.mono fun x hx => by
        simpa only [Real.norm_of_nonneg (sq_nonneg |v j x|)] using hx.2
    · exact hG
    · exact hv.mono fun x hx => hx.abs.pow 2
  have hn0 : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have hp1 : 1<p := by linarith [div_pos ha hn0]
  have hq1 j : 1<q j := hp1.trans (hg j).isAdmissible.q_gt_p
  have hs := add_pos hn0 ha
  have hB := balance_limit (A:=fun j => massL2 (v j)) (B:=fun j => localLq (q j) (v j)) (p:=p) hs hq hA (fun j => ground_moment_ratio (a:=⟨N,α,p,q j⟩) (u:=v j) (hg j) hp1 (hq1 j))
  refine ⟨hA,hB,?_⟩
  have he : massL2 u+((N:ℝ)*(p-1)-α)/((N:ℝ)+α)*massL2 u=(N:ℝ)*p/((N:ℝ)+α)*massL2 u := by
    field_simp [hs.ne']; ring
  rw [←he]
  exact (hA.add hB).congr' (Eventually.of_forall fun j => (ground_moment_eq (a:=⟨N,α,p,q j⟩) (u:=v j) (hg j) hp1 (hq1 j)).symm)
end HardCap
