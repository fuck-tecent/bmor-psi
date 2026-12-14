import Conjectures.Tfc.Tf024.FrozenPeak
import Conjectures.Tfc.Tf024.CompactSubsequence
import Conjectures.Tfc.Tf024.NormAndField
open TfcTf000 RadialBoundary MeasureTheory Filter Set
open scoped Topology
namespace HardCap
theorem frozen_compact {N : ℕ} {α p : ℝ} (hN : 2≤N) (ha : 0<α) (han : α < min 2 (N:ℝ))
    (hp : 1+α/N<p) (hp2 : p<2) {q : ℕ → ℝ} {g : ℕ → Profile N} (hq : Tendsto q atTop atTop)
    (hg : ∀ j, 2*N*p/((N:ℝ)+α)<q j ∧ frozenGround N α p (q j) (g j)) :
    ∃ (z : ℕ → Space N) (v : ℕ → Profile N) (s : ℕ → ℕ) (u : Profile N),
    (∀ j, (v j =ᵐ[lebesgue N] fun x => g j (x+z j)) ∧ Continuous (v j) ∧
      (∃ f : ℝ → ℝ, AntitoneOn f (Ici 0) ∧ v j =ᵐ[lebesgue N] fun x => f ‖x‖)) ∧
    Tendsto (fun j => v j 0) atTop (𝓝 1) ∧ StrictMono s ∧
    (∀ j, IsGroundState ⟨N,α,p,q j⟩ (v j)) ∧ (∀ j x, 0<v j x) ∧
    (∀ᵐ x ∂lebesgue N, Tendsto (fun j => v (s j) x) atTop (𝓝 (u x))) ∧
    Tendsto (fun j => eLpNorm (fun x => v (s j) x-u x) (ENNReal.ofReal 2) (lebesgue N)) atTop (𝓝 0) ∧
    Tendsto (fun j => eLpNorm (fun x => |v (s j) x|^p-|u x|^p) (ENNReal.ofReal 1) (lebesgue N)) atTop (𝓝 0) ∧
    TendstoUniformly (fun j => potential ⟨N,α,p,q (s j)⟩ (v (s j))) (potential ⟨N,α,p,0⟩ u) atTop := by
  obtain ⟨z,v,hr,hpeak,hground,hpos⟩ := frozen_center_peak hN ha han hp hp2 hq hg
  have hw j := centered_witness (hground j).isSolution.2.1 (hr j).2.2
  have hn : 1≤N := by omega
  have han' := han.trans_le (min_le_right _ _)
  have hb := eventual_cap hn ha han' hp hp2 hq hground 1 zero_lt_one
  have hb2 : ∀ᶠ j in atTop, ∀ᵐ x ∂lebesgue N, v j x≤2 := by simpa only [one_add_one_eq_two] using hb
  obtain ⟨s,F,hs,_,_,hv⟩ := radial_ae_subsequence hn hw (fun j => (hground j).isSolution.2.1) hb2
  obtain ⟨G,hG,hbG⟩ := integrable_envelope hn ha han' hp hp2 hq hground hw
  have hn0 : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have hp0 : 0<p := by linarith [div_pos ha hn0]
  have hM : 0 ≤ (2:ℝ)^p := by positivity
  refine ⟨z,v,s,fun x => F ‖x‖,hr,hpeak,hs,hground,hpos,hv,?_⟩
  apply norm_and_field hn ha han' hp0 hG (fun j => (hr (s j)).2.1.aestronglyMeasurable)
    hv (hs.tendsto_atTop.eventually hbG) hM
  filter_upwards [hs.tendsto_atTop.eventually hb2] with j hj
  filter_upwards [hj] with x hx
  rw [abs_of_pos (hpos _ _)]
  exact Real.rpow_le_rpow (hpos _ _).le hx hp0.le
end HardCap
