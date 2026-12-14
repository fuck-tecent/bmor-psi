import Conjectures.Tfc.Tf024.GroundResponse
open TfcTf000 MeasureTheory Filter Set
open scoped Topology
namespace HardCap
def centerData {N : ℕ} (u : Profile N) := ∃ f : ℝ → ℝ, AntitoneOn f (Ici 0) ∧
  u =ᵐ[lebesgue N] fun x => f ‖x‖
theorem center_limit {N : ℕ} {v : ℕ → Profile N} {u : Profile N} (hr : ∀ j, centerData (v j))
    (hl : ∀ᵐ x ∂lebesgue N, Tendsto (fun j => v j x) atTop (𝓝 (u x))) {C : ℝ}
    (hb : ∀ x, u x ∈ Icc 0 C) : centerData u := by
  choose f hf he using hr
  let t := fun (j : ℕ) r => max 0 (min C (f j r))
  let F := fun r => limsup (fun j => t j r) atTop
  refine ⟨F,?_,?_⟩
  · intro r hr s hs hrs
    apply limsup_le_limsup
    · exact Eventually.of_forall fun j => max_le_max le_rfl (min_le_min le_rfl (hf j hr hs hrs))
    · exact isCoboundedUnder_le_of_le atTop (x:=0) (fun j => le_max_left _ _)
    · exact ⟨max 0 C, eventually_map.mpr (Eventually.of_forall fun j => max_le_max le_rfl (min_le_left _ _))⟩
  · filter_upwards [ae_all_iff.2 he,hl] with x hx hlim
    have ht : Tendsto (fun j => t j ‖x‖) atTop (𝓝 (u x)) := by
      have h := (tendsto_const_nhds (x:=(0:ℝ))).max ((tendsto_const_nhds (x:=C)).min hlim)
      simpa only [t,←hx,min_eq_right (hb x).2,max_eq_right (hb x).1] using h
    exact ht.limsup_eq.symm
theorem center_field {a : Parameters} {v : Profile a.N} (h : IsGroundState a v) (hp : a.p<2)
    (hc : Continuous v) (hn : ∀ x,0<v x) (hr : centerData v) : centerData (potential a v) := by
  obtain ⟨f,hf,he⟩ := hr
  let R := fun t : ℝ => (max 0 t)^(2-a.p)+(max 0 t)^(a.q-a.p)
  have hR : Monotone R := by
    intro x y hxy
    exact add_le_add (Real.rpow_le_rpow (le_max_left _ _) (max_le_max le_rfl hxy) (sub_nonneg.mpr hp.le))
      (Real.rpow_le_rpow (le_max_left _ _) (max_le_max le_rfl hxy) (sub_nonneg.mpr h.isAdmissible.q_gt_p.le))
  refine ⟨R ∘ f,fun _ hx _ hy hxy => hR (hf hx hy hxy),?_⟩
  filter_upwards [he] with x hx
  simpa only [Function.comp_apply,R,←hx,max_eq_right (hn x).le] using continuous_ground_law h hp hc hn x
end HardCap
