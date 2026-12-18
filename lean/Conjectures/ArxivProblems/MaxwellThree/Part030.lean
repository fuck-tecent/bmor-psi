import Conjectures.ArxivProblems.MaxwellThree.Part029

section

open Set Filter
open scoped Topology

namespace MaxwellCausticExtremum.Finish

variable {E X : Type*} [TopologicalSpace E] [TopologicalSpace X]
  [T2Space E] [T2Space X] [CompactSpace E] {F : E → X}

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
def multiple (F : E → X) : Set E := {x | ∃ y, x ≠ y ∧ F x = F y}

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem closed_multiple (hf : Continuous F)
    (loc : ∀ x, ∃ U ∈ 𝓝 x, InjOn F U) : IsClosed (multiple F) := by
  let P : Set (E × E) := {z | z.1 ≠ z.2 ∧ F z.1 = F z.2}
  have hp : IsClosed P := by
    rw [← isOpen_compl_iff,isOpen_iff_mem_nhds]
    rintro ⟨x,y⟩ h
    by_cases e : x = y
    · subst y
      obtain ⟨U,hU,hi⟩ := loc x
      apply mem_of_superset (prod_mem_nhds hU hU)
      exact fun z hz ⟨hne,he⟩ => hne (hi hz.1 hz.2 he)
    · have ne : F x ≠ F y := fun a => h ⟨e,a⟩
      have ho := (isClosed_eq (hf.comp continuous_fst) (hf.comp continuous_snd)).isOpen_compl
      exact mem_of_superset (ho.mem_nhds ne) fun _ hn hP => hn hP.2
  have he : Prod.fst '' P = multiple F := by
    ext x
    exact ⟨fun ⟨z,hz,e⟩ => e ▸ ⟨z.2,hz⟩,fun ⟨y,h⟩ => ⟨(x,y),h,rfl⟩⟩
  exact he ▸ (hp.isCompact.image continuous_fst).isClosed

omit [T2Space X] [CompactSpace E] in
 

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem multiple_mem {B : Set E} (hf : Continuous F)
    (reg : IsLocalHomeomorphOn F Bᶜ) {x y : E} (ne : x ≠ y) (eq : F x = F y)
    (hy : y ∉ B) : multiple F ∈ 𝓝 x := by
  obtain ⟨U,V,hU,hV,hd⟩ := t2_separation_nhds ne
  have hv : F '' V ∈ 𝓝 (F x) := by
    rw [eq,← reg.map_nhds_eq hy]
    exact mem_map.mpr (mem_of_superset hV (fun z hz => ⟨z,hz,rfl⟩))
  filter_upwards [hU,hf.continuousAt.preimage_mem_nhds hv] with z hz hz'
  obtain ⟨w,hw,he⟩ := hz'
  exact ⟨w,fun e => disjoint_left.mp hd hz (e ▸ hw),he.symm⟩

 


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem injective_of_connected_boundary [PreconnectedSpace X] (B : Set E)
    (hB : IsPreconnected B) (hf : Continuous F) (reg : IsLocalHomeomorphOn F Bᶜ)
    (boundary : InjOn F B) (loc : ∀ x, ∃ U ∈ 𝓝 x, InjOn F U)
    (miss : ∃ z, z ∉ range F) : Function.Injective F := by
  have hc := closed_multiple hf loc
  have image_nhds (x : E) (hx : x ∉ B) (S : Set E) (hS : S ∈ 𝓝 x) :
      F '' S ∈ 𝓝 (F x) := by
    rw [← reg.map_nhds_eq hx]
    exact mem_map.mpr (mem_of_superset hS fun z hz => ⟨z,hz,rfl⟩)
  have interior_other {x : E} (hx : x ∈ B) {y : E} (ne : x ≠ y) (eq : F x = F y) :
      y ∉ B := fun hy => ne (boundary hx hy eq)
  have excluded (x : E) (hx : x ∈ B) : x ∉ multiple F := by
    intro hm
    let := Subtype.preconnectedSpace hB
    let D : Set B := Subtype.val ⁻¹' multiple F
    have hd : IsClopen D := by
      refine ⟨hc.preimage continuous_subtype_val,isOpen_iff_mem_nhds.mpr ?_⟩
      rintro z ⟨y,ne,eq⟩
      exact continuous_subtype_val.continuousAt.preimage_mem_nhds
        (multiple_mem hf reg ne eq (interior_other z.2 ne eq))
    have allB := hd.eq_univ (show D.Nonempty from ⟨⟨x,hx⟩,hm⟩)
    have openR : IsOpen (range F) := by
      apply isOpen_iff_mem_nhds.mpr
      rintro _ ⟨w,rfl⟩
      have ir (v : E) (hv : v ∉ B) : range F ∈ 𝓝 (F v) := by
        simpa using image_nhds v hv univ univ_mem
      by_cases hw : w ∈ B
      · have md : (⟨w,hw⟩ : B) ∈ D := allB ▸ mem_univ _
        obtain ⟨v,ne,eq⟩ := md
        rw [eq]
        exact ir v (interior_other hw ne eq)
      · exact ir w hw
    obtain ⟨z,hz⟩ := miss
    exact hz ((IsClopen.eq_univ ⟨(isCompact_range hf).isClosed,openR⟩
      ⟨F x,x,rfl⟩) ▸ mem_univ _)
  have hmOpen : IsOpen (F '' multiple F) := by
    apply isOpen_iff_mem_nhds.mpr
    rintro _ ⟨x,hx,rfl⟩
    obtain ⟨y,ne,eq⟩ := hx
    have xm : x ∈ multiple F := ⟨y,ne,eq⟩
    have ym : y ∈ multiple F := ⟨x,ne.symm,eq.symm⟩
    exact image_nhds x (fun hb => excluded x hb xm) _ <|
      multiple_mem hf reg ne eq (fun hb => excluded y hb ym)
  intro x y eq
  by_contra ne
  have hi := IsClopen.eq_univ ⟨(hc.isCompact.image hf).isClosed,hmOpen⟩
    (show (F '' multiple F).Nonempty from ⟨F x,x,⟨y,ne,eq⟩,rfl⟩)
  obtain ⟨z,hz⟩ := miss
  exact hz (image_subset_range F (multiple F) (hi ▸ mem_univ _))

end MaxwellCausticExtremum.Finish

namespace MaxwellCausticExtremum.Finish

 

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem one_sheet {E X : Type*} [TopologicalSpace E] [TopologicalSpace X] [T2Space E]
    [T2Space X] [CompactSpace E] [PreconnectedSpace X] [NoncompactSpace X] {F : E → X}
    (B : Set E) (hB : IsPreconnected B) (hf : Continuous F) (reg : IsLocalHomeomorphOn F Bᶜ)
    (boundary : InjOn F B) (charts : ∀ x ∈ B, ∃ U ∈ 𝓝 x, InjOn F U) : Function.Injective F := by
  apply injective_of_connected_boundary B hB hf reg boundary
  · intro x
    by_cases h : x ∈ B
    · exact charts x h
    · obtain ⟨e,hs,eq⟩ := reg x h
      exact ⟨e.source,e.open_source.mem_nhds hs,eq ▸ e.injOn⟩
  · by_contra! h
    exact noncompact_univ X ((Set.eq_univ_of_forall h) ▸ isCompact_range hf)

end MaxwellCausticExtremum.Finish

end
