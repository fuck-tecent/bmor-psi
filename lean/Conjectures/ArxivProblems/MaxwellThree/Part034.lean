import Conjectures.ArxivProblems.MaxwellThree.Part033

section

noncomputable section
open Set Filter Topology
namespace MaxwellCausticExtremum.Chart

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem sheet_injective (s h : ℝ) (hh : 0<h) (c : Fin 4) :
    InjOn (chargeMap s h) {p : Plane | (∀ i, 0<chamberSigns c i*coordinates s h p.1 p.2 i) ∧
      0≤detH s h p.1 p.2} := by
  let C := {p : Plane | ∀ i, 0<chamberSigns c i*coordinates s h p.1 p.2 i}
  let J (p : Plane) := detH s h p.1 p.2
  let S := {p : Plane | p ∈ C ∧ 0≤J p}
  let T := {p : Plane | p ∈ C ∧ J p=0}
  let B : Set S := Subtype.val ⁻¹' T
  let F (p : S) := chargeMap s h p.val
  have hc : IsOpen C := by
    have e := path_chamber_open (fun _ => s) (fun _ => h) (chamberSigns c) continuous_const continuous_const
    have ext : C=(fun z : Plane => ((0:ℝ),z)) ⁻¹' {p : ℝ × Plane | h≠0 ∧
        ∀ i, 0<chamberSigns c i*coordinates s h p.2.1 p.2.2 i} := by ext; simp [C,hh.ne']
    rw [ext]; exact e.preimage (by fun_prop)
  have signs (i : Fin 3) : chamberSigns c i≠0 := by fin_cases c <;> fin_cases i <;> norm_num [chamberSigns]
  have comp : IsCompact S := by
    have cp := path_sheet_compact (fun _ => s) (fun _ => h) (chamberSigns c) continuous_const continuous_const
      (fun _ _ => hh.ne') signs
    have res : Prod.snd '' {p : ℝ × Plane | p.1 ∈ Icc (0:ℝ) 1 ∧ p.2 ∈ S}=S := by
      ext z; exact ⟨fun ⟨v,h,e⟩ => e ▸ h.2,fun hz => ⟨(0,z),⟨by simp,hz⟩,rfl⟩⟩
    rw [← res]; exact cp.image continuous_snd
  let := isCompact_iff_compactSpace.mp comp
  have pc : IsPreconnected B := by
    apply Topology.IsInducing.subtypeVal.isPreconnected_image.mp
    have e : Subtype.val '' B=T := by
      ext p
      exact ⟨fun ⟨z,hz,he⟩ => he ▸ hz,fun hp => ⟨⟨p,hp.1,hp.2.ge⟩,hp,rfl⟩⟩
    rw [e]; exact boundary_preconnected s h hh c
  have hl (p : S) (i : Fin 3) := right_ne_zero_of_mul (p.2.1 i).ne'
  have hr (p : S) (i : Fin 3) := (radii_pos_of_chamber s h p.1 hh.ne' (hl p) i).ne'
  have cont : Continuous F := continuous_iff_continuousAt.mpr fun p =>
    (chargeMap_smooth s h p.1 (hl p) (hr p)).continuousAt.comp continuous_subtype_val.continuousAt
  have nz {p : S} (hp : p ∈ Bᶜ) : J p.1 ≠ 0 := fun e => hp ⟨p.2.1,e⟩
  have localVal : IsLocalHomeomorphOn (Subtype.val : S → Plane) Bᶜ := by
    apply (isLocalHomeomorphOn_iff_isOpenEmbedding_restrict _).mpr
    intro p hp
    have diff : ContinuousAt J p.1 := by
      have rr (i : Fin 3) : ContinuousAt (fun z : Plane => radii s h z.1 z.2 i) p.1 := by
        fin_cases i <;> dsimp [radii] <;> fun_prop
      have dl (i : Fin 3) : ContinuousAt (fun z : Plane => coordinates s h z.1 z.2 i) p.1 := by
        fin_cases i <;> dsimp [coordinates] <;> fun_prop
      unfold J detH
      dsimp only [Fin.sum_univ_three,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two]
      fun_prop (disch := exact hr p _)
    have mem : p.1 ∈ interior S := mem_interior_iff_mem_nhds.mpr <|
      inter_mem (hc.mem_nhds p.2.1) ((continuousAt_const.eventually_lt diff (lt_of_le_of_ne p.2.2 (nz hp).symm)).mono
        fun _ h => h.le)
    let U : Set S := Subtype.val ⁻¹' interior S
    refine ⟨U,continuous_subtype_val.continuousAt.preimage_mem_nhds (isOpen_interior.mem_nhds mem),?_⟩
    have eq : range (U.domRestrict (Subtype.val : S → Plane))=interior S := by
      ext p; exact ⟨fun ⟨v,h⟩ => h ▸ v.2,fun h => ⟨⟨⟨p,interior_subset h⟩,h⟩,rfl⟩⟩
    exact ⟨IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal,eq ▸ isOpen_interior⟩
  have regular : IsLocalHomeomorphOn F Bᶜ :=
    (chargeMap_regular s h hh.ne').comp localVal (fun p hp => ⟨hl p,hr p,nz hp⟩)
  have binj : InjOn F B := fun p hp q hq eq => Subtype.ext (boundary_injective s h hh c hp hq eq)
  have loc (p : S) (hp : p ∈ B) : ∃ U ∈ 𝓝 p, InjOn F U := by
    obtain ⟨U,hU,inj⟩ := boundary_local s h hh (chamberSigns c) p.1 p.2.1 hp.2
    exact ⟨Subtype.val ⁻¹' U,continuous_subtype_val.continuousAt.preimage_mem_nhds hU,
      fun v hv w hw eq => Subtype.ext (inj ⟨hv,v.2⟩ ⟨hw,w.2⟩ eq)⟩
  have inj := Finish.one_sheet B pc cont regular binj loc
  intro p hp q hq eq
  exact congrArg Subtype.val (inj (a₁ := ⟨p,hp⟩) (a₂ := ⟨q,hq⟩) eq)

end MaxwellCausticExtremum.Chart

namespace MaxwellCausticExtremum
open MaxwellThreeData

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem at_most_one_extremum :
    ∀ (q : Fin 3 → ℝ) (a : Fin 3 → E), AffineIndependent ℝ a → (∀ i,q i ≠ 0) →
      (∀ x ∈ equilibria q a, HasNondegenerateHessianAt (potential q a) x) →
      let P := (affineSpan ℝ (Set.range a) : Set E)
      {x | x ∈ P ∧ x ∈ equilibria q a ∧ IsLocalExtrOn (potential q a) P x}.encard ≤ 1 :=
  extremum_of_chart_injective Chart.sheet_injective

end MaxwellCausticExtremum

end
end
