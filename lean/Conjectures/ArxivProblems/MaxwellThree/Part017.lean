import Conjectures.ArxivProblems.MaxwellThree.Part016

section

open Set Filter Topology

namespace MaxwellCausticExtremum.Transport

variable {E X : Type*} [TopologicalSpace E] [TopologicalSpace X]

 

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem restrict_local {F : E → X} {S : Set X} (h : IsLocalHomeomorphOn F (F ⁻¹' S)) :
    IsLocalHomeomorph (S.restrictPreimage F) := by
  apply isLocalHomeomorph_iff_isOpenEmbedding_restrict.mpr
  intro x
  obtain ⟨U,hU,emb⟩ := (isLocalHomeomorphOn_iff_isOpenEmbedding_restrict _).mp h x.1 x.2
  let V : Set (F ⁻¹' S) := Subtype.val ⁻¹' U
  refine ⟨V,continuous_subtype_val.continuousAt.preimage_mem_nhds hU,?_⟩
  let swap : V ≃ₜ ((U.domRestrict F) ⁻¹' S) :=
    { toFun := fun z => ⟨⟨z.1.1,z.2⟩,z.1.2⟩
      invFun := fun z => ⟨⟨z.1.1,z.2⟩,z.1.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  exact (emb.restrictPreimage S).comp swap.isOpenEmbedding

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
def fullFiber (F : E → X) (S : Set X) (x : S) :
    (F ⁻¹' {x.val}) ≃ ((S.restrictPreimage F) ⁻¹' {x}) where
  toFun z := ⟨⟨z.1,show F z.1 ∈ S by rw [show F z.1=x.val from z.2]; exact x.2⟩,Subtype.ext z.2⟩
  invFun z := ⟨z.1.1,congrArg Subtype.val (show S.restrictPreimage F z.1=x from z.2)⟩
  left_inv _ := rfl
  right_inv _ := rfl

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem fiber_count [T2Space E] [T2Space X] {F : E → X} {S : Set X}
    (compact : IsCompact (F ⁻¹' S)) (localInv : IsLocalHomeomorphOn F (F ⁻¹' S))
    {x y : S} (path : Path x y) :
    (F ⁻¹' {x.val}).encard = (F ⁻¹' {y.val}).encard := by
  let := isCompact_iff_compactSpace.mp compact
  have cover := isLocalHomeomorph_iff_isCoveringMap.mp (restrict_local localInv)
  exact encard_congr <| (fullFiber F S x).trans <|
    (Equiv.ofBijective _ (cover.monodromy_bijective (.mk path))).trans (fullFiber F S y).symm

 

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem regular_level_count {A B : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [CompleteSpace A] [NormedAddCommGroup B] [NormedSpace ℝ B]
    {F : A → B} {S : Set B} (compact : IsCompact (F ⁻¹' S))
    (regular : ∀ p, F p ∈ S → ∃ L : A ≃L[ℝ] B, HasStrictFDerivAt F (L : A →L[ℝ] B) p)
    {x y : S} (path : Path x y) : (F ⁻¹' {x.val}).encard = (F ⁻¹' {y.val}).encard := by
  apply fiber_count compact _ path
  intro p hp
  obtain ⟨L,d⟩ := regular p hp
  exact ⟨d.toOpenPartialHomeomorph F,d.mem_toOpenPartialHomeomorph_source,rfl⟩

end MaxwellCausticExtremum.Transport

end
