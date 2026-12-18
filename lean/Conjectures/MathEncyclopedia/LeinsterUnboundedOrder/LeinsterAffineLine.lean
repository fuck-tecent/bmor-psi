import Conjectures.MathEncyclopedia.LeinsterUnboundedOrder.LeinsterAffineHomogenized

namespace SelectionLeinster

variable {V Z : Type*} [AddCommGroup V] [AddCommGroup Z]
    [Module (ZMod 2) V] [Module (ZMod 2) Z]

def lineEmbedding (z : Z) : (ZMod 2 × V) →ₗ[ZMod 2] ((ZMod 2 × Z) × V) where
  toFun x := ((x.1,x.1•z),x.2)
  map_add' x y := by simp [add_smul]
  map_smul' c x := by simp [smul_smul,smul_eq_mul]

lemma lineEmbedding_injective (z : Z) : Function.Injective (lineEmbedding (V := V) z) := by
  intro x y h
  apply Prod.ext
  · exact congrArg (fun a => a.1.1) h
  · exact congrArg (fun a : ((ZMod 2 × Z) × V) => a.2) h

noncomputable def affineLineSubspace (z : Z) (L : NonemptyAffineSubspaces (V := V)) :
    Submodule (ZMod 2) ((ZMod 2 × Z) × V) := (affineHomogenized L).map (lineEmbedding z)

lemma affineLineSubspace_mem (z : Z) (L : NonemptyAffineSubspaces (V := V))
    (ξ : ZMod 2) (z' : Z) (v : V) :
    ((ξ,z'),v) ∈ affineLineSubspace z L ↔ z'=ξ•z ∧ (ξ,v) ∈ affineHomogenized L := by
  constructor
  · rintro ⟨⟨ξ₀,v₀⟩,hx,he⟩
    have hξ : ξ₀=ξ := congrArg (fun a => a.1.1) he
    have hz : ξ₀•z=z' := congrArg (fun a => a.1.2) he
    have hv : v₀=v := congrArg (fun a : ((ZMod 2 × Z) × V) => a.2) he
    refine ⟨by simpa [hξ] using hz.symm,?_⟩
    have hh : (ξ₀,v₀) ∈ affineHomogenized L := hx
    rw [hξ,hv] at hh
    exact hh
  · rintro ⟨hz,hv⟩
    refine ⟨(ξ,v),hv,?_⟩
    apply Prod.ext
    · apply Prod.ext
      · rfl
      · exact hz.symm
    · rfl

lemma affineLineSubspace_one_mem (z : Z) (L : NonemptyAffineSubspaces (V := V)) (v : V) :
    ((1,z),v) ∈ affineLineSubspace z L ↔ v ∈ L.1 := by
  rw [affineLineSubspace_mem,affineHomogenized_one_mem]
  simp

abbrev SubspacesOverLine (z : Z) :=
  {A : Submodule (ZMod 2) ((ZMod 2 × Z) × V) //
    (∀ a ∈ A, a.1.2=a.1.1•z) ∧ ∃ p : V, ((1,z),p) ∈ A}

noncomputable def affineToLineSubspace (z : Z) (L : NonemptyAffineSubspaces (V := V)) :
    SubspacesOverLine (V := V) z := by
  refine ⟨affineLineSubspace z L,?_,?_⟩
  · rintro a ⟨x,hx,rfl⟩
    rfl
  · refine ⟨Classical.choose L.2,?_⟩
    exact (affineLineSubspace_one_mem z L _).mpr (Classical.choose_spec L.2)

lemma lineSubspace_preimage_one (z : Z) (A : SubspacesOverLine (V := V) z) :
    ∃ p : V, (1,p) ∈ A.1.comap (lineEmbedding z) := by
  obtain ⟨p,hp⟩ := A.2.2
  refine ⟨p,?_⟩
  change lineEmbedding z (1,p) ∈ A.1
  simpa [lineEmbedding] using hp

def lineSubspaceToAffine (z : Z) (A : SubspacesOverLine (V := V) z) :
    NonemptyAffineSubspaces (V := V) :=
  ⟨affineSlice (A.1.comap (lineEmbedding z)),lineSubspace_preimage_one z A⟩

noncomputable def affineLineEquiv (z : Z) :
    NonemptyAffineSubspaces (V := V) ≃ SubspacesOverLine (V := V) z where
  toFun := affineToLineSubspace z
  invFun := lineSubspaceToAffine z
  left_inv L := by
    apply Subtype.ext
    change affineSlice ((affineHomogenized L).map (lineEmbedding z) |>.comap (lineEmbedding z))=L.1
    rw [Submodule.comap_map_eq_of_injective (lineEmbedding_injective z)]
    exact affineSlice_homogenized L
  right_inv A := by
    apply Subtype.ext
    change (affineHomogenized ⟨affineSlice (A.1.comap (lineEmbedding z)),lineSubspace_preimage_one z A⟩).map (lineEmbedding z)=A.1
    rw [affineHomogenized_slice]
    apply le_antisymm
    · rintro a ⟨x,hx,rfl⟩
      exact hx
    · intro a ha
      refine ⟨(a.1.1,a.2),?_,?_⟩
      · change lineEmbedding z (a.1.1,a.2) ∈ A.1
        have he : lineEmbedding z (a.1.1,a.2)=a := by
          apply Prod.ext
          · apply Prod.ext
            · rfl
            · exact (A.2.1 a ha).symm
          · rfl
        rwa [he]
      · apply Prod.ext
        · apply Prod.ext
          · rfl
          · exact (A.2.1 a ha).symm
        · rfl

theorem finrank_affineLineSubspace [FiniteDimensional (ZMod 2) V]
    (z : Z) (L : NonemptyAffineSubspaces (V := V)) :
    Module.finrank (ZMod 2) (affineLineSubspace z L)=Module.finrank (ZMod 2) L.1.direction+1 := by
  have h := (Submodule.equivMapOfInjective (lineEmbedding z) (lineEmbedding_injective z)
    (affineHomogenized L)).finrank_eq
  change Module.finrank (ZMod 2) ((affineHomogenized L).map (lineEmbedding z)) = _
  rw [← h]
  exact finrank_affineHomogenized L

end SelectionLeinster
