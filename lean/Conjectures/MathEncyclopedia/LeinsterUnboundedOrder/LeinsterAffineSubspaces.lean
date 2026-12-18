import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic
import Mathlib.LinearAlgebra.AffineSpace.Dimension

namespace SelectionLeinster

open BigOperators

variable {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]

abbrev NonemptyAffineSubspaces :=
  {L : AffineSubspace (ZMod 2) V // (L : Set V).Nonempty}

noncomputable def cosetRepresentative (R : Submodule (ZMod 2) V) (c : V ⧸ R) : V :=
  Classical.choose (R.mkQ_surjective c)

@[simp] lemma mkQ_cosetRepresentative (R : Submodule (ZMod 2) V) (c : V ⧸ R) :
    R.mkQ (cosetRepresentative R c)=c := Classical.choose_spec (R.mkQ_surjective c)

noncomputable def affineCosetEquiv : NonemptyAffineSubspaces (V := V) ≃
    (Σ R : Submodule (ZMod 2) V, V ⧸ R) where
  toFun L := ⟨L.1.direction,L.1.direction.mkQ (Classical.choose L.2)⟩
  invFun p := ⟨AffineSubspace.mk' (cosetRepresentative p.1 p.2) p.1,
    AffineSubspace.mk'_nonempty _ _⟩
  left_inv L := by
    apply Subtype.ext
    let p := Classical.choose L.2
    have hp : p ∈ L.1 := Classical.choose_spec L.2
    have hq : cosetRepresentative L.1.direction (L.1.direction.mkQ p) - p ∈ L.1.direction := by
      apply (Submodule.Quotient.eq L.1.direction).mp
      exact mkQ_cosetRepresentative _ _
    have hv := AffineSubspace.vadd_mem_of_mem_direction hq hp
    have hqL : cosetRepresentative L.1.direction (L.1.direction.mkQ p) ∈ L.1 := by
      simpa only [vadd_eq_add,sub_add_cancel] using hv
    exact AffineSubspace.mk'_eq hqL
  right_inv p := by
    rcases p with ⟨R,c⟩
    dsimp only
    change (⟨(AffineSubspace.mk' (cosetRepresentative R c) R).direction,
      (AffineSubspace.mk' (cosetRepresentative R c) R).direction.mkQ
        (Classical.choose (AffineSubspace.mk'_nonempty (cosetRepresentative R c) R))⟩ :
      Σ R : Submodule (ZMod 2) V, V ⧸ R) = ⟨R,c⟩
    have hdir := AffineSubspace.direction_mk' (cosetRepresentative R c) R
    have hdir' : (AffineSubspace.mk' (cosetRepresentative R c) R).direction = R := hdir
    rw [hdir']
    apply congrArg (fun c : V ⧸ R => (⟨R,c⟩ : Σ R : Submodule (ZMod 2) V, V ⧸ R))
    have hp := Classical.choose_spec (AffineSubspace.mk'_nonempty (cosetRepresentative R c) R)
    have hmem : Classical.choose (AffineSubspace.mk'_nonempty (cosetRepresentative R c) R) -
        cosetRepresentative R c ∈ R := AffineSubspace.mem_mk'.mp hp
    have he := (Submodule.Quotient.eq R).mpr hmem
    exact he.trans (mkQ_cosetRepresentative R c)

end SelectionLeinster
