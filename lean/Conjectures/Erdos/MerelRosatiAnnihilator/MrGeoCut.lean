import Conjectures.Erdos.MerelFrobeniusDegree.D10
import Conjectures.Erdos.MerelFrobeniusDegree.R01

/-!
Mixed intersections with one arbitrary nonempty effective divisor.
The induction follows MerelFrobeniusDegree.D10, starting at one cut.
-/

open CategoryTheory AlgebraicGeometry TopologicalSpace
open MerelFD.Intersection

namespace MrGeo

variable {K : Type} [Field K] [IsAlgClosed K]
    {A : Over (Spec (.of K))} [IsProper A.hom] (G : PointLaw A)

include G in
private theorem mixed_nonempty {g : ℕ}
    (hdim : (g : WithBot ℕ∞) ≤ topologicalKrullDim A.left)
    (hg : 1 ≤ g) (I : Fin g → A.left.IdealSheafData)
    (hp : ∀ i, PrincipalStalks (I i))
    (h0 : ((I ⟨0, hg⟩).support : Set A.left).Nonempty)
    (ha : ∀ i : Fin g, i.val ≠ 0 → IsAffineOpen (I i).support.compl) :
    (⋂ i, ((I i).support : Set A.left)).Nonempty := by
  induction g with
  | zero => omega
  | succ n ih =>
    by_cases hz : n = 0
    · subst n
      obtain ⟨x,hx⟩ := h0
      refine ⟨x, Set.mem_iInter.mpr (fun i => ?_)⟩
      have hi : i = ⟨0,hg⟩ := Fin.ext (by change i.val = 0; omega)
      rw [hi]
      exact hx
    let J (i : Fin n) := I i.castSucc
    have hlt : (n : WithBot ℕ∞) < topologicalKrullDim A.left :=
      lt_of_lt_of_le (Nat.cast_lt.mpr (Nat.lt_succ_self n)) hdim
    have hp' : ∀ i, PrincipalStalks (J i) := fun i => hp i.castSucc
    obtain ⟨x,hx⟩ := ih hlt.le (by omega) J hp' h0 (fun i hi => ha i.castSucc hi)
    rw [← cut_support] at hx
    let z : (iSup J).subscheme := ⟨x, hx⟩
    by_contra h
    have hs : ((iSup J).support : Set A.left) ⊆ (I (Fin.last n)).support.compl := by
      intro y hy
      rw [cut_support] at hy
      intro hy'
      refine h ⟨y, Set.mem_iInter.mpr ?_⟩
      exact Fin.lastCases hy' (fun i => Set.mem_iInter.mp hy i)
    have := discrete_of_support_subset_affine A.hom _ _ (ha _ hz) hs
    exact hlt.not_ge (dim_le_of_discrete_cut G J hp' z)

variable [IrreducibleSpace A.left] {g : ℕ}

theorem mixed_pos (hg : 1 ≤ g) (hdim : topologicalKrullDim A.left = g)
    (E D : Movable A.left) (ha : IsAffineOpen E.val.support.compl)
    (hne : (D.val.support : Set A.left).Nonempty) :
    0 < topProduct G hdim.le (Function.update (fun _ => E) ⟨0,hg⟩ D) := by
  let I := Function.update (fun _ : Fin g => E) ⟨0,hg⟩ D
  have h0 : I ⟨0,hg⟩ = D := Function.update_self _ _ _
  have ha' (i : Fin g) (hi : i.val ≠ 0) : IsAffineOpen (I i).val.support.compl := by
    have he : i ≠ ⟨0,hg⟩ := fun h => hi (congrArg Fin.val h)
    rw [show I i = E from Function.update_of_ne he _ _]
    exact ha
  suffices h : ∀ d : ℕ∞, IsMovedDegree G (fun i => (I i).val) d → 0 < d from
    (Nat.cast_pos (α := ℕ∞)).mp (h _ (topProduct_spec G hdim.le I))
  rintro _ ⟨a,_,hf,rfl⟩
  apply (intersectionDegree_pos_iff A.hom _ hf).mpr
  refine mixed_nonempty G hdim.ge hg _ (fun i => (movable_principal (I i)).comap _)
    ?_ (fun i hi => affine_compl_comap (ha' i hi) _)
  obtain ⟨x,hx⟩ := hne
  obtain ⟨z,hz⟩ := (translation G (a ⟨0,hg⟩)).hom.surjective x
  refine ⟨z,?_⟩
  change z ∈ ((I ⟨0,hg⟩).val.comap (translation G (a ⟨0,hg⟩)).hom).support
  rw [h0, Scheme.IdealSheafData.support_comap]
  exact show (translation G (a ⟨0,hg⟩)).hom z ∈ D.val.support from hz.symm ▸ hx

theorem constant_zero [AlgebraicGeometry.IsReduced A.left] (f : A ⟶ A)
    (hf : let _ := G.group A; (0 : A ⟶ A) ≫ f = 0)
    (U : A.left.Opens) (hu : IsAffineOpen U) (hs : ∀ x : A.left, f.left x ∈ U) :
    let _ := G.group A
    f = 0 := by
  let _ := G.group A
  have hft : LocallyOfFiniteType (f.left ≫ A.hom) := by rw [Over.w]; infer_instance
  apply Over.OverMorphism.ext
  refine ext_of_apply_eq A.hom Set.univ isOpen_univ.isLocallyClosed dense_univ ?_ ?_
  · intro x _ _
    have ht := MerelFD.Rigidity.constant_in_affine_open A.hom A.hom f.left
      (Over.w f) U hu hs x ((0 : A ⟶ A).left x)
    exact ht.trans (congrArg (fun z : A ⟶ A => z.left x) hf)
  · rw [Over.w,Over.w]

end MrGeo
