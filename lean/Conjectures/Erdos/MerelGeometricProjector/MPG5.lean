import Mathlib
import Conjectures.Erdos.MerelGeometricProjector.D8
import Conjectures.Erdos.MerelGeometricProjector.MPG4
import Conjectures.Erdos.MerelGeometricProjector.Pair

namespace MGPAuxMerelFamily

open CategoryTheory AlgebraicGeometry MGPAuxMerelProjNorm MGPAuxMerelDifferential

noncomputable section
variable {k : Type} [Field k] [CharZero k] [IsAlgClosed k]
    {X Y : Over (Spec (CommRingCat.of k))}
    [IsProper X.hom] [Smooth X.hom] [GeometricallyConnected X.hom]

lemma surj_n (G : GroupLaw X) (hG : Pulls G) (n : ℕ) (hn : 1 ≤ n) :
    let _ := G X
    Surjective (n • (𝟙 X : X ⟶ X)).left := by
  let _ := G X
  let a := n • (𝟙 X : X ⟶ X)
  have _ : IsIntegral X.left := integral_group G hG
  have _ : Etale a.left := MGPAuxMPGPrivate.etale k n hn X G
    ⟨inferInstance,inferInstance,inferInstance,hG⟩
  have _ : IsProper (a.left ≫ X.hom) := by rw [Over.w]; infer_instance
  have _ : IsProper a.left := IsProper.of_comp a.left X.hom
  have hd : Dense (Set.range a.left) :=
    a.left.isOpenMap.isOpen_range.dense (Set.range_nonempty _)
  change Surjective a.left
  rw [surjective_iff,← Set.range_eq_univ]
  exact a.left.isClosedMap.isClosed_range.closure_eq.symm.trans hd.closure_eq

lemma nonzero_n (G : GroupLaw X) (hG : Pulls G) (n : ℕ) (hn : 1 ≤ n)
    {h : ℕ} (hh : 1 ≤ h) (hd : topologicalKrullDim X.left = h) :
    let _ := G X
    n • (𝟙 X : X ⟶ X) ≠ 0 := by
  let _ : ∀ T, AddCommGroup (T ⟶ X) := G
  let e := (0 : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X)
  intro _ h₀
  have hsur : Surjective (n • (𝟙 X : X ⟶ X)).left := surj_n G hG n hn
  rw [h₀,← pre_zero G hG (PB.term X)] at hsur
  have h' : Function.Surjective (X.hom ≫ e.left) := (surjective_iff _).mp hsur
  have _ : Subsingleton X.left := by
    constructor
    intro x y
    obtain ⟨x,rfl⟩ := h' x
    obtain ⟨y,rfl⟩ := h' y
    exact congrArg e.left (Subsingleton.elim (X.hom x) (X.hom y))
  have _ : IsIntegral X.left := integral_group G hG
  let _ : PartialOrder X.left := specializationOrder X.left
  unfold topologicalKrullDim at hd
  rw [Order.krullDim_eq_of_orderIso (irreducibleSetEquivPoints (α := X.left)),
    Order.krullDim_eq_zero] at hd
  exact (Nat.ne_of_gt hh) (Nat.cast_injective (R := WithBot ENat) (by simpa using hd.symm))

end
end MGPAuxMerelFamily
