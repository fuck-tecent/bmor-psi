import Mathlib
import Conjectures.Erdos.MerelEndomorphismRank.Point
import Conjectures.Erdos.MerelEndomorphismRank.Jet
import Conjectures.Erdos.MerelEndomorphismRank.Finite
import Conjectures.Erdos.MerelEndomorphismRank.Etale

open CategoryTheory AlgebraicGeometry MERLocalCompact

set_option maxHeartbeats 2000000 in
lemma MERLocalCompact.complex_div : (by
  classical
  exact
    ∀ (K : Type) [Field K] [NumberField K] (g n : ℕ), 1 ≤ g → 1 ≤ n →
    let S := AlgebraicGeometry.Spec (CommRingCat.of K)
    let O := CategoryTheory.Over S
    let H := fun X Y : O => Quiver.Hom X Y
    let m := fun {X Y Z : O} (f : H X Y) (g : H Y Z) => CategoryTheory.CategoryStruct.comp f g
    let AV := fun (X : O) (G : ∀ Y : O, AddCommGroup (H Y X)) =>
      AlgebraicGeometry.IsProper X.hom ∧ AlgebraicGeometry.Smooth X.hom ∧ AlgebraicGeometry.GeometricallyConnected X.hom ∧
      ∀ (Y Z : O) (f : H Y Z) (u v : H Z X), m f (@Add.add _ (G Z).toAdd u v) = @Add.add _ (G Y).toAdd (m f u) (m f v)
    ∀ (X : O) (G : ∀ Y : O, AddCommGroup (H Y X)), AV X G →
    topologicalKrullDim X.left = g →
    ∀ κ : CommRingCat.of K ⟶ C,
    let _ : AddCommGroup (Pt κ X) := G (test κ)
    Function.Surjective (fun x : Pt κ X => n • x) ∧ Finite {x : Pt κ X // n • x = 0}) := by
  classical
  intro K _ _ g n hg hn S O H m AV X G hX hx κ
  let q : O := test κ
  let _ : AddCommGroup (H q X) := G q
  let _ : AddCommGroup (H X X) := G X
  let f : H X X := n • (𝟙 X : H X X)
  have hfin : IsFinite f.left := MERLocal.finite K g n hg hn X G hX hx
  have het : Etale f.left := MERLocal.etale K g n hg hn X G hX hx
  have : IsProper X.hom := hX.1
  have : GeometricallyConnected X.hom := hX.2.2.1
  have : ConnectedSpace X.left :=
    GeometricallyConnected.connectedSpace_of_subsingleton (f := X.hom)
  let y : X.left := Classical.arbitrary _
  let d := f.left.finrank y
  have hr (v : X.left) : f.left.finrank v = d :=
    f.left.isLocallyConstant_finrank.apply_eq_of_preconnectedSpace v y
  have act (x : H q X) : x ≫ f = n • x := by
    have h := map_nsmul (pull X G hX.2.2.2 x) n (𝟙 X : H X X)
    change x ≫ f = n • (x ≫ 𝟙 X) at h
    rwa [Category.comp_id] at h
  let raw : H q X → (Spec C ⟶ X.left) := fun x => x.left
  have inj : Function.Injective raw := fun _ _ h => Over.OverMorphism.ext h
  have cards (z : H q X) : Set.encard {x : H q X | n • x = z} = (d : ENat) := by
    have him : raw '' {x : H q X | n • x = z} =
        {x : Spec C ⟶ X.left | x ≫ f.left = z.left} := by
      ext x
      constructor
      · rintro ⟨v,hv,rfl⟩
        exact congrArg raw ((act v).trans hv)
      · intro h
        change x ≫ f.left = z.left at h
        have hw : x ≫ X.hom = q.hom := by
          have hw' := congrArg (fun a => a ≫ X.hom) h
          simpa only [Category.assoc,Over.w] using hw'
        let u : H q X := Over.homMk x hw
        refine ⟨u,?_,rfl⟩
        change n • u = z
        rw [← act]
        exact inj h
    rw [← inj.encard_image, him]
    exact MERLocalSections.pointCount ℂ X.left X.left f.left hfin het d hr z.left
  refine ⟨?_, (Set.finite_of_encard_eq_coe (cards 0)).to_subtype⟩
  change Function.Surjective (fun x : H q X => n • x)
  intro z
  change Set.Nonempty {x : H q X | n • x = z}
  rw [← Set.encard_ne_zero,cards,← cards 0]
  exact Set.encard_ne_zero.mpr ⟨0,smul_zero n⟩
