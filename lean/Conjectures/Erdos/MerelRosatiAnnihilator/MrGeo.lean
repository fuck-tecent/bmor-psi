import Conjectures.Erdos.MerelRosatiAnnihilator.MrGeoBridge
import Conjectures.Erdos.MerelFrobeniusDegree

/-!
An integral positive quadratic form on pointed maps. Its value is the
mixed intersection of a pullback with g-1 copies of a descended symmetric
divisor. Postcomposition with the given Frobenius scales it by q.
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open MerelFD.Intersection MerelFD.Seesaw MerelFD.Polarization

namespace MrGeo

theorem geometry {K : Type} [Field K] [Fintype K] {g : ℕ} {X : Over (Spec (.of K))}
    (G : ∀ Y : Over (Spec (.of K)), AddCommGroup (Y ⟶ X))
    (hX : MerelFD.IsAV X G) (hg : 1 ≤ g) (hdim : topologicalKrullDim X.left = g)
    (F : X ⟶ X) (hF : FrobLocal.FrobOnPoints F) :
    letI := G X
    ∃ B : (X ⟶ X) → ℤ, B 0 = 0 ∧
      (∀ f, 0 ≤ B f) ∧
      (∀ f, (0 : X ⟶ X) ≫ f = 0 → B f = 0 → f = 0) ∧
      (∀ f, (0 : X ⟶ X) ≫ f = 0 → B (-f) = B f) ∧
      (∀ f t, (0 : X ⟶ X) ≫ f = 0 → (0 : X ⟶ X) ≫ t = 0 →
        B (f+t) + B (f-t) = 2*B f + 2*B t) ∧
      (∀ f, (0 : X ⟶ X) ≫ f = 0 → B (f ≫ F) = (Fintype.card K : ℤ)*B f) := by
  have : IsProper X.hom := hX.1
  have : Smooth X.hom := hX.2.1
  have : GeometricallyConnected X.hom := hX.2.2.1
  have : AlgebraicGeometry.IsReduced X.left :=
    MerelFD.Rigidity.reduced_of_smooth X.hom (fun R _ _ _ => FrobLocal.smooth_reduced K R)
  let P : PointLaw X := ⟨G,hX.2.2.2⟩
  have hf := frobeniusOnStalks_of_affine F (fun j _ => FrobLocal.affine_frob F hF j)
  refine bridge P hg hdim F hf (AlgebraicClosure K) ?_
  let k := Spec.map (CommRingCat.ofHom (algebraMap K (AlgebraicClosure K)))
  let Y := (Over.pullback k).obj X
  let H := baseChangeLaw P k
  have := geometricallyReduced_finiteField X.hom
  have : IsIntegral Y.left := group_family_integral P k
  have : IsProper Y.hom := baseChange_proper k X
  have : GeometricallyConnected Y.hom :=
    inferInstanceAs (GeometricallyConnected (pullback.snd X.hom k))
  have : GeometricallyReduced Y.hom :=
    inferInstanceAs (GeometricallyReduced (pullback.snd X.hom k))
  let _ := H.group Y
  change Para H
  intro E L hs f t
  exact MerelFD.Cube.parallelogram H L hs.2.2.1 f t
    (MerelFD.Cube.cube_symmetric H L E hs f t (-t))

end MrGeo
