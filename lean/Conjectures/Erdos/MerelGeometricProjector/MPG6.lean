import Mathlib
import Conjectures.Erdos.MerelGeometricProjector.T13

namespace MGPAuxMerelFamily

open CategoryTheory AlgebraicGeometry MGPAuxMerelProjNorm MGPAuxMerelDifferential MGPAuxMerelDifferential.Trace
noncomputable section
variable {k : Type} [Field k] [CharZero k]
    {X Y : Over (Spec (CommRingCat.of k))}

set_option maxHeartbeats 2800000 in
lemma retract (G : GroupLaw X) (J : GroupLaw Y)
    (hX : IsProper X.hom ∧ Smooth X.hom ∧ GeometricallyConnected X.hom ∧ Pulls G)
    (hY : IsProper Y.hom ∧ Smooth Y.hom ∧ GeometricallyConnected Y.hom ∧ Pulls J)
    (i : Y ⟶ X) [Mono i] (hi : Linear J G i) :
    let _ := J Y
    ∃ (n : ℕ), 1 ≤ n ∧ ∃ r : X ⟶ Y, Linear G J r ∧ i ≫ r = n • 𝟙 Y := by
  classical
  have _ : IsProper X.hom := hX.1
  have _ : Smooth X.hom := hX.2.1
  have _ : GeometricallyConnected X.hom := hX.2.2.1
  have _ : IsProper Y.hom := hY.1
  have _ : Smooth Y.hom := hY.2.1
  have _ : GeometricallyConnected Y.hom := hY.2.2.1
  have _ : IsIntegral X.left := integral_all G hX.2.2.2
  have _ : IsIntegral Y.left := integral_all J hY.2.2.2
  obtain ⟨u,x,hη⟩ := generic_exists (X := X)
  have _ : CharZero X.left.functionField := (RingHom.charZero_iff u.hom.injective).mp inferInstance
  have _ : Mono x.left := by
    unfold Generic at hη
    rw [hη]
    infer_instance
  obtain ⟨L,_,E,_,δ,_,a,hfin,halg,⟨P⟩⟩ :=
    frame_exists G hX.2.2.2 J hY.2.2.2 i x hη
  obtain ⟨n,hn,r,hr⟩ := P.obtain_relation hX.2.2.2 hY.2.2.2 hi halg hfin
  exact ⟨n,hn,finish G hX.2.2.2 J hY.2.2.2 hη i r n hr⟩

end
end MGPAuxMerelFamily
