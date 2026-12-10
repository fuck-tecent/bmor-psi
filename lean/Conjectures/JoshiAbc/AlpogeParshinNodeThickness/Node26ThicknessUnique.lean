import Conjectures.JoshiAbc.AlpogeParshinNodeThickness.Node26Uniqueness
import Conjectures.JoshiAbc.AlpogeParshinNodeThickness.Crit26Compare

open CategoryTheory AlgebraicGeometry GoldbachNode ParshinSmoothStalk ParshinNodeThickness

namespace ParshinThickness

theorem etale_charts_agree (A : Type) [CommRing A] : CrossingAgreement A := by
  intro b c W v s _ _ w eq
  let F : A →+* W.presheaf.stalk w := globalToStalk (v ≫ nodeBase b) w
  let := F.toAlgebra
  let g : NodeRing b →ₐ[A] W.presheaf.stalk w := {
    __ := globalToStalk v w
    commutes' := fun a => (DFunLike.congr_fun (comp_specMap v (scalar b) w) a).symm }
  let j : NodeRing c →ₐ[A] W.presheaf.stalk w := {
    __ := globalToStalk s w
    commutes' := fun a => by
      change globalToStalk s w (scalar c a) = globalToStalk (v ≫ nodeBase b) w a
      rw [eq]
      exact (DFunLike.congr_fun (comp_specMap s (scalar c) w) a).symm }
  exact etale_crossing_eq b c g j (formallyEtale_global_chart v w) (formallyEtale_global_chart s w)

/-- The thickness exponent of a node is independent of its étale chart and uniformizer. -/
theorem unique_thickness {A : Type} [CommRing A] [IsDedekindDomain A]
    {X : Scheme.{0}} {f : X ⟶ Spec (.of A)} {y : X} {m n : ℕ}
    (hm : Thick f (f y).asIdeal y m) (hn : Thick f (f y).asIdeal y n) : m = n :=
  unique_exponent_of_crossing_agreement (etale_charts_agree A) hm hn

end ParshinThickness
