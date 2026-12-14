import Conjectures.Tfc.Tf022Part01.CenteredFloor
open TfcTf000 MeasureTheory Set
namespace CriticalScale
def CenteredWitness (a : Parameters) (g : Profile a.N) (z : Space a.N) (v : Profile a.N) (R : ℝ) : Prop :=
  (v =ᵐ[lebesgue a.N] fun x => g (x+z)) ∧
    (∃ f : ℝ → ℝ, AntitoneOn f (Ici 0) ∧ ∀ x, v x=f ‖x‖) ∧ v 0=essSup g (lebesgue a.N) ∧
    0<R ∧ (∀ x, ‖x‖<R → 0<v x) ∧ (∀ x, R≤‖x‖ → v x=0) ∧ IsGroundState a v ∧ essSup v (lebesgue a.N)=essSup g (lebesgue a.N) ∧
    (∀ x, ‖x‖=R → potential a v x=BoundaryScalar.boundaryNonlinearity a.p a.q (BoundaryScalar.jumpValue a.p a.q)) ∧
    (∀ x, ‖x‖<R → BoundaryScalar.jumpValue a.p a.q ≤ v x)
theorem exists_centeredWitness {a : Parameters} {g : Profile a.N} (h : IsGroundState a g) (hp : 2<a.p) :
    ∃ z v R, CenteredWitness a g z v R := centered_ball_floor h hp
end CriticalScale
