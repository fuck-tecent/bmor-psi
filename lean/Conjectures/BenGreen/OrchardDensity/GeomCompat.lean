import Conjectures.BenGreen.OrchardDensity.Definitions

noncomputable section
open scoped EuclideanGeometry Finset
namespace EuclideanGeometry
section
variable {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace P] [NormedAddTorsor V P]
def NonCollinearFor (n : ℕ) (S : Set P) : Prop :=
  ∀ (A : Set P), A ⊆ S → A.Finite → A.ncard = n → ¬ Collinear ℝ A
lemma NonCollinearFor.subset {n : ℕ} {S T : Set P} (h : S ⊆ T) (hS : NonCollinearFor n T) :
    NonCollinearFor n S := by
  intro A hA hFin hCard
  exact hS A (hA.trans h) hFin hCard
end
def IsLine (L : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))) : Prop :=
  Module.finrank ℝ L.direction = 1
noncomputable def linesWithPointsFor (k : ℕ) (S : Set (EuclideanSpace ℝ (Fin 2))) : Set (AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))) :=
  let determined_lines := { affineSpan ℝ {p, q} | (p ∈ S) (q ∈ S) (_ : p ≠ q) }
  { L ∈ determined_lines | (↑L ∩ S).ncard = k }
end EuclideanGeometry
end
