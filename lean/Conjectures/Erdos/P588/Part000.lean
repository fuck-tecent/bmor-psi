import Mathlib

/-
Vendored from google-deepmind/formal-conjectures at commit 9097e2f90e66d2f6244209cb1c07f7120d17ec53,
files FormalConjecturesForMathlib/Geometry/2d.lean, FormalConjectures/ErdosProblems/101.lean and 588.lean.
Copyright 2025 and 2026 The Formal Conjectures Authors. Licensed under the Apache License, Version 2.0.
Modified: only the definitions needed here, with the plane symbol written out.
-/

section

open scoped EuclideanGeometry

noncomputable instance Module.orientedEuclideanSpaceFinTwo :
    Module.Oriented ℝ (EuclideanSpace ℝ (Fin 2)) (Fin 2) :=
  ⟨Basis.orientation <| PiLp.basisFun 2 _ _⟩

instance fact_finrank_euclideanSpace_fin_two :
    Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2) :=
  ⟨finrank_euclideanSpace_fin⟩

namespace EuclideanGeometry

variable {V P : Type*}
variable [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace P] [NormedAddTorsor V P]

def NonCollinearFor (n : ℕ) (S : Set P) : Prop :=
  ∀ (A : Set P), A ⊆ S → A.Finite → A.ncard = n → ¬ Collinear ℝ A

theorem NonCollinearFor.subset {n : ℕ} {S T : Set P} (h : S ⊆ T) (hS : NonCollinearFor n T) :
    NonCollinearFor n S := by
  intro A hA hFin hCard
  exact hS A (hA.trans h) hFin hCard

def IsLine (L : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))) : Prop :=
  Module.finrank ℝ L.direction = 1

noncomputable def linesWithPointsFor (k : ℕ) (S : Set (EuclideanSpace ℝ (Fin 2))) :
    Set (AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))) :=
  let determined_lines := { affineSpan ℝ {p, q} | (p ∈ S) (q ∈ S) (_ : p ≠ q) }
  { L ∈ determined_lines | (↑L ∩ S).ncard = k }

end EuclideanGeometry

namespace Erdos101

open EuclideanGeometry

noncomputable def numLinesWithFourPointMax (n : ℕ) : ℕ :=
  sSup {((linesWithPointsFor 4 S).ncard)| (S : Set (EuclideanSpace ℝ (Fin 2)))
    (_ : S.ncard = n) (_ : S.Finite) (_ : NonCollinearFor 5 S)}

end Erdos101

namespace Erdos588

open EuclideanGeometry

noncomputable def numLinesWithPointsMax (k n : ℕ) : ℕ :=
  sSup {((linesWithPointsFor k S).ncard) | (S : Set (EuclideanSpace ℝ (Fin 2)))
    (_ : S.ncard = n) (_ : S.Finite) (_ : NonCollinearFor (k + 1) S)}

end Erdos588

end
