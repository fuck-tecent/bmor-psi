import Mathlib.Combinatorics.Enumerative.IncidenceAlgebra
import Mathlib.Basic.Complex.Basic
import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.Data.SetLike.Fintype

theorem Conjectures.Erdos.Ea14MobiusRecovery : (by
  classical
  exact
    ∀ (G : Type) [CommGroup G] [Finite G],
    letI := Fintype.ofFinite (Subgroup G)
    letI : LocallyFiniteOrder (Subgroup G) :=
      LocallyFiniteOrder.ofFiniteIcc (fun _ _ => Set.toFinite _)
    ∀ f : Subgroup G → ℂ,
    let a := fun A : Subgroup G => ∑ B : Subgroup G, if B ≤ A then
      IncidenceAlgebra.mu ℂ B A * f B else 0
    ∀ H : Subgroup G, (∑ B : Subgroup G, if B ≤ H then a B else 0) = f H) := by
  classical
  intro G _ _
  let _ := Fintype.ofFinite (Subgroup G)
  let _ : LocallyFiniteOrder (Subgroup G) :=
    LocallyFiniteOrder.ofFiniteIcc (fun _ _ => Set.toFinite _)
  intro f a H
  dsimp [a]
  rw [← Finset.sum_filter]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_filter, ← Finset.sum_mul]
  have h (B : Subgroup G) :
      ((Finset.univ.filter fun A : Subgroup G => A ≤ H).filter fun A => B ≤ A) = Finset.Icc B H := by
    ext
    simp [and_comm]
  simp_rw [h, IncidenceAlgebra.sum_Icc_mu_right]
  simp
