import Mathlib.Algebra.Group.Int.Units
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

theorem Conjectures.Goldbach.AgfGroupringAugmentationParityAndAmplitudeLock : (by
  classical
  exact ∀ (G : Type) [Group G] (s : ℕ) (u : Fin s → MonoidAlgebra ℤ G),
    (∀ i : Fin s, IsUnit (u i)) →
    let x := ∑ i : Fin s, u i
    let aug : ℤ := x.coeff.sum (fun _ c => c)
    aug.natAbs ≤ s ∧ Even (aug - (s : ℤ))) := by
  classical
  intro G _ s u hu x aug
  let ε := MonoidAlgebra.lift ℤ ℤ G (1 : G →* ℤ)
  have hε (f : MonoidAlgebra ℤ G) : ε f = f.coeff.sum (fun _ c => c) := by
    simp [ε, MonoidAlgebra.lift_apply']
  have ha : aug = ∑ i : Fin s, ε (u i) := by
    change x.coeff.sum (fun _ c => c) = _
    rw [← hε x, show x = ∑ i : Fin s, u i from rfl, map_sum]
  have hunit (i : Fin s) : IsUnit (ε (u i)) := (hu i).map ε
  rw [ha]
  constructor
  · calc
      _ ≤ ∑ i : Fin s, (ε (u i)).natAbs := Int.natAbs_sum_le _ _
      _ = s := by simp [fun i => Int.isUnit_iff_natAbs_eq.mp (hunit i)]
  · have he (i : Fin s) : Even (ε (u i)-1) := by
      rcases Int.isUnit_iff.mp (hunit i) with hi | hi
      · exact ⟨0, by rw [hi]; decide⟩
      · exact ⟨-1, by rw [hi]; decide⟩
    have hsum (S : Finset (Fin s)) : Even (∑ i ∈ S, (ε (u i)-1)) := by
      induction S using Finset.induction_on with
      | empty => simp
      | insert i S hi ih => rw [Finset.sum_insert hi]; exact (he i).add ih
    have hdiff : (∑ i : Fin s, (ε (u i)-1)) = (∑ i : Fin s, ε (u i)) - (s : ℤ) := by
      rw [Finset.sum_sub_distrib]
      simp
    rw [← hdiff]
    exact hsum Finset.univ
