import Mathlib
import Conjectures.Goldbach.Ff17MeanSquare.Finish
import Conjectures.Goldbach.FqMonicThreeIrreducibles.ClosingGeometryPart2

open FfBinary FqMonicThree.RayApprox
theorem Conjectures.Goldbach.Ff17MeanSquare : (
by
  classical
  exact
    let w := fun (H p : Polynomial (ZMod 2)) =>
      let v := (2 : ℝ)^p.natDegree - 1
      if p ∣ H then 1/v else -1/v^2
    let S := fun (n : ℕ) (P : Finset (Polynomial (ZMod 2))) (H : Polynomial (ZMod 2)) =>
      ∑ D ∈ P.powerset.filter (fun D => (∑ p ∈ D, p.natDegree) ≤ n/2), ∏ p ∈ D, w H p
    let ok := fun (n m : ℕ) (H : Polynomial (ZMod 2)) =>
      H ≠ 0 ∧ Polynomial.X * (Polynomial.X + 1) ∣ H ∧
      (if m = n then H.natDegree < n else H.natDegree = n)
    let prime := fun (l : ℕ) (f : Polynomial (ZMod 2)) => f.natDegree = l ∧ Irreducible f
    let R := fun (n m : ℕ) (H : Polynomial (ZMod 2)) =>
      (n : ℝ) * m * (({f | prime n f ∧ prime m (H-f)} : Set (Polynomial (ZMod 2))).ncard : ℝ)
    ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ n ≥ N, ∀ m : ℕ, n < 2*m → m ≤ n →
      ∀ P : Finset (Polynomial (ZMod 2)), (∀ p, p ∈ P ↔ Irreducible p ∧ p.natDegree ≤ n/2) →
      ∀ A : Finset (Polynomial (ZMod 2)), (∀ H ∈ A, ok n m H) →
      (∑ H ∈ A, (R n m H - (2 : ℝ)^m * S n P H)^2) ≤
        C * (n : ℝ)^3 * (2 : ℝ)^(m + (3*n)/2)
) := by
  have hr : HasMixedRootBound (ZMod 2) := by
    let : IsAlgClosed (primeRowAmbient 2) := IsAlgClosure.isAlgClosed (ZMod 2)
    exact FqMonicThree.Twist.hasMixedRootBound_of_fixed_plane_rows (K:=ZMod 2) (Ω:=primeRowAmbient 2) 2
      (GoldbachDesk.Hayes.actualPrimeProjectedRows 2)
  classical
  intro w S ok prime R
  refine ⟨constB, by unfold constB; positivity, 1, ?_⟩
  intro n hn m hl hm P hP A hA
  have he := meanSquare hr n m hn (by omega) hm A hA
  rw [link n P hP]
  have hw (H p : FfBinary.F) : w H p = localPair (Nat.card K) H p := by
    dsimp only [w, localPair]
    rw [cardK]
    by_cases h : p ∣ H <;> simp [h]
  simp only [S,hw]
  exact he
