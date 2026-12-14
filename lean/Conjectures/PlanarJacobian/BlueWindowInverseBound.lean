import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Conjectures.PlanarJacobian.InverseDescent
import Conjectures.PlanarJacobian.BlueWindowInverseBound.Main
import Conjectures.PlanarJacobian.BlueWindowInverseBound.PlanarInverseBound

private theorem map_pderiv_window {k K : Type*} [Field k] [Field K] (ι : k →+* K)
    (i : Fin 2) (p : MvPolynomial (Fin 2) k) :
    MvPolynomial.map ι (MvPolynomial.pderiv i p) = MvPolynomial.pderiv i (MvPolynomial.map ι p) := by
  classical
  ext d
  simp [MvPolynomial.coeff_map, MvPolynomial.coeff_pderiv, map_mul, map_natCast]

private theorem totalDegree_map_eq_window {k K : Type*} [Field k] [Field K] (ι : k →+* K)
    (p : MvPolynomial (Fin 2) k) :
    (MvPolynomial.map ι p).totalDegree = p.totalDegree := by
  classical
  have hsupp : (MvPolynomial.map ι p).support = p.support := by
    ext d
    simp [MvPolynomial.mem_support_iff, MvPolynomial.coeff_map, ι.injective.eq_iff' (map_zero ι)]
  simp [MvPolynomial.totalDegree, hsupp]

theorem Conjectures.PlanarJacobian.BlueWindowInverseBound : (by
  classical
  exact
    ∀ (k : Type*) [Field k] [CharZero k],
    let A := MvPolynomial (Fin 2) k
    let X : Fin 2 → A := MvPolynomial.X
    let J : A → A → A := fun P Q =>
      MvPolynomial.pderiv 0 P * MvPolynomial.pderiv 1 Q -
        MvPolynomial.pderiv 1 P * MvPolynomial.pderiv 0 Q
    ∀ F : Fin 2 → A, IsUnit (J (F 0) (F 1)) →
    let d := max (F 0).totalDegree (F 1).totalDegree
    d < 125 → ∃ G : Fin 2 → A,
      (∀ i, (G i).totalDegree ≤ d) ∧
      (fun i => MvPolynomial.bind₁ F (G i)) = X ∧
      (fun i => MvPolynomial.bind₁ G (F i)) = X) := by
  classical
  intro k _ _ A X J F hJ d hd
  let K := AlgebraicClosure k
  let ι : k →+* K := algebraMap k K
  let FK : Fin 2 → MvPolynomial (Fin 2) K := fun i => MvPolynomial.map ι (F i)
  have hJK : IsUnit (MvPolynomial.pderiv 0 (FK 0) * MvPolynomial.pderiv 1 (FK 1) -
      MvPolynomial.pderiv 1 (FK 0) * MvPolynomial.pderiv 0 (FK 1)) := by
    have hmap : MvPolynomial.map ι (J (F 0) (F 1)) =
        MvPolynomial.pderiv 0 (FK 0) * MvPolynomial.pderiv 1 (FK 1) -
        MvPolynomial.pderiv 1 (FK 0) * MvPolynomial.pderiv 0 (FK 1) := by
      simp only [J, FK, map_sub, map_mul, map_pderiv_window]
    rw [← hmap]
    exact hJ.map (MvPolynomial.map ι)
  have hmaxK : max (FK 0).totalDegree (FK 1).totalDegree < 125 := by
    rw [totalDegree_map_eq_window ι (F 0), totalDegree_map_eq_window ι (F 1)]
    exact hd
  have hInvK : ∃ GK : Fin 2 → MvPolynomial (Fin 2) K,
      (fun i => MvPolynomial.bind₁ FK (GK i)) = MvPolynomial.X ∧
      (fun i => MvPolynomial.bind₁ GK (FK i)) = MvPolynomial.X := by
    by_contra hbad
    have hvec : ![FK 0, FK 1] = FK := by
      funext i; fin_cases i <;> rfl
    apply BlueWindowClass.no_counterexample_below_125 (FK 0) (FK 1) hJK hmaxK
    rwa [DegreeWindow.invertiblePair, hvec]
  have hInv : ∃ G : Fin 2 → A,
      (fun i => MvPolynomial.bind₁ F (G i)) = X ∧
      (fun i => MvPolynomial.bind₁ G (F i)) = X :=
    (Conjectures.PlanarJacobian.InverseDescent k K ι F).mpr hInvK
  obtain ⟨G, hFG, hGF⟩ := hInv
  exact ⟨G, BlueWindowClass.planar_inverse_degree_bound F G hJ hGF, hFG, hGF⟩
