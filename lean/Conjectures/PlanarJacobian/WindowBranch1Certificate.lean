import Conjectures.PlanarJacobian.WindowBranch1Certificate.Mod2053Root1
import Conjectures.PlanarJacobian.WindowBranch1Certificate.Mod2053Root2
import Conjectures.PlanarJacobian.WindowBranch1Certificate.Mod2053Root3
import Conjectures.PlanarJacobian.WindowBranch1Certificate.Mod2053Root4
import Conjectures.PlanarJacobian.WindowBranch1Certificate.Mod2053Root5

theorem Conjectures.PlanarJacobian.WindowBranch1Certificate : (by
  classical
  exact
    let eOf : ℕ × ℕ → Fin 2 →₀ ℕ := fun e =>
      Finsupp.single 0 e.1 + Finsupp.single 1 e.2
    let Vp : List (ℕ × ℕ) := [(0, 0), (1, 0), (8, 14), (8, 16), (0, 8)]
    let Vq : List (ℕ × ℕ) := [(0, 0), (2, 1), (12, 21), (12, 24), (0, 12)]
    let point : ℕ × ℕ → ℚ × ℚ := fun e => ((e.1 : ℚ), (e.2 : ℚ))
    let poly : List (ℕ × ℕ) → Set (ℚ × ℚ) := fun vertices =>
      convexHull ℚ (point '' {e | e ∈ vertices})
    let Ep := {e : Fin 9 × Fin 17 // point (e.1.val, e.2.val) ∈ poly Vp}
    let Eq := {e : Fin 13 × Fin 25 // point (e.1.val, e.2.val) ∈ poly Vq}
    let R := MvPolynomial ((Ep ⊕ Eq) ⊕ Unit) ℚ
    let A := MvPolynomial (Fin 2) R
    let P : A := Finset.univ.sum (fun e : Ep =>
      MvPolynomial.monomial (eOf (e.val.1.val, e.val.2.val))
        (MvPolynomial.X (Sum.inl (Sum.inl e)) : R))
    let Q : A := Finset.univ.sum (fun e : Eq =>
      MvPolynomial.monomial (eOf (e.val.1.val, e.val.2.val))
        (MvPolynomial.X (Sum.inl (Sum.inr e)) : R))
    let vprod := (Vp.map (fun e => P.coeff (eOf e))).prod *
      (Vq.map (fun e => Q.coeff (eOf e))).prod
    let z : R := MvPolynomial.X (Sum.inr ())
    let J : A → A → A := fun P Q =>
      MvPolynomial.pderiv 0 P * MvPolynomial.pderiv 1 Q -
        MvPolynomial.pderiv 1 P * MvPolynomial.pderiv 0 Q
    let difference := J P Q - (MvPolynomial.X (0 : Fin 2) : A) ^ 2
    let I : Ideal R := Ideal.span
      (({z * vprod - 1} : Set R) ∪
        Set.range (fun e : Fin 2 →₀ ℕ => difference.coeff e))
    (1 : R) ∈ I) := by
  apply b1_window_frontend
  intro K _ _ _ p q hrows h1 h8 hc hd _ _
  obtain ⟨w, p', q', hHw, hrow', hA, hD, _, _, hq112, hq212, _, hq311⟩ :=
    B1TopRight.b1_top_and_right p q hrows h1 h8 hc hd
  obtain ⟨hf1, hf2, hf3, hg1, hg2, hg3⟩ :=
    B1EvalSystem.sysOf_zero_of_top_right w p' q' hHw hrow' hA hD hq112 hq212 hq311
  exact B1Mod2053.b1_no_solution
    B1Mod2053Root1.root1_ok B1Mod2053Root2.root2_ok B1Mod2053Root3.root3_ok
    B1Mod2053Root4.root4_ok B1Mod2053Root5.root5_ok
    w (q' 1 11) (q' 2 11) (q' 3 10) (q' 4 10) hHw hf1 hf2 hf3 hg1 hg2 hg3
