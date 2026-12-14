import Conjectures.PlanarJacobian.WindowBranch2Certificate.Pivot01
import Conjectures.PlanarJacobian.WindowBranch2Certificate.Pivot02
import Conjectures.PlanarJacobian.WindowBranch2Certificate.Pivot03
import Conjectures.PlanarJacobian.WindowBranch2Certificate.Pivot04
import Conjectures.PlanarJacobian.WindowBranch2Certificate.Pivot05
import Conjectures.PlanarJacobian.WindowBranch2Certificate.Pivot06
import Conjectures.PlanarJacobian.WindowBranch2Certificate.Pivot07
import Conjectures.PlanarJacobian.WindowBranch2Certificate.Pivot08
import Conjectures.PlanarJacobian.WindowBranch2Certificate.Pivot09
import Conjectures.PlanarJacobian.WindowBranch2Certificate.Pivot10
import Conjectures.PlanarJacobian.WindowBranch2Certificate.Terminal
import Conjectures.PlanarJacobian.WindowBranch2Certificate.Unique
import Conjectures.PlanarJacobian.WindowBranch2Certificate.EndRows

theorem Conjectures.PlanarJacobian.WindowBranch2Certificate : (by
  classical
  exact
    let eOf : ℕ × ℕ → Fin 2 →₀ ℕ := fun e =>
      Finsupp.single 0 e.1 + Finsupp.single 1 e.2
    let Vp : List (ℕ × ℕ) := [(0, 0), (1, 0), (8, 14), (8, 16)]
    let Vq : List (ℕ × ℕ) := [(0, 0), (2, 1), (12, 21), (12, 24)]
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
  apply w2_window_frontend
  intro K _ _ _ p q src p1 p8 p08 d12 _ _
  let u := p 2 7
  let r := q 2 11
  let s := q 2 12
  let h := q 1 11
  have H : w2qPublished0 (u^7) = 0 :=
    (w2NormalizedTopToPublished p q src p1 p8 d12).1
  obtain ⟨hp,hq⟩ := w2UniqueCandidate p q src p1 p8 p08 d12
  have zeros (k m : ℕ) (hk : k ≠ 4) :
      W2BranchRows.row (W2Check.candP u r s h) (W2Check.candQ u r s h) k m = 0 := by
    exact (W2BranchRows.maskCongruence p q (W2Check.candP u r s h)
      (W2Check.candQ u r s h) k m hp hq).symm.trans
      ((src k m).trans (if_neg (fun both => hk both.1)))
  exact W2Terminal.w2Tail u r s h H
    (W2Projection.endAll u r s h H (zeros 1 13 (by decide)) (zeros 1 14 (by decide))
      (zeros 0 2 (by decide)) (zeros 0 4 (by decide)))
