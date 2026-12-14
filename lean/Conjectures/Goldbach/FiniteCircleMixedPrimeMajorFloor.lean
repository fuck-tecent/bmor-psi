import Mathlib
import Main
import Conjectures.Goldbach.GmUnsmoothPsiAp
import Conjectures.Goldbach.RhSchoenfeldPsi
import Conjectures.Goldbach.FiniteCircleMixedPrimeMajorFloor.ExplicitThetaAP

theorem Conjectures.Goldbach.FiniteCircleMixedPrimeMajorFloor : (by
  classical
  exact
    let H : ℕ := 10^18
    let L : ℕ := 13*2^58
    let C : ℕ := 4*10^18
    let I := Finset.Ioc (H/2) H
    let J := Finset.Icc (L-H) (C-H/2-1)
    let e := fun (u : ℝ) => Complex.exp (((2*Real.pi*u : ℝ) : ℂ)*Complex.I)
    let S := fun (W : Finset ℕ) (t : ℝ) =>
      ∑ p ∈ W.filter Nat.Prime, ((Real.log (p : ℝ) : ℝ) : ℂ)*e ((p : ℝ)*t)
    let arcs := fun (B : ℕ) => {t : ℝ | t ∈ Set.Icc (0 : ℝ) 1 ∧
      ∃ d ∈ Finset.Icc 1 B, ∃ a ∈ Finset.Icc 0 d, a.Coprime d ∧
        |t - (a : ℝ)/(d : ℝ)| ≤ (B : ℝ)/((d : ℝ)*(H : ℝ))}
    let coeff := fun (U : Set ℝ) (n : ℕ) =>
      (∫ t in U, S I t * S J t * e (-(n : ℝ)*t)).re
    ∀ n ∈ Finset.Icc L C, Even n → (H : ℝ)/4 ≤ coeff (arcs 105) n) :=
  Conjectures.Goldbach.FiniteCircleMixedPrimeMajorFloorAux.finiteCircleMixedPrimeMajorFloor_of_inputs
    LFunction_ne_zero_of_half_lt_re
    Conjectures.Goldbach.GmUnsmoothPsiAp
    Conjectures.Goldbach.RhSchoenfeldPsi
