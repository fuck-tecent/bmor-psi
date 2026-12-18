import Conjectures.Cuts.Refuteaf91745f782edf85ec17fbf0.Cert
import Conjectures.Cuts.Refuteaf91745f782edf85ec17fbf0.Link
import Conjectures.Cuts.Refuteaf91745f782edf85ec17fbf0.Hom


theorem Conjectures.Cuts.Refuteaf91745f782edf85ec17fbf0 : ¬ (by
  classical
  exact
    let P := EuclideanSpace ℝ (Fin 3)
    let L := fun v : P => let q := ‖v‖-v 2
    let t : ℂ × ℂ := if q = 0 then (1,0) else (((v 0 : ℂ) + v 1 * Complex.I)/q,1)
    (MvPolynomial.C t.1 * MvPolynomial.X 0 - MvPolynomial.C t.2 * MvPolynomial.X 1 : MvPolynomial (Fin 2) ℂ)
    ∀ n : ℕ, ∀ x : Fin n → P, Function.Injective x → LinearIndependent ℂ (fun i => ∏ j ∈ Finset.univ.erase i, L (x j - x i))) := by
  intro h
  apply Matematyka.AtiyahSutcliffe.disproof_atiyah_conjecture_1
  intro n _ x
  let y := fun i => ATB.mirror (x.val i)
  have inj : Function.Injective y := by
    intro i j he
    by_contra hn
    exact x.property i j hn (ATB.mirror_inj he)
  let ψ := fun i j => Matematyka.MalkounCounterexample.canonicalSpinor
    (Matematyka.MalkounCounterexample.unitDir (x.val i) (x.val j))
  exact ATB.lift_indep ψ (fun i j => ATB.form (y j - y i))
    (fun i j hij => ATB.coord _ _ (x.property i j hij)) (h n y inj)
