import Mathlib
import Conjectures.Goldbach.AlpogeRouteRatiosRegularizedModelExplicitCoarse.Assembly
import Conjectures.Goldbach.AlpogeRouteRatiosRegularizedModelExplicitCoarse.Arithmetic
import Conjectures.Goldbach.AlpogeRouteRatiosRegularizedModelExplicitCoarse.ZetaGamma
import Conjectures.Goldbach.AlpogeRouteRatiosRegularizedModelExplicitCoarse.Diagonal

theorem Conjectures.Goldbach.AlpogeRouteRatiosRegularizedModelExplicitCoarse : (by
  classical
  exact let ζq := fun (q : ℕ) (s : ℂ) => riemannZeta s * ∏ p ∈ q.primeFactors, (1 - (p : ℂ) ^ (-s))
    let Aq := fun (q : ℕ) (a b c d : ℂ) => ∏' p : ℕ, if Nat.Prime p ∧ ¬ p ∣ q then ((1 - (p : ℂ) ^ (-c - d)) * (1 - (p : ℂ) ^ (-a - d) - (p : ℂ) ^ (-b - c) + (p : ℂ) ^ (-c - d))) / ((1 - (p : ℂ) ^ (-a - d)) * (1 - (p : ℂ) ^ (-b - c))) else 1
    let Zq := fun (q : ℕ) (a b c d : ℂ) => ζq q (a + b) * ζq q (c + d) / (ζq q (a + d) * ζq q (b + c)) * Aq q a b c d
    let prim := fun (q : ℕ) [NeZero q] => Finset.univ.filter (fun χ : DirichletCharacter ℂ q => χ.IsPrimitive)
    let Me := fun (q : ℕ) [NeZero q] (e : ℕ) => ((prim q).filter (fun χ => χ (-1 : ZMod q) = (-1 : ℂ) ^ e)).card
    let Xqe := fun (q e : ℕ) (s : ℂ) => ((q : ℂ) / (Real.pi : ℂ)) ^ (1 / 2 - s) * Complex.Gamma ((1 - s + (e : ℂ)) / 2) / Complex.Gamma ((s + (e : ℂ)) / 2)
    let Hq := fun (q : ℕ) [NeZero q] (a b : ℂ) => (Me q 0 : ℂ) * Xqe q 0 a * Xqe q 0 b + (Me q 1 : ℂ) * Xqe q 1 a * Xqe q 1 b
    let invq : ℕ → ℂ → ℂ := fun q z => if z=1 then 0 else (ζq q z)⁻¹
    let Bq := fun (q : ℕ) (a b s t : ℂ) =>
      ζq q (s+t) * invq q (a+t) * invq q (b+s) * Aq q a b s t
    let g : ℂ → ℂ := fun z => if z=1 then 1 else (z-1)*riemannZeta z
    let Zreg := fun (q : ℕ) (z : ℂ) =>
      g z * ∏ p ∈ q.primeFactors, (1-(p : ℂ)^(-z))
    let U := fun (q : ℕ) [NeZero q] (a b s t : ℂ) =>
      ((prim q).card : ℂ)*Zreg q (a+b)*Bq q a b s t -
        Hq q a b*Zreg q (2-a-b)*Bq q (1-b) (1-a) s t
    let model := fun (q : ℕ) [NeZero q] (a b s t : ℂ) =>
      let v := a+b-1
      if v=0 then deriv (fun z : ℂ => U q (a+z/2) (b+z/2) s t) 0 else U q a b s t/v
    let C := fun η : ℝ =>
      1152*(1+2*72^2)*(120 : ℝ)^28*Real.exp 50*(1+1/(2*η))
    RiemannHypothesis → ∀ (η T : ℝ), 0 < η → η ≤ 1/16 → 0 ≤ T →
      ∀ (q : ℕ) [NeZero q], 3 ≤ q → ∀ a b s t : ℂ,
      3/8 ≤ a.re → a.re ≤ 5/8 → 3/8 ≤ b.re → b.re ≤ 5/8 →
      s.re = 1/2+η → t.re = 1/2+η →
      |a.im| ≤ T → |b.im| ≤ T → |s.im| ≤ T → |t.im| ≤ T →
      ‖model q a b s t‖ ≤ C η*(q : ℝ)^6*(4+4*T)^32) := by
  classical
  intro ζq Aq Zq prim Me Xqe Hq invq Bq g Zreg U model C
  intro rh η T hη hη' hT q _ hq a b s t ha₀ ha₁ hb₀ hb₁ hs ht hai hbi hsi hti
  have hi (z : ℂ) : invq q z = RegularizedModelCoarseSource.GouReciprocalKernel.invZetaQ q z := by
    by_cases h : z = 1
    · simp [invq,h]
    · simpa only [invq,ζq,h,ite_false,RegularizedModelCoarseSource.GouMainAnalytic.Z,RegularizedModelCoarseSource.GouReciprocalKernel.finiteEuler] using (RegularizedModelCoarseSource.GouMainAnalytic.invZetaQ_eq q h).symm
  have hB (A D : ℂ) : Bq q A D s t = RegularizedModelCoarseSource.GouMainAnalytic.B q A D s t := by
    dsimp only [Bq]
    rw [hi,hi]
    rfl
  have hU (A D : ℂ) : U q A D s t = RegularizedModelCoarseSource.GouMainAnalytic.numerator q A D s t := by
    dsimp only [U]
    rw [hB,hB]
    rfl
  let M := RegularizedModelBound.envelope η T q
  have hM : 0 ≤ M := by dsimp [M,RegularizedModelBound.envelope]; positivity
  have point (A D : ℂ) (hA : 1/4 ≤ A.re) (hA' : A.re ≤ 3/4)
      (hD : 1/4 ≤ D.re) (hD' : D.re ≤ 3/4)
      (hAi : |A.im| ≤ T+1/8) (hDi : |D.im| ≤ T+1/8) :
      ‖RegularizedModelCoarseSource.GouMainAnalytic.numerator q A D s t‖ ≤ M := by
    apply RegularizedModelBound.pointwise hq hη hT hA hA' hD hD' hAi hDi
    · intro z hlo hhi him
      exact RatioZH.zreg_bound hT hlo hhi him
    · exact RatioZH.h_bound hq hT hA hA' hD hD' (by linarith) (by linarith)
    · intro A' D' h1 h2 h3 h4 hi1 hi2
      exact RatioB.bound rh q hq hη hη' hT h1 h2 h3 h4 hs ht hi1 hi2 hsi hti
  have hbound := RatioDiag.bound_quotient rh hη hη' hT hM ha₀ ha₁ hb₀ hb₁
    hai hbi hs ht point
  dsimp only [model]
  simp_rw [hU]
  apply hbound.trans_eq
  dsimp [M,RegularizedModelBound.envelope,C]
  ring
