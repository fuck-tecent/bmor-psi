import Conjectures.Goldbach.AlpogeRouteRatiosSqrtMellinTotalInterior.Box
import Conjectures.Goldbach.AlpogeRouteRatiosSqrtMellinTotalInterior.Assembly
import Conjectures.Goldbach.AlpogeRouteRatiosSqrtMellinEffectiveInterior
import Conjectures.Goldbach.AlpogeRouteRatiosMellinBoxAntidiagonalIntegral
import Conjectures.Goldbach.AlpogeRouteRatiosAffineEnvelopePreserveInputConstant
import Conjectures.Goldbach.AlpogeRouteWeightedConductorAdjustableLoss

theorem Conjectures.Goldbach.AlpogeRouteRatiosSqrtMellinTotalInterior : (by
  classical
  exact let ζq := fun (q : ℕ) (s : ℂ) => riemannZeta s * ∏ p ∈ q.primeFactors, (1 - (p : ℂ) ^ (-s))
    let Aq := fun (q : ℕ) (a b c d : ℂ) => ∏' p : ℕ, if Nat.Prime p ∧ ¬ p ∣ q then ((1 - (p : ℂ) ^ (-c - d)) * (1 - (p : ℂ) ^ (-a - d) - (p : ℂ) ^ (-b - c) + (p : ℂ) ^ (-c - d))) / ((1 - (p : ℂ) ^ (-a - d)) * (1 - (p : ℂ) ^ (-b - c))) else 1
    let Zq := fun (q : ℕ) (a b c d : ℂ) => ζq q (a + b) * ζq q (c + d) / (ζq q (a + d) * ζq q (b + c)) * Aq q a b c d
    let prim := fun (q : ℕ) [NeZero q] => Finset.univ.filter (fun χ : DirichletCharacter ℂ q => χ.IsPrimitive)
    let Me := fun (q : ℕ) [NeZero q] (e : ℕ) => ((prim q).filter (fun χ => χ (-1 : ZMod q) = (-1 : ℂ) ^ e)).card
    let Xqe := fun (q e : ℕ) (s : ℂ) => ((q : ℂ) / (Real.pi : ℂ)) ^ (1 / 2 - s) * Complex.Gamma ((1 - s + (e : ℂ)) / 2) / Complex.Gamma ((s + (e : ℂ)) / 2)
    let Hq := fun (q : ℕ) [NeZero q] (a b : ℂ) => (Me q 0 : ℂ) * Xqe q 0 a * Xqe q 0 b + (Me q 1 : ℂ) * Xqe q 1 a * Xqe q 1 b
    let raw := fun (q : ℕ) [NeZero q] (a b s t : ℂ) =>
      ((prim q).card : ℂ) * Zq q a b s t + Hq q a b * Zq q (1-b) (1-a) s t
    let box := fun (q : ℕ) (η : ℝ) (a b s t : ℂ) =>
      a.re = 1/2 ∧ b.re = 1/2 ∧ s.re = 1/2+η ∧ t.re = 1/2+η ∧
      max (max |a.im| |b.im|) (max |s.im| |t.im|) ≤ 100 * Real.log (2 * (q : ℝ))
    let M := fun (q : ℕ) [NeZero q] (a b s t V : ℂ) =>
      if a+b=1 then Filter.Tendsto (fun z : ℂ => raw q z b s t)
        (nhdsWithin a {a}ᶜ) (nhds V) else V = raw q a b s t
    let RC := fun (ω : ℝ) =>
      ∃ η₀ : ℝ, 0 < η₀ ∧ ∃ B : ℝ, 0 ≤ B ∧ ∀ η : ℝ, 0 < η → η < η₀ →
      ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
        ∀ (q : ℕ) [NeZero q], 1 < q → ∀ a b s t : ℂ, box q η a b s t → ∃ V : ℂ,
          M q a b s t V ∧
          ‖(∑ χ ∈ prim q, DirichletCharacter.LFunction χ a * DirichletCharacter.LFunction (star χ) b /
              (DirichletCharacter.LFunction χ s * DirichletCharacter.LFunction (star χ) t)) - V‖ ≤
            C * (q : ℝ) ^ (1 - ω + ε) * (1 + max (max |a.im| |b.im|) (max |s.im| |t.im|)) ^ B
    let invq : ℕ → ℂ → ℂ := fun q z => if z=1 then 0 else (ζq q z)⁻¹
    let Bq := fun (q : ℕ) (a b s t : ℂ) =>
      ζq q (s+t) * invq q (a+t) * invq q (b+s) * Aq q a b s t
    let regularMain := fun (q : ℕ) [NeZero q] (a b s t : ℂ) =>
      ((prim q).card : ℂ) * ζq q (a+b) * Bq q a b s t +
        Hq q a b * ζq q (2-a-b) * Bq q (1-b) (1-a) s t
    let GRH := ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (z : ℂ),
      0 < z.re → z.re < 1 → χ.LFunction z = 0 → z.re = 1/2
    let R := fun (q : ℕ) [NeZero q] (a b s t : ℂ) =>
      ∑ χ ∈ prim q, χ.LFunction a * (star χ).LFunction b /
        (χ.LFunction s * (star χ).LFunction t)
    let E := fun (q : ℕ) [NeZero q] (a b s t : ℂ) => R q a b s t-regularMain q a b s t
    let sinc : ℝ → ℝ := fun x =>
      if x=1 then 1 else Real.sin (Real.pi*(x-1))/(Real.pi*(x-1))
    let w : ℝ → ℂ := fun x => ((Real.exp (20*(1-x))*(sinc x)^2 : ℝ) : ℂ)
    let W : ℂ → ℂ → ℂ := fun s t =>
      Complex.Gamma (s+1/2) * Complex.Gamma (t+1/2) /
      Complex.Gamma (s+t+1) * mellin w (s+t+1)
    let signedH := fun (q : ℕ) [NeZero q] (a b : ℂ) =>
      (Me q 0 : ℂ)*Xqe q 0 a*Xqe q 0 b-(Me q 1 : ℂ)*Xqe q 1 a*Xqe q 1 b
    let signedR := fun (q : ℕ) [NeZero q] (a b s t : ℂ) =>
      ∑ χ ∈ prim q, χ (-1 : ZMod q) *
        (χ.LFunction a * (star χ).LFunction b / (χ.LFunction s * (star χ).LFunction t))
    let F := fun (q : ℕ) [NeZero q] (s t u v : ℂ) =>
      let a := s+u
      let b := t+v
      W s t * (signedR q a b s t -
        ((Me q 0 : ℂ)-(Me q 1 : ℂ))*ζq q (a+b)*Bq q a b s t -
        signedH q a b * ζq q (2-a-b) * Bq q (1-b) (1-a) s t)
    GRH → ∀ (η ρ C₀ C₁ B ω ε τ : ℝ),
      0 < η → η ≤ 1/16 → 0 < ρ → ρ ≤ η/4 →
      0 < C₀ → 0 < C₁ → 0 ≤ B → 0 < ω → ω ≤ 1/2 → 0 < ε → 0 < τ →
      ∀ P : ℕ, 4 ≤ P → 4 ≤ τ*Real.sqrt P →
    let K := fun P : ℕ => ∏ p ∈ (Finset.range P).filter Nat.Prime,
      (((p : ℝ)/(p-1))/(1-1/Real.sqrt p))
    let θ := 8*(η+ρ)
    let A := fun (q : ℕ) (L : ℝ) => C₀*(q : ℝ)^(1-ω+ε)*(1+100*L)^B
    let U := fun (q : ℕ) (L : ℝ) => C₁*(q : ℝ)^11*(4+400*L)^10
    let s := (1-θ)*(1-ω+ε)+11*θ
    let b := (1-θ)*B+10*θ
    let D := Real.exp 1 * (max 1 (4^10*C₁/C₀))^(Real.sqrt 2/Real.cosh (36*Real.pi*Real.log 6)) * C₀^(1-θ)*(4^10*C₁)^θ
    let H := fun q : ℕ => 30*Real.log (2*(q : ℝ))+60
    let spectrum := fun y : ℝ => ((1/2+η : ℝ) : ℂ)+(y : ℂ)*Complex.I
    let term := fun (q : ℕ) [NeZero q] =>
      ∫ p : ℝ × ℝ in {p | |p.1| ≤ H q ∧ |p.2| ≤ H q},
        ‖deriv (fun v : ℂ => deriv (fun u : ℂ => F q (spectrum p.1) (spectrum p.2) u v) 0) 0‖
    ∀ N : ℕ, 4000000000000000000 ≤ N →
      let Q := N.divisors.filter (fun q => 3 ≤ q)
      (∀ (q : ℕ) [NeZero q], q ∈ Q →
        let L := Real.log (2*(q : ℝ))
        ∀ z w : ℂ, z.re = 1/2+η → w.re = 1/2+η → |z.im| ≤ H q → |w.im| ≤ H q →
          (∀ a b : ℂ, a.re = 1/2 → b.re = 1/2 → |a.im| ≤ 100*L → |b.im| ≤ 100*L →
            a+b ≠ 1 → ‖E q a b z w‖ ≤ A q L) ∧
          (∀ a b : ℂ, |a.re-1/2| ≤ 1/8 → |b.re-1/2| ≤ 1/8 →
            |a.im| ≤ 100*L → |b.im| ≤ 100*L → a+b ≠ 1 → ‖E q a b z w‖ ≤ U q L)) →
      (N : ℝ)^(2*η)/(N.totient : ℝ) *
        (∑ q ∈ Q, if hq : q = 0 then 0 else @term q ⟨hq⟩) ≤
        (65*Real.exp 21)/(η*ρ^2) * D * K P *
          (N : ℝ)^(s+2*η+τ-1) * (1+100*Real.log (2*(N : ℝ)))^b *
          (16/25) * ((1+H N)^5-1)) := by
  exact TotalInterior.assemble
    (TotalInterior.box_bound Conjectures.Goldbach.AlpogeRouteRatiosSqrtMellinEffectiveInterior
      Conjectures.Goldbach.AlpogeRouteRatiosMellinBoxAntidiagonalIntegral)
    Conjectures.Goldbach.AlpogeRouteRatiosAffineEnvelopePreserveInputConstant
    Conjectures.Goldbach.AlpogeRouteWeightedConductorAdjustableLoss
