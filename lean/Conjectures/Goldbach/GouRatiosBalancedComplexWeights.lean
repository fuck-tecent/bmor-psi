import Mathlib
import Conjectures.Goldbach.GouRatiosBalancedComplexWeights.Assembly

theorem Conjectures.Goldbach.GouRatiosBalancedComplexWeights : (by
  classical
  exact let C₀ : ℝ := ∏' p : ℕ, if Nat.Prime p ∧ 2 < p then 1 - 1 / ((p : ℝ) - 1) ^ 2 else 1
    let SS := fun N : ℕ => 2 * C₀ * ∏ p ∈ N.primeFactors.filter (fun p => 2 < p), ((p : ℝ) - 1) / ((p : ℝ) - 2)
    let ζq := fun (q : ℕ) (s : ℂ) => riemannZeta s * ∏ p ∈ q.primeFactors, (1 - (p : ℂ) ^ (-s))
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
    ∀ ω : ℝ, 0 < ω → ω ≤ 1/2 → RC ω → (∀ (Q : ℕ) [NeZero Q] (χ : DirichletCharacter ℂ Q) (z : ℂ), 0 < z.re → z.re < 1 → DirichletCharacter.LFunction χ z = 0 → z.re = 1 / 2) →
      ∀ ε : ℝ, 0 < ε → ∃ C κ : ℝ, 0 < C ∧ 0 < κ ∧ ∃ N₀ : ℕ, 4 ≤ N₀ ∧
        ∀ N : ℕ, N₀ ≤ N → Even N → ∀ alpha beta : ℂ,
          0 ≤ alpha.re → alpha.re ≤ ω → 0 ≤ beta.re → beta.re ≤ ω →
          alpha.im + beta.im = 0 → |alpha.im| ≤ κ * Real.log (N : ℝ) →
          ‖(∑ m ∈ Finset.Icc 1 (N-1),
            (ArithmeticFunction.vonMangoldt m : ℂ) * (ArithmeticFunction.vonMangoldt (N-m) : ℂ) *
              (m : ℂ)^(-alpha) * ((N-m : ℕ) : ℂ)^(-beta)) -
            (SS N : ℂ) * (N : ℂ)^(1-alpha-beta) *
              (Complex.Gamma (1-alpha) * Complex.Gamma (1-beta) / Complex.Gamma (2-alpha-beta))‖
            ≤ C * (N : ℝ)^(1-ω+ε)) := by
  classical
  dsimp only
  intro ω _ hω hRC hGRH ε hε
  have hRC' : GouRatiosInput.RC ω := by
    simpa only [GouRatiosInput.RC, GouRatiosInput.box, GouRatiosInput.mainValue,
      GouRatiosInput.raw, GouRatiosInput.Zratio, GouMainAnalytic.Z, GouMainAnalytic.H,
      GouMainAnalytic.Me, GouMainAnalytic.P, GouMainAnalytic.X, GouReciprocalKernel.finiteEuler,
      GouEulerStrip.A, GouEulerStrip.factor, GouParityRecovery.ratio, GouParityRecovery.prim,
      MulChar.star_eq_inv] using hRC
  obtain ⟨C, κ, hC, hκ, hb⟩ := GouComplexWeights.pointwise_W hGRH hω hRC' hε
  refine ⟨C, κ, hC, hκ, 32, by norm_num, ?_⟩
  intro N hN he alpha beta hα0 hαω hβ0 hβω him hξ
  exact hb N hN he alpha beta hα0 hαω hβ0 hβω him hξ
