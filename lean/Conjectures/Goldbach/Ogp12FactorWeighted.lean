import Mathlib
import Conjectures.Goldbach.Ogp12FactorWeighted.FwGlobal
import Conjectures.Goldbach.Ogp12FactorWeighted.FwATypeI
import Conjectures.Goldbach.Ogp12FactorWeighted.FwABoundary

/- Factored moduli in the weighted Fouvry and Iwaniec problem.

The analytic decomposition follows Theorem B of the OurGoldbachProofs
manuscript fouvry-iwaniec-bv-and-artin at revision c2efbcab.
Parts of the formal proofs adapt the Apache-2.0 sources in Ogp12FiWeighted.
For the extended range, separate a rough squarefree factor and estimate
its fluctuations by correlations on the conic. For intermediate lengths
use a norm class and its differences to control the approximation order.
For short lengths use the five-direction covering estimate.
-/

open Conjectures.Goldbach.Ogp12FactorWeighted_aux

theorem Conjectures.Goldbach.Ogp12FactorWeighted : (by
  classical
  exact
    ∀ θ J C : ℝ, 0 < J → 0 ≤ C → ∀ σ : ℝ, 1/8 ≤ θ → θ < 3/22 → 4*θ-1/2 < σ → σ < 1/4-3*θ/2 → ∃ K X₀ : ℝ, 0 < K ∧ ∀ X : ℝ, X₀ ≤ X →
    let a : ℕ := 1
    let b : ℕ := 1
    let F := fun u v : ℕ => a*u^2 + b*v^2
    let r := fun p : ℕ => ((Finset.range p).filter (fun v => F 1 v % p = 0)).card
    let Ψ := fun q : ℕ => Filter.limUnder Filter.atTop (fun N : ℕ =>
      ∏ p ∈ (Finset.Icc 2 N).filter (fun p => Nat.Prime p ∧ ¬ p ∣ q), (1 - (r p : ℝ)/p)/(1-1/(p : ℝ)))
    let H := fun q c : ℕ => if Nat.Coprime c q then
      Ψ q / (Nat.totient q : ℝ)^2 * (((Finset.range q ×ˢ Finset.range q).filter (fun z => Nat.Coprime z.1 q ∧ F z.1 z.2 % q = c % q)).card : ℝ) else 0
    let M := fun y : ℝ => Real.pi*y/(2*Real.sqrt ((a : ℝ)*b))
    let pairs := fun (y : ℝ) (q c : ℕ) => (Finset.Icc 1 ⌊y⌋₊ ×ˢ Finset.Icc (-(⌊y⌋₊ : ℤ)) (⌊y⌋₊ : ℤ)).filter
      (fun z => F z.1 z.2.natAbs ≤ ⌊y⌋₊ ∧ F z.1 z.2.natAbs % q = c % q)
    let P := fun (y : ℝ) (q c : ℕ) => ∑ z ∈ pairs y q c, ArithmeticFunction.vonMangoldt z.1 * ArithmeticFunction.vonMangoldt (F z.1 z.2.natAbs)
    let Q := ((Finset.Icc 1 ⌊X^(θ-σ)⌋₊) ×ˢ (Finset.Icc 1 ⌊X^σ⌋₊)).image (fun z => z.1*z.2)
    ∀ r₀ : ℕ,
    let c := fun _ : ℕ => r₀
    ∀ y : ℕ → ℝ, (∀ q ∈ Q, 0 ≤ y q ∧ y q ≤ X) →
    (∑ q ∈ Q, (q.divisors.card : ℝ)^C * |P (y q) q (c q) - H q (c q)*M (y q)|) ≤ K * X / (Real.log X ^ J)) := by
  intro θ J C _ _ σ hθ hθ' hlo hhi
  refine fw_weighted_of_endpoint ?_ ⟨hθ,hθ',hlo,hhi⟩ J C
  intro ξ γ h
  obtain ⟨α,β,ha,hb,hb',hab,hu⟩ := h.cutoffs
  obtain ⟨δ,hs⟩ := fw_slack h ha hb hu
  exact fw_endpoint h ha hb hb' (fw_trim_saving h.left h.right)
    (fw_typeI_estimate h.left h.right ha hb hb' hab)
    (fw_second_estimate (by linarith [h.left]) h.right ha (fw_energy_saving hs))
