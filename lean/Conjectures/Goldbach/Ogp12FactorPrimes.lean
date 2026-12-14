import Mathlib
import Main
import Conjectures.Goldbach.Ogp12FactorPrimes.FpAbel
import Conjectures.Goldbach.Ogp12FactorPrimes.FpMeshFinal
import Conjectures.Goldbach.Ogp12FactorPrimes.FpAAxis
import Conjectures.Goldbach.Ogp12FactorPrimes.FpPTypeII
import Conjectures.Goldbach.Ogp12FactorWeighted.FwGlobal
import Conjectures.Goldbach.Ogp12FactorWeighted.FwABoundary

/- Theorem B of OurGoldbachProofs/fouvry-iwaniec-bv-and-artin, revision c2efbcab.
Adapted from the Apache-2.0 sources Ogp12FiPrimes and Ogp12FactorWeighted.
Remove the weight on the prime coordinate first. Partial summation then
removes the norm weight. Deduplication uses the prime fibre estimate,
which treats the coordinate 2 separately. -/

open Conjectures.Goldbach.Ogp12FactorWeighted_aux
open Conjectures.Goldbach.Ogp12FactorPrimes_aux

theorem Conjectures.Goldbach.Ogp12FactorPrimes : (by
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
    let M := fun y : ℝ => (∫ u in Set.Ici (2 : ℝ), ∫ v : ℝ,
      let w := (a : ℝ)*u^2+b*v^2
      if 3 ≤ w ∧ w ≤ y then 1/(Real.log u * Real.log w) else 0)/2
    let pairs := fun (y : ℝ) (q c : ℕ) => (Finset.Icc 1 ⌊y⌋₊ ×ˢ Finset.Icc (-(⌊y⌋₊ : ℤ)) (⌊y⌋₊ : ℤ)).filter
      (fun z => F z.1 z.2.natAbs ≤ ⌊y⌋₊ ∧ F z.1 z.2.natAbs % q = c % q)
    let P := fun (y : ℝ) (q c : ℕ) => ((((pairs y q c).filter (fun z => Nat.Prime z.1 ∧ Nat.Prime (F z.1 z.2.natAbs))).image (fun z => F z.1 z.2.natAbs)).card : ℝ)
    let Q := ((Finset.Icc 1 ⌊X^(θ-σ)⌋₊) ×ˢ (Finset.Icc 1 ⌊X^σ⌋₊)).image (fun z => z.1*z.2)
    ∀ r₀ : ℕ,
    let c := fun _ : ℕ => r₀
    ∀ y : ℕ → ℝ, (∀ q ∈ Q, 0 ≤ y q ∧ y q ≤ X) →
    (∑ q ∈ Q, (q.divisors.card : ℝ)^C * |P (y q) q (c q) - H q (c q)*M (y q)|) ≤ K * X / (Real.log X ^ J)) := by
  intro θ J C _ _ σ hθ hθ' hlo hhi
  refine fp_weighted_of_endpoint ?_ ⟨hθ,hθ',hlo,hhi⟩ J C
  intro ξ γ h
  apply fp_prime_endpoint h
  intro ξ' γ' hr
  obtain ⟨α,β,ha,hb,hb',hab,hu⟩ := hr.cutoffs
  obtain ⟨δ,hs⟩ := fw_slack hr ha hb hu
  exact fp_endpoint1 hr ha hb hb' (fw_trim_saving hr.left hr.right)
    (fp_typeI_estimate hr.left hr.right ha hb hb' hab)
    (fp_second_estimate (by linarith [hr.left]) hr.right ha (fw_energy_saving hs))
