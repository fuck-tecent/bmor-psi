import Conjectures.EmberEdisonNumberTheory.BuchstabK3MertensEulerProductTail
import Conjectures.EmberEdisonNumberTheory.BuchstabK3RobinOmegaPrimeFactorBound.External.RobinOmega.PrimeFactorCount
import Conjectures.EmberEdisonNumberTheory.BuchstabK3Regime2BrunEnclosure.External.MultiplicativeBounds.SlabSieveEnclosure
import Conjectures.EmberEdisonNumberTheory.BuchstabK3SlabEnclosure.External.NumericalConstants.CanonicalConstants
import Conjectures.EmberEdisonNumberTheory.BuchstabK3SlabEnclosure.Sieve.Regime2SlabBridge.SlabCertInst
import Conjectures.EmberEdisonNumberTheory.BuchstabK3SlabCertSoundness

theorem Conjectures.EmberEdisonNumberTheory.BuchstabK3SlabEnclosure
    (hJS : ((∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ), 1 / 2 < s.re → (χ ≠ 1 ∨ s ≠ 1) → DirichletCharacter.LFunction χ s ≠ 0)
             → ∀ X₂ : ℝ, 4 * 10 ^ 18 ≤ X₂ → (∀ x : ℝ, X₂ ≤ x → ∀ d a : ℕ, 3 ≤ d → (d : ℝ) ≤ Real.sqrt x
               → Nat.Coprime a d → |((((Finset.range (Nat.floor x + 1)).filter fun p => p.Prime ∧ Nat.ModEq d p a).card) : ℝ) - (intervalIntegral (fun t : ℝ => 1 / Real.log t) (2 : ℝ) x MeasureTheory.volume) / (Nat.totient d : ℝ)|
               ≤ ((3 / (8 * Real.pi) + (6 + 1 / Real.pi) / (4 * Real.log X₂) + 6 / (Real.log X₂) ^ 2 + (Real.eulerMascheroniConstant + Real.log (Real.log 2) + ∑' k : ℕ, (Real.log 2) ^ (k + 1) / (((k + 1 : ℕ) : ℝ) * ((k + 1).factorial : ℝ))) / (Real.sqrt X₂ * Real.log X₂))) * Real.sqrt x * Real.log x)))
    (hSch : ((∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ), 1 / 2 < s.re → (χ ≠ 1 ∨ s ≠ 1) → DirichletCharacter.LFunction χ s ≠ 0)
              → (∀ x : ℝ, 2657 ≤ x → |((((Finset.range (Nat.floor x + 1)).filter Nat.Prime).card) : ℝ) - ((intervalIntegral (fun t : ℝ => 1 / Real.log t) (2 : ℝ) x MeasureTheory.volume) + (Real.eulerMascheroniConstant + Real.log (Real.log 2) + ∑' k : ℕ, (Real.log 2) ^ (k + 1) / (((k + 1 : ℕ) : ℝ) * ((k + 1).factorial : ℝ))))|
                ≤ Real.sqrt x * Real.log x / (8 * Real.pi))))
    (hMert : ((0.261497 ≤ (Real.eulerMascheroniConstant + ∑' p : Nat.Primes, (Real.log (1 - 1 / (p.1 : ℝ)) + 1 / (p.1 : ℝ)))
                 ∧ (Real.eulerMascheroniConstant + ∑' p : Nat.Primes, (Real.log (1 - 1 / (p.1 : ℝ)) + 1 / (p.1 : ℝ)))
                 ≤ 0.261498) ∧ (∀ x : ℝ, 2 ≤ x → Real.log (Real.log x) + (Real.eulerMascheroniConstant + ∑' p : Nat.Primes, (Real.log (1 - 1 / (p.1 : ℝ)) + 1 / (p.1 : ℝ))) - ((2.964e-6 : ℝ) / Real.log x)
                 ≤ (∑ p ∈ (Finset.range (Nat.ceil x)).filter Nat.Prime, (1 : ℝ) / p) ∧ (∑ p ∈ (Finset.range (Nat.ceil x)).filter Nat.Prime, (1 : ℝ) / p)
                 ≤ Real.log (Real.log x) + (Real.eulerMascheroniConstant + ∑' p : Nat.Primes, (Real.log (1 - 1 / (p.1 : ℝ)) + 1 / (p.1 : ℝ))) + (if x > (10 : ℝ) ^ 12 then (6.836e-6 : ℝ) / Real.log x else if Real.log x > 10 then 2 / (Real.sqrt x * Real.log x) else if Real.log x > 8.9 then (1.614e-3 : ℝ) else (1 : ℝ))))) :
    ((∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ), 1 / 2 < s.re → (χ ≠ 1 ∨ s ≠ 1) → DirichletCharacter.LFunction χ s ≠ 0)
      → ∀ c ∈ BuchstabSwitching.allSlabs, ∀ N : ℕ, Even N → c.X_lo ≤ N → N < c.X_hi → ∃ scale : ℚ, 0 < scale
      ∧ (((c.main_num : ℚ) / (c.den : ℚ)) - ((c.err_num : ℚ) / (c.den : ℚ))) * scale ≤ (((((((Finset.range N).filter (fun p => p.Prime
              ∧ ¬ p ∣ N))).filter (fun p => ∀ r ∈ Finset.range c.z, r.Prime → ¬ r ∣ N - p))).card : ℚ) - (1 / 2 : ℚ) * ∑ q ∈ ((Finset.Ico c.z c.y).filter (fun q => q.Prime
            ∧ ¬ q ∣ N)), (((((((((Finset.range N).filter (fun p => p.Prime ∧ ¬ p ∣ N))).filter (fun p => ∀ r ∈ Finset.range c.z, r.Prime
              → ¬ r ∣ N - p))).filter (fun p => q ∣ N - p))).card : ℚ) + ((((((Finset.range N).filter (fun p => p.Prime
              ∧ ¬ p ∣ N))).filter (fun p => q ^ 2 ∣ N - p))).card : ℚ)))) := by
  have hli2 : (1 / 3 : ℝ) < BuchstabSwitching.External.canonicalConstants.li2 ∧ BuchstabSwitching.External.canonicalConstants.li2 < 3 :=
    ⟨by linarith [BuchstabSwitching.External.canonicalConstants.li2_bounds.1], by linarith [BuchstabSwitching.External.canonicalConstants.li2_bounds.2]⟩
  exact BuchstabSwitching.External.slabSieveEnclosurePremise_of_sieveBridge
    (li2 := BuchstabSwitching.External.canonicalConstants.li2) (C := BuchstabSwitching.External.canonicalConstants)
    ⟨⟨hJS, hSch, BuchstabSwitching.External.robinOmegaBound_holds, hli2⟩, hMert,
      BuchstabSwitching.SieveInst.allSlabs_bridges_inst BuchstabSwitching.External.canonicalConstants⟩
