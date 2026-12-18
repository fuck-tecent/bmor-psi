import Conjectures.EmberEdisonNumberTheory.BuchstabK3SlabEnclosure
import Conjectures.Goldbach.JsLemma51Assembly
import Conjectures.Goldbach.MertensPremiseAssembly
import Conjectures.Goldbach.RhSchoenfeldPiAssembly

theorem Conjectures.EmberEdisonNumberTheory.BuchstabK3SlabEnclosureGrh
    (hGRH : ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ),
      1 / 2 < s.re → (χ ≠ 1 ∨ s ≠ 1) → DirichletCharacter.LFunction χ s ≠ 0) :
    ∀ c ∈ BuchstabSwitching.allSlabs, ∀ N : ℕ, Even N → c.X_lo ≤ N → N < c.X_hi →
      let candidates := (Finset.range N).filter (fun p => p.Prime ∧ ¬ p ∣ N)
      let sifted := candidates.filter (fun p => ∀ r ∈ Finset.range c.z, r.Prime → ¬ r ∣ N - p)
      let switchPrimes := (Finset.Ico c.z c.y).filter (fun q => q.Prime ∧ ¬ q ∣ N)
      ∃ scale : ℚ, 0 < scale ∧
        ((c.main_num : ℚ) / (c.den : ℚ) - (c.err_num : ℚ) / (c.den : ℚ)) * scale ≤
          (sifted.card : ℚ) - (1 / 2 : ℚ) * (∑ q ∈ switchPrimes,
            (((sifted.filter (fun p => q ∣ N - p)).card : ℚ) +
              ((candidates.filter (fun p => q ^ 2 ∣ N - p)).card : ℚ))) :=
  Conjectures.EmberEdisonNumberTheory.BuchstabK3SlabEnclosure
    Conjectures.Goldbach.JsLemma51Assembly
    Conjectures.Goldbach.RhSchoenfeldPiAssembly
    Conjectures.Goldbach.MertensPremiseAssembly
    hGRH
