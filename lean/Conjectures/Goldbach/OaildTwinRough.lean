import Mathlib
import Main
import Conjectures.Goldbach.OaildTwinRough.Finish
import Conjectures.Goldbach.Maynard2025FixedResidue11over21ConvenientDivisors

/- Sieve p+2 with p prime. Below X^(49/100) use Bombieri-Vinogradov.
   Above this cutoff the lower Rosser support itself supplies a convenient
   divisor for the fixed residue -2. This permits level N^(501/1000).
   Prime powers of exponent at least two are removed at the end. -/

theorem Conjectures.Goldbach.OaildTwinRough : (by
  classical
  exact
    let rough := fun m : ℕ => 1 < m ∧ ∀ p : ℕ, p.Prime → p ∣ m → m < p^4
    let Ω := fun m : ℕ => m.primeFactorsList.length
    let F := fun N : ℕ => (Finset.Ioc N (2*N)).filter (fun n => rough (n) ∧ rough (n+2))
    ∃ K : ℕ, ∀ N : ℕ, K ≤ N → 0 < (F N).card) := by
  classical
  obtain ⟨K,hK⟩ := Filter.eventually_atTop.mp
    (Conjectures.Goldbach.OaildTwinRough_aux.hit_eventually
      Conjectures.Goldbach.Maynard2025FixedResidue11over21ConvenientDivisors.1)
  refine ⟨K,?_⟩
  intro N hN
  obtain ⟨n,hi,hp,hg⟩ := hK N hN
  exact Finset.card_pos.mpr ⟨n,Finset.mem_filter.mpr ⟨hi,hp,hg⟩⟩
