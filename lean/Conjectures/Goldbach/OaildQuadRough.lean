import Mathlib
import Main
import Conjectures.Goldbach.OaildQuadRough.Window
import Conjectures.Goldbach.OaildQuadRough.Sieve

/- Use an even block ending at twice the integer part of N/2, then pass to n = 2k. -/

theorem Conjectures.Goldbach.OaildQuadRough : (by
  classical
  exact
    let rough := fun m : ℕ => 1 < m ∧ ∀ p : ℕ, p.Prime → p ∣ m → m < p^4
    let Ω := fun m : ℕ => m.primeFactorsList.length
    let F := fun N : ℕ => ((Finset.Ioc N (2*N)).filter (fun n => Even n)).filter (fun n => rough (n^2+1))
    ∃ K : ℕ, ∀ N : ℕ, K ≤ N → 0 < (F N).card) := by
  classical
  intro rough _Ω F
  obtain ⟨K, hK⟩ := Conjectures.Goldbach.OaildQuadRough_aux.block_to_interval
    Conjectures.Goldbach.OaildQuadRough_aux.sift_block
  refine ⟨K, fun N hN => ?_⟩
  obtain ⟨n, hn, he, hr⟩ := hK N hN
  exact Finset.card_pos.mpr ⟨n, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hn, he⟩, hr⟩⟩
