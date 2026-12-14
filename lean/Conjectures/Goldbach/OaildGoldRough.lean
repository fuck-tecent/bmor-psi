import Mathlib
import Main
import Conjectures.Goldbach.OaildGoldRough.Finish
import Conjectures.Goldbach.OaildGoldRough.FI.APRect
import Conjectures.Goldbach.OaildGoldRough.FI.MoveFinish
import Conjectures.Goldbach.OaildGoldRough.FI.MomentPay

/- Use lower Rosser weights of level H^0.5299 on H minus a prime,
   with the moving-residue dispersion estimate applied to two endpoints.
   Their difference lies in the middle third. -/

theorem Conjectures.Goldbach.OaildGoldRough : (by
  classical
  exact
    let rough := fun m : ℕ => 1 < m ∧ ∀ p : ℕ, p.Prime → p ∣ m → m < p^4
    let Ω := fun m : ℕ => m.primeFactorsList.length
    let F := fun N : ℕ => ((Finset.Icc 1 N).filter (fun n => N ≤ 3*n ∧ 3*n ≤ 2*N)).filter (fun n => rough (n) ∧ rough (N-n))
    ∃ K : ℕ, ∀ N : ℕ, K ≤ N → Even N → 0 < (F N).card) := by
  classical
  have hc := FIGold.ap_common_of_move (FIGold.move_of_good FIGold.r6_good)
  obtain ⟨K,hK⟩ := Filter.eventually_atTop.mp
    (OaildInterior.eventually_hit hc LFunction_eq_zero_re)
  refine ⟨K,?_⟩
  intro N hN he
  obtain ⟨n,hi,hw,hr⟩ := hK N hN he
  exact Finset.card_pos.mpr ⟨n,Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hi,hw⟩,hr⟩⟩
