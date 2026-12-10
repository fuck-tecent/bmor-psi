import Conjectures.Cuts.Task3b988bfb9a3e2806b0548bb9.T08.Mod55
import Conjectures.Cuts.Task3b988bfb9a3e2806b0548bb9.T08.Mod57
import Conjectures.Cuts.Task3b988bfb9a3e2806b0548bb9.T08.Mod63
import Conjectures.Cuts.Task3b988bfb9a3e2806b0548bb9.T08.Mod65
import Conjectures.Cuts.Task3b988bfb9a3e2806b0548bb9.T08.Mod69
import Conjectures.Cuts.Task3b988bfb9a3e2806b0548bb9.T08.Mod75
import Conjectures.Cuts.Task3b988bfb9a3e2806b0548bb9.T08.Mod77
import Conjectures.Cuts.Task3b988bfb9a3e2806b0548bb9.T08.Mod81
import Conjectures.Cuts.Task3b988bfb9a3e2806b0548bb9.T08.Mod85
import Conjectures.Cuts.Task3b988bfb9a3e2806b0548bb9.T08.Mod87
import Conjectures.Cuts.Task3b988bfb9a3e2806b0548bb9.T08.Mod91
import Conjectures.Cuts.Task3b988bfb9a3e2806b0548bb9.T08.Mod93
import Conjectures.Cuts.Task3b988bfb9a3e2806b0548bb9.T08.Mod95
import Conjectures.Cuts.Task3b988bfb9a3e2806b0548bb9.T08.Mod99
import Conjectures.Cuts.Task3b988bfb9a3e2806b0548bb9.T08.Mod105
import Conjectures.Cuts.Task3b988bfb9a3e2806b0548bb9.A524

open scoped BigOperators

theorem T3B988.compAll :
  ∀ (x1 x2 x3 : ℕ), (3 : ℕ) ≤ x1 → x1 ≤ (105 : ℕ) → Odd x1 → ¬Nat.Prime x1 → x2 < x1 → x2.Coprime x1 → (10 : ℕ) ^ (10 : ℕ) ≤ x3 → x3 ≤ (10 : ℕ) ^ (12 : ℕ) → x3 ≤ (10 : ℕ) ^ (11 : ℕ) → |∑ x13 ∈ Finset.range (x3 + (1 : ℕ)) with x13 % x1 = x2 % x1, ArithmeticFunction.vonMangoldt x13 - ↑x3 / ↑x1.totient| ≤ (4 : ℝ) * √↑x3 + Real.log ↑x3 := by
  intro q a x hq hu hodd hcomp ha hc hx _ hxhi
  have hlog : 0 ≤ Real.log (x : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ x))
  apply le_trans _ (le_add_of_nonneg_right hlog)
  by_cases hsmall : q ≤ 52
  · exact T3B988.compSmall q a x hq hsmall hodd hcomp ha hc hx hxhi
  have casesQ : q = 55 ∨ q = 57 ∨ q = 63 ∨ q = 65 ∨ q = 69 ∨ q = 75 ∨ q = 77 ∨ q = 81 ∨ q = 85 ∨ q = 87 ∨ q = 91 ∨ q = 93 ∨ q = 95 ∨ q = 99 ∨ q = 105 := by
    have key : ∀ t : Fin 106, 52 < (t : ℕ) → (t : ℕ) % 2 = 1 → ¬ Nat.Prime (t : ℕ) → (t : ℕ) = 55 ∨ (t : ℕ) = 57 ∨ (t : ℕ) = 63 ∨ (t : ℕ) = 65 ∨ (t : ℕ) = 69 ∨ (t : ℕ) = 75 ∨ (t : ℕ) = 77 ∨ (t : ℕ) = 81 ∨ (t : ℕ) = 85 ∨ (t : ℕ) = 87 ∨ (t : ℕ) = 91 ∨ (t : ℕ) = 93 ∨ (t : ℕ) = 95 ∨ (t : ℕ) = 99 ∨ (t : ℕ) = 105 := by decide +kernel
    exact key ⟨q, by omega⟩ (by change 52 < q; omega) (by change q % 2 = 1; obtain ⟨j, hj⟩ := hodd; omega) hcomp
  rcases casesQ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact O08DMod55.Q55.bound_q55 ha hc hx hxhi
  · exact O08DMod57.Q57.bound_q57 ha hc hx hxhi
  · exact O08DMod63.Q63.bound_q63 ha hc hx hxhi
  · exact O08DMod65.Q65.bound_q65 ha hc hx hxhi
  · exact O08DMod69.Q69.bound_q69 ha hc hx hxhi
  · exact O08DMod75.Q75.bound_q75 ha hc hx hxhi
  · exact O08DMod77.Q77.bound_q77 ha hc hx hxhi
  · exact O08DMod81.Q81.bound_q81 ha hc hx hxhi
  · exact O08DMod85.Q85.bound_q85 ha hc hx hxhi
  · exact O08DMod87.Q87.bound_q87 ha hc hx hxhi
  · exact O08DMod91.Q91.bound_q91 ha hc hx hxhi
  · exact O08DMod93.Q93.bound_q93 ha hc hx hxhi
  · exact O08DMod95.Q95.bound_q95 ha hc hx hxhi
  · exact O08DMod99.Q99.bound_q99 ha hc hx hxhi
  · exact O08DMod105.Q105.bound_q105 ha hc hx hxhi
