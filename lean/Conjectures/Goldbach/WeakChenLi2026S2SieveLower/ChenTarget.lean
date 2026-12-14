import Conjectures.Goldbach.WeakChenLi2026S2SieveLower.CountTarget
import Conjectures.Goldbach.WeakChenLi2026S1SieveLower.Sieve.Lower

/-!
Pass from the coprime prime source to the set of sifted differences.
The conversion uses WeakChenS1.theta_eq and WeakChenS1.transfer from
WeakChenLi2026S1SieveLower/Sieve/Lower.lean, Goldbach-Proofs,
commit 535756d182695a46dcc52db63def774131db933d, Apache-2.0.
-/

open Finset Filter WangSieve Dyadic2k.RI
open scoped Classical
noncomputable section
namespace Wang2.Count

lemma chen_count_le (L : ℕ) (z : ℝ) :
    (∑ p ∈ primeInputs L, sieveSetIndicator (primeSet z L) (L-p)) ≤
      ((WeakChenS1.unmarked L ((L:ℝ)^z)).card : ℝ) := by
  simp only [sieveSetIndicator, ← sum_filter, sum_const, nsmul_eq_mul, mul_one]
  refine Nat.cast_le.mpr (card_le_card ?_)
  intro p hp
  obtain ⟨hin,hs⟩ := mem_filter.mp hp
  refine mem_filter.mpr ⟨(mem_filter.mp hin).1, hin, ?_⟩
  intro q hq hlt
  obtain ⟨_,hpr,h2,hnd⟩ := mem_filter.mp hq
  exact hs q (primeSet_mem.mpr ⟨hpr,hpr.odd_of_ne_two (by omega),hnd,hlt.le⟩)

theorem chen_finish (hf : ∀ᶠ L : ℕ in atTop, Even L → 6.533916 ≤ score (50/309) L) :
    ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, 4 ≤ N₀ ∧ ∀ N ≥ N₀, Even N →
      ((6533916/1000000 : ℝ) - ε) * WeakChenS1.theta N ≤
        ((WeakChenS1.sifted N ((N : ℝ) ^ (50/309 : ℝ))).card : ℝ) := by
  intro ε he
  obtain ⟨n,hn⟩ := eventually_atTop.mp hf
  refine ⟨max 4 n, le_max_left _ _, fun N hN hE => ?_⟩
  have h4 := (le_max_left 4 n).trans hN
  have h1 : 1 < N := by omega
  have hz : (N:ℝ) ^ (50/309:ℝ) ≤ N := Real.rpow_le_self_of_one_le
    (by exact_mod_cast h1.le) (by norm_num)
  have hscore := hn N ((le_max_right _ _).trans hN) hE
  have hκ : 6533916 / 1000000 - ε ≤ score (50/309) N :=
    (show (6533916:ℝ) / 1000000 - ε ≤ 6.533916 by linarith).trans hscore
  rw [WeakChenS1.theta_eq]
  exact ((le_div_iff₀ (H_pos h1)).mp hκ).trans
    ((chen_count_le N _).trans (Nat.cast_le.mpr (WeakChenS1.transfer N hz)))

end Wang2.Count
