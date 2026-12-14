import Conjectures.Goldbach.RefinedChenCount17693.DuetLowExpansion
import Conjectures.Goldbach.RefinedChenCount17693.ChenBoxRate

/-!
Combining the two fixed Rosser levels and the two weighted errors.
The short-side exponent alone chooses the level for each box.
-/
noncomputable section
namespace DuetBox
open Finset Filter WangSieve Goldbach.Dyadic2k.HighModulus

open ChenBox (budget tailMods triple_budget)

namespace Switch
open ChenBox.Switch (Tier z normal middle W Prepared obtain_prepared bound support coprime)

def Fits {k L : ℕ} (B : Box k L) (T : Tier) : Prop :=
  B.rate = T.c ∧ (B.belt → T.d ≤ 53495/100000)

def HighFor (T : Tier) (η : ℝ) : Prop :=
  ∀ᶠ k : ℕ in atTop, ∀ L : ℕ, ∀ B : Box k L, Fits B T →
    ∀ s : ArithmeticFunction ℝ, Prepared T η k L s →
      |weightedError (tailMods k L) (W T η L s) B.err| ≤ budget k 21

theorem by_tier (hgrh : DirichletGRH) (T : Tier)
    (high : ∀ η : ℝ, 0 < η → HighFor T η) :
    ∀ᶠ k : ℕ in atTop, ∀ L : ℕ, ∀ B : Box k L, Fits B T →
      (B.hits.card:ℝ) ≤ B.rate * sing L * (B.pool.card:ℝ) / Real.log L + budget k 20 := by
  obtain ⟨η,hη,hη',hp⟩ := obtain_prepared T
  have hz : η ≤ z := hη'.le.trans (by norm_num [z])
  filter_upwards [eventually_on_block hp, high η hη, triple_budget,
    low_saving (small_point hgrh) 1 21,
    eventually_on_block (eventually_ge_atTop (1:ℕ))] with k hready hh ht hl h1 L B hfit
  obtain ⟨s,hs⟩ := hready L B.lower k B.upper
  have hb := bound T hs.seed
  have hm := hs.mass
  rw [← hfit.1] at hm
  exact B.upper_of_weight (σ := sing) ht (support T B.upper hs.seed)
    (coprime T (h1 L B.lower) hz hs.seed) (weight_primes T (h1 L B.lower) hz hs.seed) hs.upper hm
    (hl L B _ hb) (hh L B hfit s hs)

theorem both_tiers (hgrh : DirichletGRH)
    (high : ∀ T : Tier, ∀ η : ℝ, 0 < η → HighFor T η) :
    Upper WangSieve.sing := by
  filter_upwards [by_tier hgrh normal (high normal), by_tier hgrh middle (high middle)]
    with k hn hm L B
  by_cases h : B.belt
  · exact hm L B ⟨by simp [Box.rate,h,middle],fun _ => by norm_num [middle]⟩
  · exact hn L B ⟨by simp [Box.rate,h,normal],fun hb => False.elim (h hb)⟩

end Switch
end DuetBox
end
