import Conjectures.Goldbach.WeakChenUnrestrictedComplementMass.ChenLowCharacters
import Conjectures.Goldbach.WeakChenUnrestrictedComplementMass.ChenBoxExpansion
import Conjectures.Goldbach.WeakChenUnrestrictedComplementMass.ChenBoxRate

/-!
Combining the two fixed Rosser levels and the three weighted errors.
The short-side exponent alone chooses the level for each box.
-/
noncomputable section
namespace ChenBox
open Finset Filter WangSieve Goldbach.Dyadic2k.HighModulus

namespace Switch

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
    low_saving (small_point hgrh) 1 21, loss_saving loss_point 1 21,
    eventually_on_block (eventually_ge_atTop (1:ℕ))] with k hready hh ht hl he h1 L B hfit
  obtain ⟨s,hs⟩ := hready L B.lower k B.upper
  have hb := bound T hs.seed
  have hm := hs.mass
  rw [← hfit.1] at hm
  exact B.upper_of_weight (σ := sing) ht (support T B.upper hs.seed)
    (coprime T (h1 L B.lower) hz hs.seed) hs.upper hm (he L B _ hb)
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
end ChenBox
end
