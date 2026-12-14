import Conjectures.TwinPrimes.RefinedChenCount1715218.BasePack026
import Conjectures.TwinPrimes.RefinedChenCount1715218.ProfilePack045

noncomputable section
namespace Chen1715.Base
open Finset Real BuchstabSwitching ChenCore Filter

theorem total_difference (u : ℝ) (hu : 0 < u) :
    ∀ᶠ X : ℕ in atTop,
      (∑ r ∈ marks X, chenG r * density X (Nat.log 2 r)
        (markLevel X (Nat.log 2 r)) (large X u)) -
      (∑ r ∈ marks X, chenG r * WPlus chenG (markLevel X (Nat.log 2 r)) (large X u)) ≤
        totalCost X u := by
  filter_upwards [cost_branch u hu] with X h
  rw [← sum_sub_distrib,totalCost]
  apply sum_le_sum
  intro r hr
  rw [← mul_sub]
  exact mul_le_mul_of_nonneg_left
    (density_difference_le X r (large X u) (fun _ hp => (large_prime hp).1.pos) (h r hr))
    (g_nonneg r)

theorem budget {u e : ℝ} (hu : 0 < u) (he : 0 < e)
    (hc : ∀ᶠ X : ℕ in atTop, totalCost X u ≤
        (2*z*exp eulerMascheroniConstant*0.00312)*sieveV chenG (large X u)) :
    ∀ᶠ X : ℕ in atTop,
      (∑ r ∈ marks X, chenG r * density X (Nat.log 2 r)
        (markLevel X (Nat.log 2 r)) (large X u)) *
          exp (-eulerMascheroniConstant) / (2*z) ≤
        (3.39287 + e) * sieveV chenG (large X u) := by
  filter_upwards [total_difference u hu, Profile.mark_upper hu he, hc] with X hd hm hs
  have hz := Profile.z_pos
  have hh := div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (hd.trans hs) (exp_pos (-eulerMascheroniConstant)).le)
    (by positivity : (0:ℝ) ≤ 2*z)
  have hc' : (2*z*exp eulerMascheroniConstant*0.00312)*sieveV chenG (large X u) *
      exp (-eulerMascheroniConstant) / (2*z) = 0.00312*sieveV chenG (large X u) := by
    rw [exp_neg]
    field_simp
  rw [hc',sub_mul,sub_div] at hh
  linarith only [hm, hh]

end Chen1715.Base
end
