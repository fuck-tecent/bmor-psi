import Conjectures.Goldbach.Anon12Factor.AfDefs

namespace Conjectures.Goldbach.Anon12Factor_aux

open Finset Filter Topology Ogp12ErdosTotal_aux Ogp12SieveShift_aux
open scoped Classical
noncomputable section

lemma afBudget_le (h : SsVolume) (C : ℝ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, C * ssBudget X ≤ ε * ssBase X := by
  filter_upwards [ssBudget_le h (by decide : (1:ℤ) ≠ 0) C he, ssBase_pos h] with X hx hb
  have hv : ssV 1 (ssZ X) ≤ 1 := by
    calc
      _ ≤ ∏ _p ∈ ssPr (ssZ X), (1:ℝ) := Finset.prod_le_prod₀
        (fun _ hp => sub_nonneg.mpr (ssG_mem 1 (mem_ssPr.mp hp).1).2.le)
        (fun _ hp => sub_le_self 1 (ssG_mem 1 (mem_ssPr.mp hp).1).1)
      _ = 1 := prod_const_one
  exact hx.trans (mul_le_mul_of_nonneg_left (mul_le_of_le_one_right hb.le hv) he.le)

lemma afPowSmall (h : SsVolume) {b : ℝ} (hb : b < 1) (C : ℝ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, C * (X:ℝ)^b ≤ ε * ssBase X := by
  filter_upwards [ssSave hb C,afBudget_le h 1 he] with X h1 h2
  rw [one_mul] at h2
  exact h1.trans h2

end
end Conjectures.Goldbach.Anon12Factor_aux
