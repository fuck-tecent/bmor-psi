import Conjectures.Goldbach.Anon05Joint.AjPApprox
import Conjectures.Goldbach.Anon05Joint.AjSieve

open Finset Real Filter GaussianChen GaussDisk Aj05Aux
open scoped Classical
noncomputable section
namespace Aj05

theorem central :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℕ in atTop, ∀ s t : ℝ,
      |s| ≤ (V X)^(-7/16:ℝ) → |t| ≤ (V X)^(-7/16:ℝ) →
      ‖cf X s t - bell (V X) s * bell (V X) t‖ ≤ C * (V X)^(-1/4:ℝ) := by
  obtain ⟨A,ha,hA⟩ := reduction
  obtain ⟨B,hb,hB⟩ := Aj05.approx
  refine ⟨A+B,by positivity,?_⟩
  filter_upwards [hA,hB] with X h₁ h₂ s t hs ht
  rw [add_mul]
  exact (norm_sub_le_norm_sub_add_norm_sub _ (law X s t) _).trans
    (add_le_add (h₁ s t hs ht) (h₂ s t hs ht))

end Aj05
