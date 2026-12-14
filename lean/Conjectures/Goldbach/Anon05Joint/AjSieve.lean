import Conjectures.Goldbach.Anon05Joint.AjCut
import Conjectures.Goldbach.Anon05Joint.AdCentral

open Finset Real Filter GaussianChen GaussDisk Aj05Aux
open scoped Classical
noncomputable section
namespace Aj05

set_option maxHeartbeats 500000 in
lemma compare {X : ℕ} (hx' : 10000 ≤ X) (hv : 1 ≤ V X) (hy : 2 ≤ y X)
    (hm : (∑ p ∈ P X, 1 / N p) ≤ 2 * V X)
    {s t : ℝ} (hs : |s| ≤ 1/200) (ht : |t| ≤ 1/200) :
    ‖cut X s t - law X s t‖ ≤ 564 / V X := by
  have hx : 2 ≤ (X:ℝ) := by exact_mod_cast (show 2 ≤ X by omega)
  have h := Sieve.compare_disk hx hv hy hm hs ht
  have hb := As05.S_lower hx'
  have hc : 0 < ((As05.S X).card:ℝ) := by linarith
  have hc' : ((As05.S X).card:ℂ) ≠ 0 := by exact_mod_cast hc.ne'
  rw [cut, div_sub' hc', norm_div, Complex.norm_natCast, le_div_iff₀ (by linarith),
    div_mul_eq_mul_div, div_le_iff₀ hc]
  have e (a b : ℝ) : s * a + t * b = t * b + s * a := add_comm _ _
  simp_rw [e]
  exact h.trans (mul_le_mul_of_nonneg_left hb (by norm_num : (0:ℝ) ≤ 564))

theorem reduction :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℕ in atTop, ∀ s t : ℝ,
      |s| ≤ (V X)^(-7/16:ℝ) → |t| ≤ (V X)^(-7/16:ℝ) →
      ‖cf X s t - law X s t‖ ≤ C * (V X)^(-1/4:ℝ) := by
  obtain ⟨A,ha,he⟩ := dropped
  obtain ⟨_,_,hm⟩ := mertens
  have hr := (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<7/16)).comp p_v_lim
  refine ⟨8*A+564,by positivity,?_⟩
  filter_upwards [he,hm,p_y_event,eventually_ge_atTop 10000,
    p_v_lim.eventually (eventually_ge_atTop 1),
    hr.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/200))] with X h₁ h₃ hy hx hv hu
  intro s t hs ht
  have hr' : V X ^ (-7/16:ℝ) ≤ 1/200 := by rw [neg_div];exact le_of_lt hu
  have h := compare hx hv hy.2.2.1 h₃.2 (hs.trans hr') (ht.trans hr')
  have hmax : abs (max |s| |t|) ≤ V X ^ (-3/8:ℝ) := by
    rw [abs_of_nonneg (show 0 ≤ max |s| |t| by positivity)]
    exact (max_le hs ht).trans (Real.rpow_le_rpow_of_exponent_le hv (by norm_num))
  have hb := tiny_angle hv ha hmax
  rw [abs_of_nonneg (show 0 ≤ max |s| |t| by positivity)] at hb
  exact (norm_sub_le_norm_sub_add_norm_sub _ (cut X s t) _).trans
    ((add_le_add (h₁ s t) h).trans hb)

end Aj05
