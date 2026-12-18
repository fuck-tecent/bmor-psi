import Conjectures.Goldbach.MarscarponeOriginActualSieveLower.BaseRamp

namespace OriginSieve
open Finset Filter MeasureTheory intervalIntegral
open BuchstabSwitching ChenCore BjsBridge ChenMertens SieveDirect
open scoped BigOperators Classical Topology
noncomputable section

def outerBand (N : ℕ) := primeBin N αg (1/3)
def middle (N : ℕ) := primeBin N (1/3) (1/2)
def frac (N a : ℕ) := Real.log a / Real.log N
def wt (N a b : ℕ) := 1/((a : ℝ)-1) * (1/((b : ℝ)-1) * ramp (frac N a) (frac N b))

lemma weighted :
    ∀ᶠ N : ℕ in atTop, (∑ a ∈ outerBand N, ∑ b ∈ middle N, wt N a b) ≤ 5297/10000 := by
  obtain ⟨B,hB⟩ := primeBin_weighted_sum_uniform (by norm_num) (by norm_num)
    isCompact_Icc ramp_cont 0 (1/100000) (by norm_num)
  have hc : ContinuousOn (fun p : ℝ × ℝ => outer p.2)
      ({(0 : ℝ)} ×ˢ Set.Icc αg (1/3)) :=
    outer_cont.comp continuousOn_snd fun p hp => hp.2
  obtain ⟨C,hC⟩ := primeBin_weighted_sum_uniform (G := fun _ => outer)
    (by norm_num [αg]) (by norm_num [αg]) isCompact_singleton hc 0 (1/10000) (by norm_num)
  filter_upwards [eventually_ge_atTop B,eventually_ge_atTop C,eventually_ge_atTop 2] with N hb hc hn
  have h := (abs_le.mp (hC N 1 ∅ 0 rfl hc le_rfl (by omega) (by simp)).1).2
  refine le_trans (b := ∑ a ∈ outerBand N, 1/((a : ℝ)-1) * outer (frac N a)) ?_ ?_
  · refine sum_le_sum fun a ha => ?_
    unfold wt middle
    rw [← Finset.mul_sum]
    have hu : frac N a ∈ Set.Icc αg (1/3) :=
      Set.Ico_subset_Icc_self (log_div_log_mem_Ico_of_mem_primeBin hn ha)
    have hp : (1 : ℝ) < a := by exact_mod_cast (mem_primeBin_iff.mp ha).1.one_lt
    apply mul_le_mul_of_nonneg_left _ (div_nonneg zero_le_one (sub_nonneg.mpr hp.le))
    have hi := (abs_le.mp (hB N 1 ∅ (frac N a) hu hb le_rfl (by omega) (by simp)).1).2
    have hr := ramp_integral _ hu
    unfold frac at hi hr ⊢
    linarith only [hi,hr]
  · unfold outerBand frac
    linarith only [h,outer_bound]

end
end OriginSieve
