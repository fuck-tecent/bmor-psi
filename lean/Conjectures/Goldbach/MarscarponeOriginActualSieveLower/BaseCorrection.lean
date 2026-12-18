import Conjectures.Goldbach.MarscarponeOriginActualSieveLower.BaseEnvelope

namespace OriginSieve
open Finset Filter MeasureTheory intervalIntegral
open BuchstabSwitching ChenCore BjsBridge ChenMertens SieveDirect
open scoped BigOperators Classical Topology
noncomputable section

def kernel (t : ℝ) := 1/(26/5-t) - 1/t
def core (t : ℝ) := u_F t * kernel t
def ant (t : ℝ) := -Real.log (26/5-t) - Real.log t
def adj (t : ℝ) := -t - 121/210 * Real.log (26/5-t) +
  9/2 * Real.log t - 32/21 * Real.log (t-1)

lemma ant_deriv {t : ℝ} (h : t ∈ Set.Icc (74/45 : ℝ) (21/5)) :
    HasDerivAt ant (kernel t) t := by
  have ht : 0 < t := by linarith [h.1]
  have hu : 0 < 26/5-t := by linarith [h.2]
  have hd := ((hasDerivAt_id' t).const_sub (26/5)).log hu.ne'
  convert! hd.neg.sub (Real.hasDerivAt_log ht.ne') using 1
  unfold kernel
  ring

lemma adj_deriv {t : ℝ} (h : t ∈ Set.Icc (3 : ℝ) (21/5)) :
    HasDerivAt adj ((env t - 1) * kernel t) t := by
  have ht : 0 < t := by linarith [h.1]
  have hv : 0 < t-1 := by linarith [h.1]
  have hu : 0 < 26/5-t := by linarith [h.2]
  have hd := ((hasDerivAt_id' t).const_sub (26/5)).log hu.ne'
  have hb := ((hasDerivAt_id' t).sub_const 1).log hv.ne'
  convert! (((hasDerivAt_id' t).neg.sub (hd.const_mul (121/210))).add
    ((Real.hasDerivAt_log ht.ne').const_mul (9/2))).sub (hb.const_mul (32/21)) using 1
  unfold env kernel
  have hne : 26 - t * 5 ≠ 0 := by linarith
  field_simp [hne]
  ring

lemma kernel_cont : ContinuousOn kernel (Set.Icc (74/45) (21/5)) := by
  exact (continuousOn_const.div (continuousOn_const.sub continuousOn_id)
    (fun t h => by change 26/5-t ≠ 0; linarith [h.2])).sub (continuousOn_const.div continuousOn_id
      (fun t h => by change t ≠ 0; linarith [h.1]))

lemma upper_core :
    (∫ t in (74/45 : ℝ)..(21/5), core t) ≤
      ant (21/5) - ant (74/45) + (adj (21/5) - adj 3) := by
  have h0 : (74/45 : ℝ) ≤ 3 := by norm_num
  have h1 : (3 : ℝ) ≤ 21/5 := by norm_num
  have hc : ContinuousOn core (Set.Icc (74/45) (21/5)) :=
    (u_F_continuousOn.mono (fun t h => by simp; linarith [h.1])).mul kernel_cont
  have ha := hc.mono (Set.Icc_subset_Icc le_rfl h1)
  have hb := hc.mono (Set.Icc_subset_Icc h0 le_rfl)
  have he : ContinuousOn env (Set.Icc 3 (21/5)) :=
    continuousOn_const.add (((continuousOn_id.sub continuousOn_const).pow 2).div
      (continuousOn_const.mul (continuousOn_id.sub continuousOn_const))
      (fun t h => by change 2*(t-1) ≠ 0; linarith [h.1]))
  have hd := he.mul (kernel_cont.mono (Set.Icc_subset_Icc h0 le_rfl))
  have hl : (∫ t in (74/45 : ℝ)..3, core t) = ant 3 - ant (74/45) := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt _ (ha.intervalIntegrable_of_Icc h0)
    intro t ht
    rw [Set.uIcc_of_le h0] at ht
    unfold core
    rw [u_F_on_zero_three (by linarith [ht.1]) ht.2, one_mul]
    exact ant_deriv ⟨ht.1,ht.2.trans h1⟩
  have hr : (∫ t in (3 : ℝ)..(21/5), env t * kernel t) =
      (ant (21/5) + adj (21/5)) - (ant 3 + adj 3) := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun t => ant t + adj t) ?_ (hd.intervalIntegrable_of_Icc h1)
    intro t ht
    rw [Set.uIcc_of_le h1] at ht
    convert! (ant_deriv ⟨h0.trans ht.1,ht.2⟩).add (adj_deriv ht) using 1
    ring
  have hle := intervalIntegral.integral_mono_on (μ := volume) h1
    (hb.intervalIntegrable_of_Icc h1) (hd.intervalIntegrable_of_Icc h1) (by
      intro t ht
      apply mul_le_mul_of_nonneg_right (Fbound ht.1 ht.2)
      exact sub_nonneg.mpr (one_div_le_one_div_of_le (by linarith [ht.2]) (by linarith [ht.1])))
  rw [← intervalIntegral.integral_add_adjacent_intervals (ha.intervalIntegrable_of_Icc h0)
    (hb.intervalIntegrable_of_Icc h1)]
  simp only [Pi.mul_apply] at hle
  linarith only [hle,hl,hr]

end
end OriginSieve
