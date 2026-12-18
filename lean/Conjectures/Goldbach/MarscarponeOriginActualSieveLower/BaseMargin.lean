import Conjectures.Goldbach.MarscarponeOriginActualSieveLower.BaseConstants

namespace OriginSieve
open Finset Filter MeasureTheory intervalIntegral
open BuchstabSwitching ChenCore BjsBridge ChenMertens SieveDirect
open scoped BigOperators Classical Topology
noncomputable section

def δ₀ : ℝ := 1/100000
def Fadj (t : ℝ) := u_F t / t
def normMark (t : ℝ) := (1/(26/5-t)) * ((gKernel false (αg*t)+δ₀)/2)

lemma mass_identity :
    (∫ t in (74/45 : ℝ)..(21/5), Fadj t) = u_f (26/5) - Real.log (74/45) := by
  have hi := u_f_integral_eq (s := 26/5) (a := 119/45) (by norm_num) (by norm_num)
  rw [u_f_eq_log_on_two_four (s := 119/45) (by norm_num) (by norm_num),
      show (119/45 : ℝ)-1 = 74/45 by norm_num] at hi
  have hj := intervalIntegral.integral_comp_sub_right (a := 119/45) (b := 26/5) Fadj 1
  rw [show (119/45 : ℝ)-1 = 74/45 by norm_num, show (26/5 : ℝ)-1 = 21/5 by norm_num] at hj
  exact hj.symm.trans hi.symm

lemma mark_identity :
    (∫ u in αg..(1/3 : ℝ), (1/u) * ((gKernel false (θg - u) + δ₀) / 2)) =
      ∫ t in (74/45 : ℝ)..(21/5), normMark t := by
  have h := intervalIntegral.inv_smul_integral_comp_sub_div (a := αg) (b := 1/3)
    normMark αg (26/5)
  rw [show (26/5 : ℝ)-(1/3)/αg = 74/45 by norm_num [αg],
      show (26/5 : ℝ)-αg/αg = 21/5 by norm_num [αg], smul_eq_mul,
      ← intervalIntegral.integral_const_mul] at h
  rw [← h]
  apply intervalIntegral.integral_congr
  intro u hu
  dsimp only [normMark]
  rw [show αg*(26/5-u/αg) = θg-u by unfold αg θg; ring,
    show (26/5 : ℝ)-(26/5-u/αg) = u/αg by ring]
  rw [one_div, one_div, inv_div]
  unfold αg
  ring

lemma normMark_le {t : ℝ} (h : t ∈ Set.Icc (74/45 : ℝ) (21/5)) :
    normMark t ≤ (2/θg) * (core t + 2 * Fadj t) + δ₀ := by
  have ht : 0 < t := by linarith [h.1]
  have hs : 1 ≤ 26/5-t := by linarith [h.2]
  have hk : 0 < αg := by norm_num [αg]
  have hq : (1/(26/5-t))*(δ₀/2) ≤ δ₀ := by
    have hh := mul_le_mul_of_nonneg_right (one_div_le_one_div_of_le zero_lt_one hs)
      (show 0 ≤ δ₀/2 by norm_num [δ₀])
    linarith [show 0 ≤ δ₀ by norm_num [δ₀]]
  apply le_trans _ (add_le_add le_rfl hq)
  apply le_of_eq
  unfold normMark gKernel core kernel Fadj
  simp only [Bool.false_eq_true, ↓reduceIte, mul_div_cancel_left₀ _ hk.ne']
  have hh : 26 - t*5 ≠ 0 := by linarith
  unfold αg θg
  rw [show (26/5 : ℝ)-t = (26-t*5)/5 by ring]
  field_simp [hh]
  ring

lemma margin_lower : 2509/1000 ≤ margin δ₀ := by
  have h0 : (74/45 : ℝ) ≤ 21/5 := by norm_num
  let S : Set ℝ := Set.Icc (74/45) (21/5)
  have hp (t : ℝ) (h : t ∈ S) : 0 < t := by linarith [h.1]
  have hc : ContinuousOn u_F S := u_F_continuousOn.mono fun t h => hp t h
  have h1 : IntervalIntegrable core volume (74/45) (21/5) :=
    (hc.mul kernel_cont).intervalIntegrable_of_Icc h0
  have h2 : IntervalIntegrable Fadj volume (74/45) (21/5) :=
    (hc.div continuousOn_id (fun t h => (hp t h).ne')).intervalIntegrable_of_Icc h0
  have h3 : IntervalIntegrable normMark volume (74/45) (21/5) := by
    refine ContinuousOn.intervalIntegrable_of_Icc h0 ?_
    have ha : ContinuousOn (fun t => gKernel false (αg*t)) S :=
      (gKernel_continuousOn_Ioi false).comp (continuousOn_const.mul continuousOn_id)
        (fun t ht => mul_pos (show 0 < αg by norm_num [αg]) (hp t ht))
    exact (continuousOn_const.div (continuousOn_const.sub continuousOn_id)
      (fun t ht => by change 26/5-t ≠ 0; linarith [ht.2])).mul
      ((ha.add continuousOn_const).div_const 2)
  have h4 : IntervalIntegrable (fun t => (2/θg)*(core t + 2*Fadj t) + δ₀) volume (74/45) (21/5) :=
    ((h1.add (h2.const_mul 2)).const_mul _).add intervalIntegrable_const
  have hi := intervalIntegral.integral_mono_on h0 h3 h4 (fun t ht => normMark_le ht)
  rw [intervalIntegral.integral_add ((h1.add (h2.const_mul 2)).const_mul _) intervalIntegrable_const,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_add h1 (h2.const_mul _),
      intervalIntegral.integral_const_mul, mass_identity, intervalIntegral.integral_const, smul_eq_mul] at hi
  unfold margin
  rw [mark_identity]
  have hg : gKernel true θg = 4*u_f (26/5)/θg := by norm_num [gKernel, θg, αg]
  rw [hg]
  unfold θg δ₀ at hi ⊢
  linarith only [hi,core_bound]

end
end OriginSieve
