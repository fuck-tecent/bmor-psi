import Conjectures.Goldbach.MarscarponeOriginActualSieveLower.Aggregate
import Conjectures.Goldbach.MarscarponeOriginActualSieveLower.BaseConditional
namespace OriginSieve
open Finset Filter MeasureTheory intervalIntegral
open BuchstabSwitching ChenCore BjsBridge ChenMertens SieveDirect
noncomputable section

lemma radius_noise {N T : ℕ} (hN : 2 ≤ N) (ht : 8 ≤ T)
    (hh : (N:ℝ)^(697/800:ℝ) ≤ 2*(T:ℝ)) :
    radius T * noise N * (N:ℝ)^(1/10000:ℝ) ≤ 2*T := by
  have h1 : (1:ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hp : (0:ℝ) < N := by positivity
  have ht' : (0:ℝ) < T := by positivity
  rw [mul_assoc]
  calc
    _ ≤ radius T * ((N:ℝ)^(697/800:ℝ))^(2871/5000:ℝ) := by
      apply mul_le_mul_of_nonneg_left _ (by unfold radius; positivity)
      unfold noise
      rw [← Real.rpow_add hp,← Real.rpow_mul hp.le]
      exact Real.rpow_le_rpow_of_exponent_le h1 (by norm_num)
    _ ≤ radius T * (2*(T:ℝ))^(2871/5000:ℝ) := by
      apply mul_le_mul_of_nonneg_left _ (by unfold radius; positivity)
      exact Real.rpow_le_rpow (by positivity) hh (by norm_num)
    _ ≤ radius T * (2 * (T:ℝ)^(2871/5000:ℝ)) := by
      rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) ht'.le]
      have h : (2:ℝ)^(2871/5000:ℝ) ≤ 2 := by
        simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
          (by norm_num : (2871/5000:ℝ) ≤ 1)
      unfold radius
      gcongr
    _ = _ := by
      unfold radius
      rw [mul_left_comm,← Real.rpow_add ht']
      norm_num

lemma defect_small {L V t : ℝ} (hl : 1 ≤ L) (hv : 0 < V) (ht : V ≤ t)
    (hb : L^4 ≤ (1/(10000000 * Real.exp 1)) * V) :
    2*L*(2*t/V + 2) * (Real.exp 1 * (1+L)) * L^2 ≤ t/100000 := by
  have ht0 := hv.trans_le ht
  have hh : 2*t/V + 2 ≤ 4*t/V := by
    field_simp
    linarith
  have hl0 : 0 < L := by linarith
  calc
    _ ≤ 2*L*(4*t/V) * (Real.exp 1 * (2*L)) * L^2 := by gcongr; linarith
    _ = 16*t*Real.exp 1/V * L^4 := by ring
    _ ≤ 16*t*Real.exp 1/V * (1/(10000000 * Real.exp 1) * V) := by gcongr
    _ ≤ _ := by field_simp; linarith

lemma distribution_of_twists (hh : Twists) : Distribution := by
  obtain ⟨B,_,hb⟩ := exists_nat_log_pow_le_rpow (c := 1/1000000) (α := 1/10000)
    (by norm_num) (by norm_num) 2
  obtain ⟨C,_,hc⟩ := exists_nat_log_pow_le_rpow (c := 1/(10000000*Real.exp 1)) (α := αg)
    (by positivity) (by norm_num [αg]) 4
  have ha := aggregate hh
  unfold Uniform at ha
  unfold Distribution Uniform
  have lg := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [ha,growth 20,cutoff_large,eventually_ge_atTop B,eventually_ge_atTop C,
    lg.eventually_ge_atTop 1,eventually_ge_atTop 2] with N h hg hl hB hC hlog hN
  intro he T ht hn hT
  change 1 ≤ Real.log N at hlog
  have hl0 : 0 < Real.log N := by linarith
  have h1 : (1:ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hv : (N:ℝ)^αg ≤ T := by
    apply le_trans (Real.rpow_le_rpow_of_exponent_le h1 (by norm_num [αg] : αg ≤ 1/2))
    linarith
  have hd := defect_small hlog (by positivity) hv (hc N hC)
  have hnz : radius T * noise N * Real.log N ^ 2 ≤ (T:ℝ)/100000 := by
    have hmul := mul_le_mul_of_nonneg_left (hb N hB)
      (by unfold radius noise; positivity : 0 ≤ radius T * noise N)
    linarith only [hmul,radius_noise hN ht hT,Nat.cast_nonneg (α := ℝ) T]
  refine (h he T ht hn hT).trans ?_
  refine le_trans ?_ (div_le_div_of_nonneg_right (U_lb (hg T ⟨hn,hT⟩) hn) (by norm_num : (0:ℝ) ≤ 5000))
  unfold defect
  rw [le_div_iff₀ (by norm_num : (0:ℝ) < 5000),le_div_iff₀ (by positivity)]
  linarith only [hd,hnz,Nat.cast_nonneg (α := ℝ) T]

theorem switch_final (hm : MassBound) (hh : Twists) : SwitchBound := by
  have h := switched_of_distribution hm (distribution_of_twists hh)
  unfold Switched Uniform at h
  unfold SwitchBound
  filter_upwards [h,growth 20] with N h hg
  intro he T ht
  have hu := U_lb (hg T ht) ht.1
  have hp : 0 ≤ U N T := le_trans (by positivity) hu
  unfold tripleCount
  linarith only [h he T (by have := hg T ht; omega) ht.1 ht.2,hp]
end
end OriginSieve
