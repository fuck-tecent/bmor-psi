import Conjectures.Goldbach.KawadaWooley2001WaringGoldbachFourthAndFifthPowers.QuinticMinorMean
import Conjectures.Goldbach.KawadaWooley2001WaringGoldbachFourthAndFifthPowers.QuinticIntegratedScale

namespace KawadaWooley.QuinticPruning
open Finset Filter KawadaQuinticIntegral KawadaQuinticMajor KawadaQuinticTail KawadaQuinticRows
noncomputable section

private theorem mass_split (P : ℝ) :
    realMass P = P*(∏ i : Fin 9,rangeSize P (min (i.val+2) 9)) := by
  have he : rangeSize P 1 = P := by norm_num [rangeSize,rangeExponent]
  simp only [realMass,Fin.prod_univ_succ,Fin.val_zero,Fin.val_succ]
  norm_num
  rw [he]
  ring

/-- Comparison (6.32) in the normalization of the sieve singular integral. -/
theorem mass_main_scale {P : ℝ} (hP : 32≤P) :
    (realMass P)^2 ≤ mainScale P * (P^4*(Real.log P)^21) := by
  have hp : 1 < P := by linarith
  have h0 := zero_lt_one.trans hp
  have hl := Real.log_pos hp
  let T := ∏ i : Fin 18, Real.log (shortScale P i)
  have ht (i : Fin 18) : 0 < Real.log (shortScale P i) := Real.log_pos (scales_gt hp i.succ.succ)
  have hT : T ≤ (Real.log P)^18 := by
    have ha := prod_le_prod₀ (fun (i : Fin 18) (_ : i∈univ) => (ht i).le)
      (fun (i : Fin 18) (_ : i∈univ) => Real.log_le_log (zero_lt_one.trans (scales_gt hp i.succ.succ))
        (sieve_scale_bounds hP i.succ.succ).2)
    simpa only [T,prod_const,card_univ,Fintype.card_fin] using ha
  have hs : shortMass P*T = ∏ i : Fin 18, shortScale P i := by
    unfold shortMass T
    rw [←prod_mul_distrib]
    exact prod_congr rfl (fun i _ => div_mul_cancel₀ _ (ht i).ne')
  have hm : (realMass P)^2 = P^2 * (shortMass P*T) := by
    rw [hs,short_prod (fun x => x),mass_split,mul_pow]
  have hmass : 0 ≤ shortMass P := prod_nonneg (fun i _ =>
    div_nonneg (zero_lt_one.trans (scales_gt hp i.succ.succ)).le (ht i).le)
  calc _ = P^2*(shortMass P*T) := hm
       _ ≤ P^2*(shortMass P*(Real.log P)^18) := mul_le_mul_of_nonneg_left
             (mul_le_mul_of_nonneg_left hT hmass) (sq_nonneg _)
       _ = _ := by unfold mainScale; field_simp <;> ring

set_option maxRecDepth 32768 in
/-- The first contribution (6.33) remains negligible for every loss
strictly below the actual excess Λ−5+c of these nine scales. -/
theorem first_mean_budget {e : ℝ} (he : 5-183/10000+e < massExponent) :
    ∀ᶠ P : ℝ in atTop, P^(1-183/10000+e)*realMass P ≤ mainScale P/(Real.log P)^100 := by
  let d := massExponent-(5-183/10000+e)
  have hd : 0<d := sub_pos.mpr he
  have hlog := (isLittleO_log_rpow_rpow_atTop 121 hd).bound (c:=1) (by norm_num)
  filter_upwards [hlog,eventually_ge_atTop (32:ℝ)] with P h hP
  have hp : 1<P := by linarith
  have h0 := zero_lt_one.trans hp
  have hl := Real.log_pos hp
  have hpow : (Real.log P)^121 ≤ P^d := by
    have h' : (Real.log P)^(121:ℝ) ≤ P^d := by
      simpa only [Real.norm_eq_abs,abs_of_nonneg (Real.rpow_nonneg hl.le _),
        abs_of_nonneg (Real.rpow_nonneg h0.le _),one_mul] using h
    simpa only [show (121:ℝ)=((121:ℕ):ℝ) by norm_num,Real.rpow_natCast] using h'
  let E := 1-183/10000+e
  have hEq : P^E*P^4*P^d=realMass P := by
    rw [mass_eq_rpow h0,←Real.rpow_natCast P 4,←Real.rpow_add h0,←Real.rpow_add h0]
    congr 1
    dsimp [d,E]
    norm_num
    ring
  have hM : 0 < realMass P := (mass_eq_rpow h0) ▸ Real.rpow_pos_of_pos h0 _
  have hz : P^E*P^4*(Real.log P)^121 ≤ realMass P :=
    (mul_le_mul_of_nonneg_left hpow (mul_nonneg (Real.rpow_nonneg h0.le _) (pow_nonneg h0.le _))).trans_eq hEq
  apply (le_div_iff₀ (pow_pos hl 100)).mpr
  apply (le_of_mul_le_mul_right _ (show 0<P^4*(Real.log P)^21 by positivity))
  have hb := (mul_le_mul_of_nonneg_right hz hM.le).trans (by simpa only [sq] using mass_main_scale hP)
  change P^E*realMass P*(Real.log P)^100*(P^4*(Real.log P)^21) ≤ _
  convert hb using 1 <;> ring

set_option maxRecDepth 32768 in
/-- The second contribution (6.35) retains more than the requested hundred inverse logarithms. -/
theorem second_mean_budget {P : ℝ} (hP : 32≤P) (hl : 1≤Real.log P) :
    P/(Real.log P)^195*((Real.log P)^2/P^5*(realMass P)^2) ≤ mainScale P/(Real.log P)^100 := by
  have hp : 0<P := by linarith
  have hL := zero_lt_one.trans_le hl
  have hM := (main_pos (by linarith : 1<P)).le
  have hbig : (Real.log P)^123 ≤ (Real.log P)^195 := pow_le_pow_right₀ hl (by decide)
  apply (le_div_iff₀ (pow_pos hL 100)).mpr
  calc _ = ((realMass P)^2/(P^4*(Real.log P)^21))*((Real.log P)^123/(Real.log P)^195) := by field_simp <;> ring
       _ ≤ mainScale P*1 := mul_le_mul ((div_le_iff₀ (by positivity)).mpr (mass_main_scale hP))
              ((div_le_one (pow_pos hL 195)).mpr hbig) (by positivity) hM
       _ = _ := mul_one _

end
end KawadaWooley.QuinticPruning
