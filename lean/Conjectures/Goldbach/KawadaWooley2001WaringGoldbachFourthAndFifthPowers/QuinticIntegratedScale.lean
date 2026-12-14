import Conjectures.Goldbach.KawadaWooley2001WaringGoldbachFourthAndFifthPowers.QuinticMajorAssembly

namespace KawadaQuinticRows
open Finset Filter MeasureTheory KawadaQuinticIntegral KawadaQuinticTail
open KawadaQuinticInversion KawadaQuinticMajor
open AnalyticNumberTheory.AdditiveNumberTheory
noncomputable section

theorem main_pos {P : ℝ} (hP : 1 < P) : 0 < mainScale P := by
  have hmass : 0 < shortMass P := prod_pos (fun i _ => div_pos (zero_lt_one.trans (scales_gt hP i.succ.succ))
    (Real.log_pos (scales_gt hP i.succ.succ)))
  have hp := zero_lt_one.trans hP
  have hl := Real.log_pos hP
  exact div_pos hmass (by positivity)

/-- Converts the error for 21 factors from the unweighted product of interval
sizes into the sieve scale, retaining one inverse logarithm. -/
theorem integrated_scale {P L D : ℝ} (hP : 32 ≤ P) (hlog : 1 ≤ Real.log P)
    (hL : 0 < L) (hbig : (Real.log P)^22 ≤ L^2) (hD : 0 ≤ D) :
    (42*3^21)*(D/L^5)*L^3/P^5*(P*∏ i : Fin 20, scales P i) ≤
      (42*3^21)*D*mainScale P/Real.log P := by
  let T := ∏ j : Fin 18, Real.log (shortScale P j)
  have hp : 1 < P := by linarith
  have hp0 := zero_lt_one.trans hp
  have hl := Real.log_pos hp
  have ht (j : Fin 18) : 0 < Real.log (shortScale P j) := Real.log_pos (scales_gt hp j.succ.succ)
  have hprod : (∏ i : Fin 20, scales P i)= P^2*(shortMass P*T) := by
    rw [Fin.prod_univ_succ,Fin.prod_univ_succ (f := fun i : Fin 19 => scales P i.succ)]
    obtain ⟨h0,h1⟩ := first_scales P
    rw [h0,show (0 : Fin 19).succ=(1:Fin 20) by decide,h1]
    have hz : shortMass P*T = ∏ i : Fin 18, shortScale P i := by
      unfold shortMass T
      rw [←prod_mul_distrib]
      exact prod_congr rfl (fun i _ => div_mul_cancel₀ _ (ht i).ne')
    rw [hz]
    unfold shortScale
    ring
  have hT : T ≤ (Real.log P)^18 := by
    have ha := prod_le_prod₀ (fun (i : Fin 18) (_ : i∈univ) => (ht i).le)
      (fun (i : Fin 18) (_ : i∈univ) => Real.log_le_log (zero_lt_one.trans (scales_gt hp i.succ.succ))
        (sieve_scale_bounds hP i.succ.succ).2)
    simpa only [T,prod_const,card_univ,Fintype.card_fin] using ha
  have hrel : T*(Real.log P)^4/L^2 ≤ 1 := (div_le_one (pow_pos hL _)).mpr
    ((mul_le_mul_of_nonneg_right hT (pow_nonneg hl.le _)).trans (by simpa only [←pow_add] using hbig))
  let K := (42*3^21)*D*mainScale P/Real.log P
  have hK : 0 ≤ K := div_nonneg (mul_nonneg (mul_nonneg (by positivity) hD) (main_pos hp).le) hl.le
  rw [hprod]
  calc _ = K*(T*(Real.log P)^4/L^2) := by
         dsimp only [K,mainScale]
         field_simp
       _ ≤ K := mul_le_of_le_one_right hK hrel

theorem series_bound :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ L : ℝ, ∀ n : ℕ, ‖seriesCut L n‖ ≤ B := by
  obtain ⟨f,hf,h⟩ := KawadaGauss.PowerCase.quintic.singularSeries_majorant
  have hp (q : ℕ) : 0 ≤ f q := (norm_nonneg _).trans (h q 0)
  refine ⟨∑' q, f q,tsum_nonneg hp,?_⟩
  intro L n
  exact (norm_sum_le _ _).trans ((sum_le_sum (fun q (_ : q∈majorArcDenoms L) => h q n)).trans
    (hf.sum_le_tsum _ (fun q _ => hp q)))

theorem arcs_separated_exp (k : ℕ) :
    ∀ᶠ P : ℝ in atTop, 2*((Real.log P)^k)^2 < P^5/((Real.log P)^k) := by
  filter_upwards [KawadaWooley.eventual_log_power_le_sqrt (k*3),eventually_ge_atTop (4:ℝ)]
    with P h hp
  have hp1 : 1 < P := by linarith
  have hl := Real.log_pos hp1
  let L := (Real.log P)^k
  have hL : 0 < L := pow_pos hl k
  change 2*L^2 < P^5/L
  apply (lt_div_iff₀ hL).mpr
  have h3 : L^3 ≤ Real.sqrt P := by simpa only [L,←pow_mul] using h
  have hc : Real.sqrt P ≤ P := (Real.sqrt_le_iff).mpr ⟨by linarith,by nlinarith⟩
  have hh : 2*P < P^5 := by
    have h' := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤4) hp 4
    nlinarith only [mul_lt_mul_of_pos_right (show (2:ℝ)<P^4 by linarith) (zero_lt_one.trans hp1)]
  nlinarith only [h3.trans hc,hh]

theorem arcs_separated :
    ∀ᶠ P : ℝ in atTop, 2*((Real.log P)^10000)^2 < P^5/((Real.log P)^10000) :=
  arcs_separated_exp 10000

end
end KawadaQuinticRows
