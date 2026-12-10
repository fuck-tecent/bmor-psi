import Conjectures.Goldbach.KcTargetThm113Powers.SharpAssemble

namespace GoldbachAppendixC
open Classical Finset Filter ChowlaRMC ChowlaRUON
noncomputable section

theorem seven_raw_rows_budget : ∀ᶠ L : ℝ in atTop, ∀ (P : KcThm26.CM.MomentParams),
    SevenModelData L P →
    let m := P.k*(2*P.R)
    (180:ℝ)^P.k*P.rawSaving m ≤ L^(-(4:ℝ)) ∧
    (60:ℝ)^P.k*(((m:ℝ)+1)^P.k*(3^P.k*((10:ℝ)^14*30^P.k*(Real.exp (-P.firstScale)+(P.Y:ℝ)^(-(1:ℝ)/5))))) ≤ L^(-(10:ℝ)) ∧
    (180:ℝ)^P.k*max 33 (P.rawSaving m) ≤ L^(2:ℝ) := by
  let K : ℝ := 60^7*128*(3^7*(10^14*30^7*2))
  filter_upwards [eventually_ge_atTop K,eventually_ge_atTop (35*(180:ℝ)^7),
    eventually_ge_atTop (12800:ℝ)] with L hK hA hl
  intro P D m
  have hp : 0<L := by linarith
  have h1 : 1≤L := by linarith
  have h4 : 4≤L := by linarith
  have hm : (m:ℝ)≤L := D.memory
  have hm7 : ((m:ℝ)+1)^P.k ≤ 128*L^(7:ℝ) := by
    rw [D.marks]
    calc _ ≤ (2*L)^7 := pow_le_pow_left₀ (by positivity) (by linarith) 7
         _ = _ := by rw [mul_pow]; norm_num
  have hslot : L^(343/50:ℝ) ≤ (P.slotNumber:ℝ) := by
    rw [KcThm26.CM.MomentParams.slotNumber,D.marks,Nat.cast_pow,Nat.cast_add,Nat.cast_one]
    calc _ = (L^(49/50:ℝ))^7 := by rw [←Real.rpow_natCast (L^(49/50:ℝ)),←Real.rpow_mul hp.le]; norm_num
         _ ≤ _ := pow_le_pow_left₀ (by positivity) D.jLow 7
  have hms : (m:ℝ)/(P.slotNumber:ℝ) ≤ L^(-(5:ℝ)) := by
    calc _ ≤ L/L^(343/50:ℝ) := div_le_div₀ hp.le hm (by positivity) hslot
         _ = L^(1-343/50:ℝ) := by rw [Real.rpow_sub hp, Real.rpow_one]
         _ ≤ _ := Real.rpow_le_rpow_of_exponent_le h1 (by norm_num)
  have hexp : Real.exp (-P.firstScale/4) ≤ L^(-(700:ℝ)) := by
    rw [Real.rpow_def_of_pos hp]; exact Real.exp_le_exp.mpr (by linarith only [D.firstLower])
  have htail : 100*((m:ℝ)+1)^P.k*Real.exp (-P.firstScale/4) ≤ L^(-(5:ℝ)) := by
    calc _ ≤ 100*(128*L^(7:ℝ))*L^(-(700:ℝ)) := mul_le_mul (mul_le_mul_of_nonneg_left hm7 (by norm_num))
          hexp (Real.exp_pos _).le (by positivity)
         _ = 12800*(L^(7:ℝ)*L^(-(700:ℝ))) := by ring
         _ ≤ L*(L^(7:ℝ)*L^(-(700:ℝ))) := mul_le_mul_of_nonneg_right hl (by positivity)
         _ ≤ _ := by
           conv_lhs => lhs; rw [←Real.rpow_one L]
           rw [←Real.rpow_add hp,←Real.rpow_add hp]; exact Real.rpow_le_rpow_of_exponent_le h1 (by norm_num)
  have hsave : P.rawSaving m ≤ 2*L^(-(5:ℝ)) := by
    unfold KcThm26.CM.MomentParams.rawSaving; linarith only [hms,htail]
  have hneg : L^(-(5:ℝ))≤1 := Real.rpow_le_one_of_one_le_of_nonpos h1 (by norm_num)
  have hy : L^(2799:ℝ) ≤ (P.Y:ℝ) := by
    have hh := calc 4*L^(2799:ℝ) ≤ L*L^(2799:ℝ) := mul_le_mul_of_nonneg_right h4 (by positivity)
                    _ = L^(2800:ℝ) := by
                      conv_lhs => lhs; rw [←Real.rpow_one L]
                      rw [←Real.rpow_add hp]; norm_num
    linarith only [hh,D.yLower]
  have hry : (P.Y:ℝ)^(-(1:ℝ)/5) ≤ L^(-(550:ℝ)) := by
    calc _ ≤ (L^(2799:ℝ))^(-(1:ℝ)/5) := Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hp _) hy (by norm_num)
         _ ≤ _ := by rw [←Real.rpow_mul hp.le]; exact Real.rpow_le_rpow_of_exponent_le h1 (by norm_num)
  have hre : Real.exp (-P.firstScale) ≤ L^(-(550:ℝ)) := by
    have hs : Real.exp (-P.firstScale) ≤ L^(-2800:ℝ) := by
      rw [Real.rpow_def_of_pos hp]; exact Real.exp_le_exp.mpr (by linarith only [D.firstLower])
    exact hs.trans (Real.rpow_le_rpow_of_exponent_le h1 (by norm_num))
  refine ⟨?_,?_,?_⟩
  · rw [D.marks]
    calc _ ≤ 180^7*(2*L^(-(5:ℝ))) := mul_le_mul_of_nonneg_left hsave (by positivity)
         _ = (2*180^7)*L^(-(5:ℝ)) := by ring
         _ ≤ L*L^(-(5:ℝ)) := mul_le_mul_of_nonneg_right (by linarith only [hA]) (by positivity)
         _ = _ := by
           conv_lhs => lhs; rw [←Real.rpow_one L]
           rw [←Real.rpow_add hp]; norm_num
  · have hs : Real.exp (-P.firstScale)+(P.Y:ℝ)^(-(1:ℝ)/5) ≤ 2*L^(-(550:ℝ)) := by linarith only [hry,hre]
    rw [D.marks] at hm7 ⊢
    calc _ ≤ 60^7*((128*L^(7:ℝ))*(3^7*(10^14*30^7*(2*L^(-(550:ℝ)))))) := by gcongr
         _ = K*(L^(7:ℝ)*L^(-(550:ℝ))) := by dsimp [K]; ring
         _ ≤ L*(L^(7:ℝ)*L^(-(550:ℝ))) := mul_le_mul_of_nonneg_right hK (by positivity)
         _ ≤ _ := by
           conv_lhs => lhs; rw [←Real.rpow_one L]
           rw [←Real.rpow_add hp,←Real.rpow_add hp]; exact Real.rpow_le_rpow_of_exponent_le h1 (by norm_num)
  · rw [D.marks]
    have hr : P.rawSaving m ≤ 33 := by linarith only [hsave,hneg]
    rw [max_eq_left hr]
    calc (180:ℝ)^7*33 ≤ L := by linarith only [hA]
         _ ≤ _ := by rw [Real.rpow_two]; nlinarith

theorem seven_raw_schur_absorb {L A M U D C : ℝ} (hL : 1≤L)
    (hA : A≤L^(-(4:ℝ))) (hM : M≤L^(-(10:ℝ))) (hU : U≤L^(2:ℝ))
    (hD : D≤4^7*C*L^(-(343/100):ℝ)) :
    A+2*(Real.sqrt M*Real.sqrt U)+2*D ≤ (3+2*4^7*C)*L^(-(343/100):ℝ) := by
  have hp := zero_lt_one.trans_le hL
  have hr : Real.sqrt M*Real.sqrt U ≤ L^(-(4:ℝ)) := by
    calc _ ≤ Real.sqrt (L^(-(10:ℝ)))*Real.sqrt (L^(2:ℝ)) :=
          mul_le_mul (Real.sqrt_le_sqrt hM) (Real.sqrt_le_sqrt hU) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
         _ = _ := by
           rw [Real.sqrt_eq_rpow,Real.sqrt_eq_rpow,←Real.rpow_mul hp.le,←Real.rpow_mul hp.le,←Real.rpow_add hp]
           norm_num
  have hz := Real.rpow_le_rpow_of_exponent_le hL (by norm_num : (-(4:ℝ)) ≤ -(343/100:ℝ))
  linarith only [hA,hr,hD,hz]

end
end GoldbachAppendixC
