import Conjectures.Goldbach.KcTargetThm113Powers.SharpOuter
import Conjectures.Goldbach.KcTargetThm113Powers.PureGram

namespace GoldbachAppendixC
open Classical Finset Filter ChowlaRUON ChowlaRMC KcThm26
open KcThm26.CM (VV)
noncomputable section
local instance (P : KcThm26.CM.MomentParams) (q : P.primes) : Fact q.val.Prime := P.primeFact q

set_option maxHeartbeats 2400000 in
/-- The off-diagonal major-arc kernel at the actual seven-mark parameters. -/
theorem seven_off_major : ∀ᶠ L : ℝ in atTop, ∀ (P : KcThm26.CM.MomentParams),
    SevenModelData L P →
    weightedBound P.weight (restrictKernel (sharpSource P) (P.offMatrix (majorKernel P.ψ P.level P.Y) (P.k*(2*P.R))))
      (L^(-(4:ℝ))/3) := by
  filter_upwards [eventually_ge_atTop (16*10^13*(180:ℝ)^7),eventually_ge_atTop (6:ℝ)] with L hC hL
  intro P D
  let m := P.k*(2*P.R)
  let c := 1+3*(869/200:ℝ)+2*7
  have hL1 : 1≤L := by linarith
  have hLp : 0<L := by linarith
  have hP : 1 ≤ P.level := by
    change 1 ≤ (LL P.H)^P.A
    rw [←D.logEq,D.arc]; exact Real.one_le_rpow hL1 (by norm_num)
  have he : 2*Real.exp (-P.firstScale) ≤ L^(-2*4-2*c-5) := by
    calc _ ≤ L*L^(-2800:ℝ) := by
           apply mul_le_mul (by linarith) _ (Real.exp_pos _).le hLp.le
           rw [Real.rpow_def_of_pos hLp]
           exact Real.exp_le_exp.mpr (by linarith only [D.firstLower])
         _ = L^(1+(-2800):ℝ) := by rw [Real.rpow_add hLp,Real.rpow_one]
         _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num [c])
  have hy : L^(5*(2*4+2*c+5)) ≤ (P.Y:ℝ) := by
    calc _ ≤ L^(2799:ℝ) := Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num [c])
         _ ≤ _ := by
           have h := calc 4*L^(2799:ℝ) ≤ L*L^(2799:ℝ) := by gcongr; linarith
                          _ = L^(2800:ℝ) := by
                            conv_lhs => lhs; rw [←Real.rpow_one L]
                            rw [←Real.rpow_add hLp]; norm_num
           linarith only [h,D.yLower]
  have hs := P.numeric_major 4 c D.hFour (by rw [←D.logEq]; linarith)
    (by rw [D.arc,D.marks]; norm_num [c]) (by rw [←D.logEq,D.marks]; exact hC) m
    (D.logEq ▸ D.memory) (D.logEq ▸ he) (D.logEq ▸ hy)
  let Q := 16*10^13*(180:ℝ)^P.k*P.level^3*((m:ℝ)+1)^P.k
  have hQ : 0≤Q := by have hh : 0≤P.level := zero_le_one.trans hP; dsimp [Q]; positivity
  have hMs : 0≤P.majorSaving := by unfold KcThm26.CM.MomentParams.majorSaving; positivity
  obtain ⟨_,_,hη⟩ := isBump_bump0
  obtain ⟨_,_,_,heven,hψ⟩ := isCutoff_cutoff0
  have heven' : ∀ t,P.ψ (-t)=P.ψ t := D.cutoff ▸ heven
  have hη' : ∀ t,0≤P.η t ∧ P.η t≤1 := D.window ▸ hη
  have hψ' : ∀ t,0≤P.ψ t ∧ P.ψ t≤1 := D.cutoff ▸ hψ
  have hmaj := P.off_schur (major_symmetry heven' P.level P.Y) m D.hFour (R:=Q*P.majorSaving) (C:=Q)
    (mul_nonneg hQ hMs) hQ
    (fun x => P.major_rows m x D.hFour D.scales hη' hψ' D.yCap hP D.primeMass Finset.Nonempty _ hMs
      (Or.inr ⟨fun _ h => h,le_rfl⟩)) (fun x => by
      have hall := P.major_rows m x D.hFour D.scales hη' hψ' D.yCap hP D.primeMass
        (fun _ => True) 1 zero_le_one (Or.inl le_rfl)
      rw [mul_one] at hall
      apply le_trans _ hall
      apply sum_le_sum
      intro y _
      split
      · exact le_rfl
      · rename_i hf; exact (hf trivial).elim)
  rw [←D.logEq] at hs
  exact restrict_weightedBound _ _ P.weight_nonneg _ (by positivity) (P.weighted_bound_mono _ hmaj
    (schur_absorb hL (mul_nonneg hQ hMs) hQ hs.1 hs.2))

set_option maxHeartbeats 2400000 in
def SevenRawBound : Prop := ∃ C : ℝ, 0≤C ∧ ∀ᶠ L : ℝ in atTop, ∀ (P : KcThm26.CM.MomentParams),
    SevenModelData L P → weightedBound P.weight (restrictKernel (sharpSource P)
      (P.offMatrix (rawKernel P.ψ P.Y) (P.k*(2*P.R)))) (C*L^(-(343/100):ℝ))

set_option maxHeartbeats 2400000 in
/-- Reassemble the original restricted matrix and absorb all constants in
the gap between the exponents 3.43 and 3.345. -/
theorem seven_kernel_of_raw (hraw : SevenRawBound) : SevenKernelBound := by
  obtain ⟨C,hC,hr⟩ := hraw
  obtain ⟨_,_,hη⟩ := isBump_bump0
  obtain ⟨hψ,_,hψ₀,_,_⟩ := isCutoff_cutoff0
  obtain ⟨U,hU,hu⟩ := sharp_unlinked_seven bump0 cutoff0 hη hψ hψ₀
  filter_upwards [hr,seven_off_major,eventually_ge_atTop (2:ℝ),
    (tendsto_rpow_atTop (by norm_num : 0<(17/200:ℝ))).eventually_ge_atTop (U+C+1)] with L hraw hmajor hL hlarge
  intro P D
  let m := P.k*(2*P.R)
  have hp : 0<L := by linarith
  have h1 : 1≤L := by linarith
  have hdiag := hu P D.window D.cutoff D.marks D.arc D.hFour D.scales D.primeMass
    (D.logEq ▸ hL) (D.logEq ▸ D.yLower) (D.logEq ▸ D.logY) m
  rw [←D.logEq] at hdiag
  have hs := bound_sum (bound_sum hdiag (hraw P D)) (bound_neg (hmajor P D))
  have hmat : restrictKernel (sharpSource P) (P.matrix m) = fun x y =>
      restrictKernel (sharpSource P) (P.diagMatrix m) x y +
      restrictKernel (sharpSource P) (P.offMatrix (rawKernel P.ψ P.Y) m) x y +
        -restrictKernel (sharpSource P) (P.offMatrix (majorKernel P.ψ P.level P.Y) m) x y := by
    funext x y
    by_cases h : sharpSource P x ∧ sharpSource P y
    · simp only [restrictKernel,ite_eq_left h]
      by_cases hxy : x.2=y.2
      · simp [KcThm26.CM.MomentParams.diagMatrix,KcThm26.CM.MomentParams.offMatrix,hxy]
      · simpa only [KcThm26.CM.MomentParams.diagMatrix,KcThm26.CM.MomentParams.offMatrix,
          ite_eq_right hxy,zero_add,sub_eq_add_neg] using P.matrix_as_split m x y
    · simp [restrictKernel,h]
  change weightedBound _ (restrictKernel _ (P.matrix m)) _
  rw [hmat]
  apply P.weighted_bound_mono _ hs
  have h1' := Real.rpow_le_rpow_of_exponent_le h1 (by norm_num : (-(769/200):ℝ) ≤ -(343/100:ℝ))
  have h2' := Real.rpow_le_rpow_of_exponent_le h1 (by norm_num : (-(4:ℝ)) ≤ -(343/100:ℝ))
  calc U*L^(-(769/200):ℝ)+C*L^(-(343/100):ℝ)+L^(-(4:ℝ))/3 ≤
      (U+C+1)*L^(-(343/100):ℝ) := by
        have hz := Real.rpow_nonneg hp.le (-(4:ℝ))
        linarith only [mul_le_mul_of_nonneg_left h1' hU.le,h2',hz]
       _ ≤ L^(17/200:ℝ)*L^(-(343/100):ℝ) := mul_le_mul_of_nonneg_right hlarge (by positivity)
       _ = _ := by rw [←Real.rpow_add hp]; norm_num

end
end GoldbachAppendixC
