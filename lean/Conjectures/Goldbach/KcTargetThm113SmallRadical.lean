import Conjectures.Goldbach.KcTargetThm113Powers.VaughanEndpoint
import Conjectures.Goldbach.KcTargetThm113Powers.SharpAssemble
import Conjectures.Goldbach.KcTargetThm113Powers.AppendixCMixedRows
import Conjectures.Goldbach.KcTargetThm113Powers.AppendixCCenter

namespace GoldbachAppendixC
open Classical Finset Filter ChowlaRMC ChowlaRUON
noncomputable section

private theorem seven_raw_rows_budget : ∀ᶠ L : ℝ in atTop, ∀ (P : KcThm26.CM.MomentParams),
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

private theorem seven_raw_schur_absorb {L A M U D C : ℝ} (hL : 1≤L)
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

namespace GoldbachAppendixC.Pure
open Classical Finset ChowlaRMC ChowlaRUON
noncomputable section
local instance kcSmallAppendixCRawOffFact (P : KcThm26.CM.MomentParams) (q : P.primes) : Fact q.val.Prime := P.primeFact q

set_option maxHeartbeats 1400000 in
private def activeRowBound (P : KcThm26.CM.MomentParams) (m : ℕ) : ℝ := 180^P.k*P.rawSaving m
set_option maxHeartbeats 1400000 in
private def allRowBound (P : KcThm26.CM.MomentParams) (m : ℕ) : ℝ := 180^P.k*max 33 (P.rawSaving m)

set_option maxHeartbeats 1400000 in
private def pairCut (P : KcThm26.CM.MomentParams) (keep : P.Space → Prop) (x y : P.Space) : Prop :=
  keep x ∧ keep y ∧ x.2 ≠ y.2

set_option maxHeartbeats 1400000 in
private def returns (P : KcThm26.CM.MomentParams) (x y : P.Space) := P.returnIndices x.1.val x.2 y.1.val

set_option maxHeartbeats 1400000 in
private def both (P : KcThm26.CM.MomentParams) (keep : P.Space → Prop) (x y : P.Space) : Prop :=
  pairCut P keep x y ∧ (returns P x y).Nonempty ∧ (returns P y x).Nonempty

set_option maxHeartbeats 1400000 in
private def mixed (P : KcThm26.CM.MomentParams) (keep : P.Space → Prop) (x y : P.Space) : Prop :=
  pairCut P keep x y ∧ partialIndices P (returns P x y) ∧ returns P y x=∅

set_option maxHeartbeats 1400000 in
private def phase (P : KcThm26.CM.MomentParams) (x y : P.Space) : ℂ := if x.2=y.2 then 0 else 1

set_option maxHeartbeats 1400000 in
private def cutRaw (P : KcThm26.CM.MomentParams) (m : ℕ) (Q : P.Space → P.Space → Prop)
    (x y : P.Space) := if Q x y then raw P m x y else 0

set_option maxHeartbeats 1400000 in
private theorem partial_iff (P : KcThm26.CM.MomentParams) (I : Finset ℕ) (h : I ⊆ P.Jp) :
    partialIndices P I ↔ I.Nonempty ∧ I≠P.Jp := by
  refine ⟨fun hh => ⟨hh.1, fun he => ?_⟩, fun hh => ⟨hh.1, ?_⟩⟩
  · have hn := hh.2; rw [he,sdiff_self] at hn; exact not_nonempty_empty hn
  · by_contra hn
    have he := Finset.not_nonempty_iff_eq_empty.mp hn
    exact hh.2 (Finset.Subset.antisymm h (Finset.sdiff_eq_empty_iff_subset.mp he))

set_option maxHeartbeats 1400000 in
private theorem raw_off_split (P : KcThm26.CM.MomentParams) (hH : 4 ≤ P.H) (m : ℕ) (keep : P.Space → Prop)
    (hψe : ∀ t,P.ψ (-t)=P.ψ t) (hV : 0 < KcThm26.CM.VV P.lam P.H P.Jp) (hJ : P.Jp.Nonempty) (x y : P.Space) :
    GoldbachAppendixC.restrictKernel keep (P.offMatrix (rawKernel P.ψ P.Y) m) x y =
      cutRaw P m (both P keep) x y + cutRaw P m (mixed P keep) x y + cutRaw P m (fun i j => mixed P keep j i) x y +
      centeredStore P m keep (phase P) x y + centeredRetrieve P m keep (phase P) x y := by
  let I := returns P x y
  let J := returns P y x
  let r := raw P m x y
  have hh (x y : P.Space) : returns P x y ⊆ P.Jp := Finset.filter_subset _ _
  have wp (i : P.Space) : 0 < P.weight i := by
    unfold KcThm26.CM.MomentParams.weight KcThm26.CM.MomentParams.κ
    apply mul_pos (by positivity)
    exact prod_pos (fun q _ => by unfold lineMass atom; split <;> positivity)
  by_cases hxy : x.2=y.2
  · simp [GoldbachAppendixC.restrictKernel,KcThm26.CM.MomentParams.offMatrix,phase,pairCut,both,mixed,cutRaw,
      centeredStore,centeredRetrieve,hxy]
  by_cases hcut : keep x ∧ keep y
  · rw [GoldbachAppendixC.restrictKernel,ite_eq_left hcut,KcThm26.CM.MomentParams.offMatrix,ite_eq_right hxy]
    change r = _
    by_cases hn : r=0
    · simp [cutRaw,centeredStore,centeredRetrieve,show raw P m x y=0 from hn,hn]
    have hrev : raw P m y x≠0 := by
      intro hz
      have hb := P.kernel_balance (raw_symmetry hψe P.Y) m x y
      change P.weight x*‖r‖=P.weight y*‖raw P m y x‖ at hb
      rw [hz,norm_zero,mul_zero] at hb; exact (mul_pos (wp _) (norm_pos_iff.mpr hn)).ne' hb
    have ha : P.allowed x.1.val y.1.val := by by_contra h; exact hn (by simp [r,raw,KcThm26.CM.MomentParams.kernelMatrix,h])
    have h₁ : pureMask P m keep x y ↔ I=∅ ∧ J=P.Jp := by
      exact ⟨fun h => ⟨h.2.2.2.1,h.2.2.2.2.1⟩,fun h => ⟨hcut.1,hcut.2,ha,h.1,h.2,hn⟩⟩
    have h₂ : pureMask P m keep y x ↔ J=∅ ∧ I=P.Jp := by
      exact ⟨fun h => ⟨h.2.2.2.1,h.2.2.2.2.1⟩,fun h => ⟨hcut.2,hcut.1,P.allowed_symm ha,h.1,h.2,hrev⟩⟩
    have hfull := hJ.ne_empty
    have hcoverage : I.Nonempty ∨ J.Nonempty := P.offdiag_coverage m x y hH hxy hn
    have hpc : pairCut P keep x y := ⟨hcut.1,hcut.2,hxy⟩
    have hpc' : pairCut P keep y x := ⟨hcut.2,hcut.1,Ne.symm hxy⟩
    simp only [cutRaw,both,mixed,hpc,hpc',true_and,centeredStore,centeredRetrieve,phase,ite_eq_right hxy,mul_one,h₁,h₂,
      partial_iff P _ (hh _ _)]
    change r = (if I.Nonempty ∧ J.Nonempty then r else 0) +
      (if (I.Nonempty ∧ I≠P.Jp) ∧ J=∅ then r else 0) + (if (J.Nonempty ∧ J≠P.Jp) ∧ I=∅ then r else 0) +
      (if I=∅ ∧ J=P.Jp then r else 0) + (if J=∅ ∧ I=P.Jp then r else 0)
    simp only [Finset.nonempty_iff_ne_empty] at hcoverage ⊢
    by_cases hi : I=∅ <;> by_cases hj : J=∅ <;> by_cases hif : I=P.Jp <;> by_cases hjf : J=P.Jp <;>
      simp_all only [not_true_eq_false,ne_eq,not_false_eq_true,and_self,and_true,true_and,and_false,false_and,
        ite_true,ite_false,add_zero,zero_add,or_self]
  · have hpc : ¬pairCut P keep x y := fun h => hcut ⟨h.1,h.2.1⟩
    have hpc' : ¬pairCut P keep y x := fun h => hcut ⟨h.2.1,h.1⟩
    have h₁ : ¬pureMask P m keep x y := fun h => hcut ⟨h.1,h.2.1⟩
    have h₂ : ¬pureMask P m keep y x := fun h => hcut ⟨h.2.1,h.1⟩
    simp [GoldbachAppendixC.restrictKernel,hcut,cutRaw,both,mixed,hpc,hpc',centeredStore,centeredRetrieve,h₁,h₂]

set_option maxHeartbeats 1400000 in
private theorem shrink_row {ι : Type*} [Fintype ι] (f : ι → ℝ) (hf : ∀ i, 0 ≤ f i) (p q : ι → Prop)
    (h : ∀ i, p i → q i) : (∑ i,if p i then f i else 0) ≤ ∑ i,if q i then f i else 0 := by
  refine sum_le_sum fun i _ => ?_
  by_cases hp : p i
  · simp [hp,h i hp]
  · by_cases hq : q i <;> simp [hp,hq,hf i]

set_option maxHeartbeats 1400000 in
/-- The complete exact off-diagonal operator on strongly good states: both
nonempty return sets, two mixed-empty directions, and two pure directions. -/
private theorem raw_off_bound (P : KcThm26.CM.MomentParams) (m : ℕ) (keep : P.Space → Prop)
    (hkeep : ∀ a x, keep x → keep (transform P a x)) (hH : 4 ≤ P.H)
    (sc : KcThm26.CM.ScaleConditions P.lam P.H P.k P.Jp P.M P.N₀ P.Y P.D P.s P.t P.r)
    (hJ : P.Jp.Nonempty) (hη : ∀ t,0 ≤ P.η t ∧ P.η t≤1) (hψ : ∀ t,0 ≤ P.ψ t ∧ P.ψ t≤1)
    (hψe : ∀ t,P.ψ (-t)=P.ψ t) (hYH : 4*P.Y ≤ P.H) (h40 : 40 ≤ P.firstScale)
    (hv : ∀ j ∈ P.Jp,(1:ℝ)/30 ≤ KcThm26.CM.Vj P.lam P.H j)
    {B : ℝ} (hpure : ∀ z : P.Space → P.Space → ℂ, (∀ i j, ‖z i j‖≤1) → weightedBound P.weight (store P m keep z) B) :
    weightedBound P.weight (GoldbachAppendixC.restrictKernel keep (P.offMatrix (rawKernel P.ψ P.Y) m))
      (activeRowBound P m + 2*(Real.sqrt (mixedRowBound P m)*Real.sqrt (allRowBound P m)) + 2*(4^P.Jp.card*B)) := by
  let A := activeRowBound P m
  let U := allRowBound P m
  let M := mixedRowBound P m
  let D := 4^P.Jp.card*B
  let V := Real.sqrt M*Real.sqrt U
  have hsave : 0 ≤ P.rawSaving m := by unfold KcThm26.CM.MomentParams.rawSaving; positivity
  have hA : 0 ≤ A := by dsimp [A,activeRowBound]; positivity
  have hU : 0 ≤ U := by dsimp [U,allRowBound]; positivity
  have hM : 0 ≤ M := by have h := mixedSaving_nonneg P; dsimp [M,mixedRowBound]; positivity
  have hflow := P.kernel_balance (raw_symmetry hψe P.Y) m
  have hV : 0 < KcThm26.CM.VV P.lam P.H P.Jp := Finset.prod_pos (fun j hj => lt_of_lt_of_le (by norm_num) (hv j hj))
  have ha (i : P.Space) := P.raw_rows m i hH sc hη hψ hYH h40 hv Finset.Nonempty (P.rawSaving m) hsave
    (fun he => (Finset.not_nonempty_empty he).elim) le_rfl
  have hu (i : P.Space) : (∑ j,‖raw P m i j‖) ≤ U := by
    have h := P.raw_rows m i hH sc hη hψ hYH h40 hv (fun _ => True) (max 33 (P.rawSaving m))
      (hsave.trans (le_max_right _ _)) (fun _ => le_max_left _ _) (le_max_right _ _)
    apply le_trans _ h
    apply sum_le_sum
    intro j _
    rw [ite_eq_left (show P.rowFlag (fun _ => True) i j from trivial)]
    exact le_rfl
  have hm (i : P.Space) := mixed_rows P m i hH sc hη hψ hYH hv
  have hup (i : P.Space) (q : P.Space → Prop) : (∑ j,if q j then ‖raw P m i j‖ else 0) ≤ U := by
    apply le_trans _ (hu i)
    exact sum_le_sum fun j _ => by split <;> simp [norm_nonneg]
  have hb : weightedBound P.weight (cutRaw P m (both P keep)) A := by
    have h := symmetric_schur P.weight_nonneg (raw P m) hflow (both P keep) hA hA (fun i =>
      (shrink_row _ (fun j => norm_nonneg (raw P m i j)) (both P keep i) (P.rowFlag Finset.Nonempty i)
        (fun _ h => h.2.1)).trans (ha i)) (fun i =>
      (shrink_row _ (fun j => norm_nonneg (raw P m i j)) (fun j => both P keep j i) (P.rowFlag Finset.Nonempty i)
        (fun _ h => h.2.2)).trans (ha i))
    rw [← sq, Real.sq_sqrt hA] at h
    convert h using 1
    funext i j; by_cases h : both P keep i j <;> simp [cutRaw,h]
  have hmF : weightedBound P.weight (cutRaw P m (mixed P keep)) V := by
    apply symmetric_schur P.weight_nonneg (raw P m) hflow (mixed P keep) hM hU _ (fun j => hup j _)
    intro i; exact (shrink_row _ (fun j => norm_nonneg (raw P m i j)) (mixed P keep i)
      (P.rowFlag (partialIndices P) i) (fun _ h => h.2.1)).trans (hm i)
  have hmR : weightedBound P.weight (cutRaw P m (fun i j => mixed P keep j i)) V := by
    have h := symmetric_schur P.weight_nonneg (raw P m) hflow (fun i j => mixed P keep j i) hU hM
      (fun i => hup i _) (fun i => (shrink_row _ (fun j => norm_nonneg (raw P m i j)) (mixed P keep i)
        (P.rowFlag (partialIndices P) i) (fun _ h => h.2.1)).trans (hm i))
    rw [mul_comm (Real.sqrt U) (Real.sqrt M)] at h
    convert h using 1
    funext i j; by_cases h : mixed P keep j i <;> simp [cutRaw,h]
  have hphase (i j : P.Space) : ‖phase P i j‖ ≤ 1 := by unfold phase; split <;> simp
  obtain ⟨hpF,hpR⟩ := centered_pure_bound P hH m keep hkeep hψe hpure _ hphase
  have hl := bound_sum (bound_sum (bound_sum (bound_sum hb hmF) hmR) hpF) hpR
  have he := funext fun x => funext (raw_off_split P hH m keep hψe hV hJ x)
  rw [he]
  convert hl using 1
  dsimp only [D,A,V,M,U]; ring

end
end GoldbachAppendixC.Pure

namespace GoldbachAppendixC
open Classical Finset Filter KcThm26 ChowlaRMC ChowlaRUON
open GoldbachAppendixC.Pure
noncomputable section
local instance kcSmallSevenMomentFact (P : KcThm26.CM.MomentParams) (q : P.primes) : Fact q.val.Prime := P.primeFact q

private theorem seven_raw_bound : SevenRawBound := by
  obtain ⟨C,hC,hpure⟩ := seven_pure_contraction
  refine ⟨3+2*4^7*C,by positivity,?_⟩
  filter_upwards [hpure,seven_raw_rows_budget,eventually_ge_atTop (1:ℝ),
    Real.tendsto_log_atTop.eventually_ge_atTop 1] with L hg hrows hL hlog
  intro P D
  let m := P.k*(2*P.R)
  obtain ⟨_,_,hη⟩ := isBump_bump0
  obtain ⟨_,_,_,he,hψ⟩ := isCutoff_cutoff0
  have hη' : ∀ t, 0≤P.η t ∧ P.η t≤1 := D.window ▸ hη
  have hψ' : ∀ t, 0≤P.ψ t ∧ P.ψ t≤1 := D.cutoff ▸ hψ
  have he' : ∀ t, P.ψ (-t)=P.ψ t := D.cutoff ▸ he
  have hbound := hg P m D.hFour D.yCap D.scales.dOne (lt_of_lt_of_le zero_lt_one D.scales.sRange.1)
    D.marks D.markRange D.separation D.yLower D.firstLower D.memory D.jHigh D.jLow hη' hψ' he' D.primeMass
  have h40 : 40 ≤ P.firstScale := by linarith only [D.firstLower,hlog]
  have hnon : P.Jp.Nonempty := D.markRange ▸ ⟨0,by decide⟩
  have hb := raw_off_bound P m (sharpSource P) (fun _ _ h => h) D.hFour D.scales hnon hη' hψ' he' D.yCap h40
    D.primeMass (fun z hz => (hbound z hz).1)
  obtain ⟨hA,hM,hU⟩ := hrows P D
  apply P.weighted_bound_mono _ hb
  refine seven_raw_schur_absorb hL hA ?_ hU ?_
  · simpa only [mixedRowBound,mixedSaving,neg_div] using hM
  · rw [D.markRange,card_range]; exact le_of_eq (by ring)

/-- The sharpened seven-factor moment bound for the frozen parameters. -/
private theorem seven_moment : GoldbachPowers113.sevenMoment :=
  sevenMoment_of_kernel (seven_kernel_of_raw seven_raw_bound)

end
end GoldbachAppendixC

/- Source of the following finite-sum lemmas: Conjectures/Goldbach/KcTargetLem105MainTerm.lean
   in the project baseline ab23f51302aa74b43b4d5486768e6b49b2c6d06f.
   They are replayed here directly to keep the analytic inputs elementary. -/
namespace GoldbachRadicalExtension.SevenMass
open Finset

private lemma kc_sqf_prod (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime) : Squarefree (∏ p ∈ s, p) := by
  apply Finset.squarefree_prod_of_pairwise_isCoprime
  · intro a ha b hb hab
    exact Nat.coprime_iff_isRelPrime.mp ((Nat.coprime_primes (hs a ha) (hs b hb)).mpr hab)
  · intro i hi
    exact (hs i hi).prime.irreducible.squarefree

private lemma kc_comb (k N : ℕ) (P : Fin k → Finset ℕ) (hP : ∀ i, ∀ p ∈ P i, p.Prime)
    (hdisj : ∀ i j, i ≠ j → Disjoint (P i) (P j))
    (hbound : ∀ f ∈ Fintype.piFinset P, ∏ i, f i ≤ N) (F : ℕ → ℝ) :
    (∑ a ∈ (Finset.Icc 1 N).filter (fun a : ℕ => Squarefree a ∧ a.primeFactors.card = k ∧
        ∀ i : Fin k, ((a.primeFactors.filter (fun ℓ => ℓ ∈ P i)).card = 1)), F a)
      = ∑ f ∈ Fintype.piFinset P, F (∏ i, f i) := by
  -- facts on f in piFinset
  have hinj : ∀ f ∈ Fintype.piFinset P, Function.Injective f := by
    intro f hf i j hij
    by_contra hne
    have hi := Fintype.mem_piFinset.mp hf i
    have hj := Fintype.mem_piFinset.mp hf j
    rw [hij] at hi
    exact Finset.disjoint_left.mp (hdisj i j hne) hi hj
  have hprime : ∀ f ∈ Fintype.piFinset P, ∀ p ∈ Finset.univ.image f, p.Prime := by
    intro f hf p hp
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hp
    exact hP i _ (Fintype.mem_piFinset.mp hf i)
  have hprodeq : ∀ f ∈ Fintype.piFinset P, ∏ i, f i = ∏ p ∈ Finset.univ.image f, p := by
    intro f hf
    rw [Finset.prod_image (fun x _ y _ h => hinj f hf h)]
  have hpf : ∀ f ∈ Fintype.piFinset P, (∏ i, f i).primeFactors = Finset.univ.image f := by
    intro f hf
    rw [hprodeq f hf, Nat.primeFactors_prod (hprime f hf)]
  have hfilt : ∀ f ∈ Fintype.piFinset P, ∀ i, (Finset.univ.image f).filter (fun ℓ => ℓ ∈ P i) = {f i} := by
    intro f hf i
    ext p
    simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨j, rfl⟩, hj⟩
      by_contra hne
      have hji : j ≠ i := fun h => hne (h ▸ rfl)
      exact Finset.disjoint_left.mp (hdisj j i hji) (Fintype.mem_piFinset.mp hf j) hj
    · rintro rfl
      exact ⟨⟨i, rfl⟩, Fintype.mem_piFinset.mp hf i⟩
  symm
  refine Finset.sum_nbij' (fun f => ∏ i, f i)
    (fun a i => ∑ p ∈ a.primeFactors.filter (fun ℓ => ℓ ∈ P i), p) ?_ ?_ ?_ ?_ ?_
  · intro f hf
    have hf' : f ∈ Fintype.piFinset P := hf
    simp only [Finset.mem_filter, Finset.mem_Icc]
    refine ⟨⟨?_, hbound f hf'⟩, ?_, ?_, ?_⟩
    · rw [hprodeq f hf']
      exact Nat.one_le_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr (fun p hp => (hprime f hf' p hp).ne_zero))
    · rw [hprodeq f hf']; exact kc_sqf_prod _ (hprime f hf')
    · rw [hpf f hf', Finset.card_image_of_injective _ (hinj f hf')]; simp
    · intro i; rw [hpf f hf', hfilt f hf' i]; simp
  · intro a ha
    simp only [Finset.mem_filter, Finset.mem_Icc] at ha
    rw [Fintype.mem_piFinset]
    intro i
    obtain ⟨x, hx⟩ := Finset.card_eq_one.mp (ha.2.2.2 i)
    rw [hx, Finset.sum_singleton]
    have : x ∈ a.primeFactors.filter (fun ℓ => ℓ ∈ P i) := by rw [hx]; simp
    exact (Finset.mem_filter.mp this).2
  · intro f hf
    have hf' : f ∈ Fintype.piFinset P := hf
    funext i
    show (∑ p ∈ (∏ i, f i).primeFactors.filter (fun ℓ => ℓ ∈ P i), p) = f i
    rw [hpf f hf', hfilt f hf' i, Finset.sum_singleton]
  · intro a ha
    simp only [Finset.mem_filter, Finset.mem_Icc] at ha
    obtain ⟨-, hsq, hcard, hone⟩ := ha
    set g : Fin k → ℕ := fun i => ∑ p ∈ a.primeFactors.filter (fun ℓ => ℓ ∈ P i), p with hg
    have hgmem : ∀ i, g i ∈ a.primeFactors ∧ g i ∈ P i := by
      intro i
      obtain ⟨x, hx⟩ := Finset.card_eq_one.mp (hone i)
      have hxm : x ∈ a.primeFactors.filter (fun ℓ => ℓ ∈ P i) := by rw [hx]; simp
      have : g i = x := by simp only [hg]; rw [hx, Finset.sum_singleton]
      rw [this]; exact Finset.mem_filter.mp hxm
    have hginj : Function.Injective g := by
      intro i j hij
      by_contra hne
      have h1 := (hgmem i).2
      rw [hij] at h1
      exact Finset.disjoint_left.mp (hdisj i j hne) h1 (hgmem j).2
    have himg : Finset.univ.image g = a.primeFactors := by
      apply Finset.eq_of_subset_of_card_le
      · intro p hp
        obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hp
        exact (hgmem i).1
      · rw [Finset.card_image_of_injective _ hginj, hcard]; simp
    show ∏ i, g i = a
    rw [show ∏ i, g i = ∏ p ∈ Finset.univ.image g, p from (Finset.prod_image (f := fun p : ℕ => p) (s := Finset.univ) (fun x _ y _ h => hginj h)).symm, himg, Nat.prod_primeFactors_of_squarefree hsq]
  · intro f hf
    rfl

private lemma kc_single (N : ℕ) (hN : 1 ≤ N) (y : ℝ) (hy : 3 ≤ y) (hyN : y ^ 2 ≤ (N : ℝ)) :
    |(∑ p ∈ (Finset.Icc 1 N).filter (fun ℓ : ℕ => ℓ.Prime ∧ ¬ (ℓ ∣ N) ∧ y < (ℓ : ℝ) ∧ (ℓ : ℝ) ≤ y ^ 2),
        ((p : ℝ) - 1) / ((p : ℝ) - 2) / (p : ℝ)) - Real.log 2|
      ≤ |(∑ p ∈ (Finset.Icc 1 (Nat.floor (y ^ 2))).filter (fun p : ℕ => Nat.Prime p ∧ y < (p : ℝ)), (1 : ℝ) / (p : ℝ)) - Real.log 2|
        + Real.log N / (y * Real.log y) + 6 / y := by
  set Q := (Finset.Icc 1 (Nat.floor (y ^ 2))).filter (fun p : ℕ => Nat.Prime p ∧ y < (p : ℝ)) with hQ
  set P := (Finset.Icc 1 N).filter (fun ℓ : ℕ => ℓ.Prime ∧ ¬ (ℓ ∣ N) ∧ y < (ℓ : ℝ) ∧ (ℓ : ℝ) ≤ y ^ 2) with hPdef
  have hy0 : 0 < y := by linarith
  have hy2 : 0 ≤ y ^ 2 := by positivity
  have hPQ : P = Q.filter (fun p => ¬ p ∣ N) := by
    ext p
    simp only [hPdef, hQ, Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨h1, _⟩, hp, hd, hlt, hle⟩
      exact ⟨⟨⟨h1, Nat.le_floor hle⟩, hp, hlt⟩, hd⟩
    · rintro ⟨⟨⟨h1, hfl⟩, hp, hlt⟩, hd⟩
      have hle : (p : ℝ) ≤ y ^ 2 := (Nat.le_floor_iff hy2).mp hfl
      refine ⟨⟨h1, ?_⟩, hp, hd, hlt, hle⟩
      exact_mod_cast hle.trans hyN
  have hge3 : ∀ p ∈ Q, (3 : ℝ) < p := by
    intro p hp
    exact lt_of_le_of_lt hy (Finset.mem_filter.mp hp).2.2
  have hsplit : ∀ p ∈ P, ((p : ℝ) - 1) / ((p : ℝ) - 2) / (p : ℝ) = 1 / (p : ℝ) + 1 / ((p : ℝ) * ((p : ℝ) - 2)) := by
    intro p hp
    rw [hPQ] at hp
    have h3 := hge3 p (Finset.mem_filter.mp hp).1
    have hp0 : (p : ℝ) ≠ 0 := by linarith
    have hp2 : (p : ℝ) - 2 ≠ 0 := by linarith
    field_simp
    ring
  rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib]
  have hQs : ∑ p ∈ Q, (1 : ℝ) / p = ∑ p ∈ P, (1 : ℝ) / p + ∑ p ∈ Q.filter (fun p => p ∣ N), (1 : ℝ) / p := by
    rw [hPQ, add_comm]; exact (Finset.sum_filter_add_sum_filter_not Q _ _).symm
  -- divisor part
  have hlogy : 0 < Real.log y := Real.log_pos (by linarith)
  have hdiv : 0 ≤ ∑ p ∈ Q.filter (fun p => p ∣ N), (1 : ℝ) / p ∧
      ∑ p ∈ Q.filter (fun p => p ∣ N), (1 : ℝ) / p ≤ Real.log N / (y * Real.log y) := by
    constructor
    · apply Finset.sum_nonneg; intro p hp; positivity
    have h1 : ∀ p ∈ Q.filter (fun p => p ∣ N), (1 : ℝ) / p ≤ Real.log p / (y * Real.log y) := by
      intro p hp
      have hpQ := (Finset.mem_filter.mp hp).1
      have hyp : y < p := (Finset.mem_filter.mp hpQ).2.2
      have hlog : Real.log y ≤ Real.log p := Real.log_le_log hy0 hyp.le
      rw [div_le_div_iff₀ (by linarith) (by positivity)]
      calc 1 * (y * Real.log y) ≤ (p : ℝ) * Real.log p := by
            rw [one_mul]; exact mul_le_mul hyp.le hlog hlogy.le (by linarith)
        _ = Real.log p * p := by ring
    refine (Finset.sum_le_sum h1).trans ?_
    rw [← Finset.sum_div]
    apply div_le_div_of_nonneg_right _ (by positivity)
    have hsub : Q.filter (fun p => p ∣ N) ⊆ N.primeFactors := by
      intro p hp
      have hpQ := (Finset.mem_filter.mp hp).1
      exact Nat.mem_primeFactors.mpr ⟨(Finset.mem_filter.mp hpQ).2.1, (Finset.mem_filter.mp hp).2, by omega⟩
    calc ∑ p ∈ Q.filter (fun p => p ∣ N), Real.log p ≤ ∑ p ∈ N.primeFactors, Real.log p := by
          apply Finset.sum_le_sum_of_subset_of_nonneg hsub
          intro p _ _; exact Real.log_natCast_nonneg p
      _ = Real.log (∏ p ∈ N.primeFactors, p : ℕ) := by
          rw [Nat.cast_prod, Real.log_prod]
          intro p hp; exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero
      _ ≤ Real.log N := by
          apply Real.log_le_log
          · exact_mod_cast Nat.pos_of_ne_zero (Finset.prod_ne_zero_iff.mpr (fun p hp => (Nat.prime_of_mem_primeFactors hp).ne_zero))
          · exact_mod_cast Nat.le_of_dvd (by omega) (Nat.prod_primeFactors_dvd N)
  -- square part
  have hsq : 0 ≤ ∑ p ∈ P, 1 / ((p : ℝ) * ((p : ℝ) - 2)) ∧ ∑ p ∈ P, 1 / ((p : ℝ) * ((p : ℝ) - 2)) ≤ 6 / y := by
    have hP3 : ∀ p ∈ P, (3 : ℝ) < p := by
      intro p hp; rw [hPQ] at hp; exact hge3 p (Finset.mem_filter.mp hp).1
    constructor
    · apply Finset.sum_nonneg; intro p hp
      have := hP3 p hp
      apply div_nonneg zero_le_one; apply mul_nonneg <;> linarith
    have hb : ∀ p ∈ P, 1 / ((p : ℝ) * ((p : ℝ) - 2)) ≤ 3 * ((p : ℝ) ^ 2)⁻¹ := by
      intro p hp
      have := hP3 p hp
      rw [div_le_iff₀ (by nlinarith)]
      field_simp
      nlinarith
    refine (Finset.sum_le_sum hb).trans ?_
    rw [← Finset.mul_sum]
    have hsub : P ⊆ Finset.Ioo (Nat.floor y) (N + 1) := by
      intro p hp
      have hm := Finset.mem_filter.mp hp
      rw [Finset.mem_Ioo]
      refine ⟨?_, by have := (Finset.mem_Icc.mp hm.1).2; omega⟩
      exact (Nat.floor_lt hy0.le).mpr hm.2.2.2.1
    have h2 := sum_Ioo_inv_sq_le (α := ℝ) (Nat.floor y) (N + 1)
    have h3 : ∑ p ∈ P, ((p : ℝ) ^ 2)⁻¹ ≤ ∑ i ∈ Finset.Ioo (Nat.floor y) (N + 1), ((i : ℝ) ^ 2)⁻¹ :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
    have h4 : 2 / ((Nat.floor y : ℝ) + 1) ≤ 2 / y := by
      apply div_le_div_of_nonneg_left (by norm_num) hy0 (Nat.lt_floor_add_one y).le
    calc 3 * ∑ p ∈ P, ((p : ℝ) ^ 2)⁻¹ ≤ 3 * (2 / y) := by linarith
      _ = 6 / y := by ring
  have hQs' : ∑ p ∈ P, (1 : ℝ) / p = ∑ p ∈ Q, (1 : ℝ) / p - ∑ p ∈ Q.filter (fun p => p ∣ N), (1 : ℝ) / p := by
    linarith
  rw [hQs']
  rw [abs_le]
  constructor
  · have h := neg_abs_le (∑ p ∈ Q, (1 : ℝ) / p - Real.log 2)
    linarith [hdiv.1, hdiv.2, hsq.1, hsq.2]
  · have h := le_abs_self (∑ p ∈ Q, (1 : ℝ) / p - Real.log 2)
    linarith [hdiv.1, hdiv.2, hsq.1, hsq.2]

private lemma kc_prodpert (c ε : ℝ) (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (he0 : 0 ≤ ε) (he1 : ε ≤ 1) :
    ∀ (n : ℕ) (x : Fin n → ℝ), (∀ i, |x i - c| ≤ ε) →
      |∏ i, x i - c ^ n| ≤ n * 2 ^ n * ε := by
  intro n
  induction n with
  | zero => intro x _; rw [Fin.prod_univ_zero]; simp
  | succ n ih =>
    intro x hx
    rw [Fin.prod_univ_succ, pow_succ]
    have h0 := hx 0
    have hrest := ih (fun i => x i.succ) (fun i => hx i.succ)
    have hx0 : |x 0| ≤ 2 := by
      have := abs_sub_abs_le_abs_sub (x 0) c
      rw [abs_of_nonneg hc0] at this; linarith
    have hcn : |c ^ n| ≤ 1 := by
      rw [abs_of_nonneg (pow_nonneg hc0 n)]; exact pow_le_one₀ hc0 hc1
    have key : x 0 * ∏ i : Fin n, x i.succ - c ^ n * c
        = x 0 * (∏ i : Fin n, x i.succ - c ^ n) + c ^ n * (x 0 - c) := by ring
    rw [key]
    have h2n : (1 : ℝ) ≤ 2 ^ n := one_le_pow₀ (by norm_num)
    calc |x 0 * (∏ i : Fin n, x i.succ - c ^ n) + c ^ n * (x 0 - c)|
        ≤ |x 0| * |∏ i : Fin n, x i.succ - c ^ n| + |c ^ n| * |x 0 - c| := by
          refine (abs_add_le _ _).trans ?_; rw [abs_mul, abs_mul]
      _ ≤ 2 * (n * 2 ^ n * ε) + 1 * ε := by
          gcongr
      _ ≤ ((n + 1 : ℕ) : ℝ) * 2 ^ (n + 1) * ε := by
          push_cast
          rw [pow_succ]
          nlinarith [mul_nonneg (mul_nonneg (Nat.cast_nonneg n) (by positivity : (0:ℝ) ≤ 2 ^ n)) he0]

private lemma kc_eval (k : ℕ) (f : Fin k → ℕ) (hinj : Function.Injective f) (hp : ∀ i, (f i).Prime) (S : ℝ) :
    S * (∏ p ∈ (∏ i, f i).primeFactors, ((p : ℝ) - 1) / ((p : ℝ) - 2)) / ((∏ i, f i : ℕ) : ℝ)
      = S * ∏ i, (((f i : ℝ) - 1) / ((f i : ℝ) - 2) / (f i : ℝ)) := by
  have hprime : ∀ p ∈ Finset.univ.image f, p.Prime := by
    intro p hp'
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hp'
    exact hp i
  have hprodeq : ∏ i, f i = ∏ p ∈ Finset.univ.image f, p := by
    rw [Finset.prod_image (fun x _ y _ h => hinj h)]
  have hpf : (∏ i, f i).primeFactors = Finset.univ.image f := by
    rw [hprodeq, Nat.primeFactors_prod hprime]
  rw [hpf, Finset.prod_image (fun x _ y _ h => hinj h), Nat.cast_prod, mul_div_assoc,
    ← Finset.prod_div_distrib]

open ErdosStraus.PrimeEstimates.Mertens Filter

private noncomputable def raw (y : ℝ) : ℝ :=
  ∑ p ∈ (Finset.Icc 1 ⌊y ^ 2⌋₊).filter (fun p : ℕ => p.Prime ∧ y < (p : ℝ)), 1 / (p : ℝ)

private theorem raw_eq {y : ℝ} (hy : 2 ≤ y) :
    raw y = primeReciprocalSum ⌊y ^ 2⌋₊ - primeReciprocalSum ⌊y⌋₊ := by
  have hss : primesUpTo ⌊y⌋₊ ⊆ primesUpTo ⌊y ^ 2⌋₊ := by
    intro p hp
    rw [mem_primesUpTo] at hp ⊢
    exact ⟨hp.1, hp.2.trans (Nat.floor_mono (by nlinarith))⟩
  have hset : (Finset.Icc 1 ⌊y^2⌋₊).filter (fun p : ℕ => p.Prime ∧ y < (p : ℝ)) =
      primesUpTo ⌊y^2⌋₊ \ primesUpTo ⌊y⌋₊ := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_sdiff, mem_primesUpTo]
    constructor
    · rintro ⟨⟨_, hu⟩, hp, hl⟩
      exact ⟨⟨hp,hu⟩, fun h => (Nat.floor_lt (by linarith : 0 ≤ y)).2 hl |>.not_ge h.2⟩
    · rintro ⟨⟨hp,hu⟩,hn⟩
      refine ⟨⟨hp.pos,hu⟩,hp,(Nat.floor_lt (by linarith : 0 ≤ y)).1 ?_⟩
      exact lt_of_not_ge (fun hc => hn ⟨hp,hc⟩)
  rw [raw, hset, primeReciprocalSum, primeReciprocalSum, eq_sub_iff_add_eq]
  exact Finset.sum_sdiff hss

/-- The constant in Mertens' second theorem cancels between endpoints. -/
private theorem raw_bound : ∃ C : ℝ, 0 < C ∧ ∀ y : ℝ, 2 ≤ y →
    |raw y - Real.log 2| ≤ 2 * C / Real.log y := by
  obtain ⟨C,hC,hM⟩ := mertensSecond
  refine ⟨C,hC,fun y hy => ?_⟩
  have hly : 0 < Real.log y := Real.log_pos (by linarith)
  have h1 := hM y hy
  have h2 := hM (y ^ 2) (by nlinarith)
  rw [Real.log_pow] at h2
  norm_num only [Nat.cast_ofNat] at h2
  rw [Real.log_mul (by norm_num) hly.ne'] at h2
  have hdiv : C / (2 * Real.log y) ≤ C / Real.log y :=
    div_le_div_of_nonneg_left hC.le hly (by linarith)
  rw [raw_eq hy, abs_le]
  have h₁ := abs_le.mp h1
  have h₂ := abs_le.mp h2
  constructor <;> linarith [show 2 * C / Real.log y = 2 * (C / Real.log y) by ring]

/-- For the seven marked intervals, the multiplier mass is within one eighth
of its main term. The assertion is uniform in any positive normalization S. -/
theorem seven_mass_ratio :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      let L := Real.log (N : ℝ)
      let P := fun i : Fin 7 => (Finset.Icc 1 N).filter (fun p : ℕ => p.Prime ∧ ¬p ∣ N ∧
        L ^ ((7 : ℝ) ^ ((i : ℕ) : ℝ) * (22776 + 1 / 4 : ℝ)) < (p : ℝ) ∧
        (p : ℝ) ≤ L ^ (2 * (7 : ℝ) ^ ((i : ℕ) : ℝ) * (22776 + 1 / 4 : ℝ)))
      let inA := fun a : ℕ => Squarefree a ∧ a.primeFactors.card = 7 ∧
        ∀ i : Fin 7, (a.primeFactors.filter (· ∈ P i)).card = 1
      ∀ S : ℝ, 0 < S →
        let mass := ∑ a ∈ (Finset.Icc 1 N).filter inA,
          S * (∏ p ∈ a.primeFactors, ((p : ℝ) - 1) / ((p : ℝ) - 2)) / (a : ℝ)
        1 - 1 / 8 ≤ mass / ((Real.log 2) ^ 7 * S) ∧
          mass / ((Real.log 2) ^ 7 * S) ≤ 1 + 1 / 8 := by
  classical
  let k : ℕ := 7
  let B : ℝ := 22776 + 1 / 4
  have hk : 1 ≤ k := by decide
  have hB : 2 ≤ B := by norm_num [B]
  have hB0 : 0 < B := by linarith
  obtain ⟨C,hC,hraw⟩ := raw_bound
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog21 : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  let ε := (Real.log 2)^7 / (8 * (7 * 2^7) : ℝ)
  have he : 0 < ε := by dsimp [ε]; positivity
  have he1 : ε ≤ 1 := by
    have hp : Real.log 2 ^ 7 ≤ 1 := pow_le_one₀ hlog2.le hlog21
    dsimp [ε]; norm_num; linarith
  set c : ℝ := 2 * k * (7 : ℝ) ^ k * B with hc
  have hc0 : 0 ≤ c := by positivity
  let M := max 3 (max (4 * c ^ 2) (max (14 / ε) (Real.exp (4 * C / ε))))
  refine ⟨max 3 ⌈Real.exp M⌉₊,?_⟩
  intro N hN L P inA S hS mass
  have hN3 : 3 ≤ N := (le_max_left ..).trans hN
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hLM : M ≤ L := by
    apply (Real.le_log_iff_exp_le hNpos).2
    exact (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right 3 ⌈Real.exp M⌉₊).trans hN)
  have hL3 : 3 ≤ L := (le_max_left ..).trans hLM
  have hL1 : 1 ≤ L := by linarith
  have hL0 : 0 < L := by linarith
  have hbig : max (14 / ε) (Real.exp (4 * C / ε)) ≤ L :=
    (le_max_right ..).trans ((le_max_right ..).trans hLM)
  have h14 : 14 ≤ ε * L := by
    have := (div_le_iff₀ he).mp ((le_max_left ..).trans hbig)
    linarith
  have h4 : 4 * C ≤ ε * Real.log L := by
    have hlog := (Real.le_log_iff_exp_le hL0).2 ((le_max_right ..).trans hbig)
    linarith [(div_le_iff₀ he).mp hlog]
  have hLc : L ^ c ≤ (N : ℝ) := by
    have hsq : 2 * c ≤ Real.sqrt L := by
      have h4 : 4 * c ^ 2 ≤ L := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hLM
      rw [show 2 * c = Real.sqrt ((2 * c) ^ 2) by rw [Real.sqrt_sq (by positivity)] ]
      apply Real.sqrt_le_sqrt; nlinarith
    have hlogL : Real.log L ≤ L ^ (1 / 2 : ℝ) / (1 / 2) := Real.log_le_rpow_div hL0.le (by norm_num)
    rw [← Real.sqrt_eq_rpow] at hlogL
    have hsqrtL : Real.sqrt L * Real.sqrt L = L := Real.mul_self_sqrt hL0.le
    have hcl : c * Real.log L ≤ L := by
      have hs0 : 0 ≤ Real.sqrt L := Real.sqrt_nonneg L
      calc c * Real.log L ≤ c * (Real.sqrt L / (1 / 2)) := mul_le_mul_of_nonneg_left hlogL hc0
        _ = (2 * c) * Real.sqrt L := by ring
        _ ≤ Real.sqrt L * Real.sqrt L := mul_le_mul_of_nonneg_right hsq hs0
        _ = L := hsqrtL
    rw [Real.rpow_def_of_pos hL0]
    calc Real.exp (Real.log L * c) ≤ Real.exp L := Real.exp_le_exp.mpr (by linarith)
      _ = N := by simp only [L]; exact Real.exp_log hNpos
  set a : Fin k → ℝ := fun i => (7 : ℝ) ^ ((i : ℕ) : ℝ) * B with ha
  have ha_lo : ∀ i, B ≤ a i := by
    intro i
    have : (1 : ℝ) ≤ (7 : ℝ) ^ ((i : ℕ) : ℝ) := Real.one_le_rpow (by norm_num) (by positivity)
    simp only [ha]; nlinarith
  have ha_hi : ∀ i, a i ≤ (7 : ℝ) ^ k * B := by
    intro i
    have : (7 : ℝ) ^ ((i : ℕ) : ℝ) ≤ 7 ^ k := by
      rw [Real.rpow_natCast]; exact pow_le_pow_right₀ (by norm_num) i.isLt.le
    simp only [ha]; nlinarith
  set y : Fin k → ℝ := fun i => L ^ (a i) with hy
  have hy_ge : ∀ i, L ≤ y i := by
    intro i
    have := Real.rpow_le_rpow_of_exponent_le hL1 (show (1 : ℝ) ≤ a i by linarith [ha_lo i])
    rwa [Real.rpow_one] at this
  have hy3 : ∀ i, 3 ≤ y i := fun i => le_trans hL3 (hy_ge i)
  have hy2 : ∀ i : Fin k, L ^ (2 * (7 : ℝ) ^ ((i : ℕ) : ℝ) * B) = (y i) ^ 2 := by
    intro i
    simp only [hy, ha]
    rw [show 2 * (7 : ℝ) ^ ((i : ℕ) : ℝ) * B = ((7 : ℝ) ^ ((i : ℕ) : ℝ) * B) * 2 by ring,
      Real.rpow_mul hL0.le, Real.rpow_two]
  have hy2N : ∀ i, (y i) ^ 2 ≤ (N : ℝ) := by
    intro i
    rw [← hy2 i]
    refine le_trans (Real.rpow_le_rpow_of_exponent_le hL1 ?_) hLc
    have := ha_hi i
    have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
    have : 2 * (7 : ℝ) ^ ((i : ℕ) : ℝ) * B = 2 * a i := by simp only [ha]; ring
    rw [this, hc]; nlinarith
  have hPi : ∀ i, P i = (Finset.Icc 1 N).filter
      (fun ℓ : ℕ => ℓ.Prime ∧ ¬ (ℓ ∣ N) ∧ y i < (ℓ : ℝ) ∧ (ℓ : ℝ) ≤ (y i) ^ 2) := by
    intro i
    simp only [P]
    rw [hy2 i]
  -- single factor estimate
  set T : Fin k → ℝ := fun i => ∑ p ∈ P i, ((p : ℝ) - 1) / ((p : ℝ) - 2) / (p : ℝ) with hT
  have hTi : ∀ i, |T i - Real.log 2| ≤ ε := by
    intro i
    have h1 := kc_single N (by omega) (y i) (hy3 i) (hy2N i)
    rw [← hPi i] at h1
    have hy0 : 0 < y i := by linarith [hy3 i]
    have hlogL : 0 < Real.log L := Real.log_pos (by linarith)
    have hlogy : Real.log L ≤ Real.log (y i) := Real.log_le_log hL0 (hy_ge i)
    have hlogone : 1 ≤ Real.log (y i) := by
      apply (Real.le_log_iff_exp_le hy0).2
      exact Real.exp_one_lt_d9.le.trans (by linarith [hy3 i])
    have hysq : L ^ 2 ≤ y i := by
      change L ^ 2 ≤ L ^ (a i)
      rw [← Real.rpow_two]
      exact Real.rpow_le_rpow_of_exponent_le hL1 (hB.trans (ha_lo i))
    have ha : |raw (y i) - Real.log 2| ≤ ε / 2 := by
      apply (hraw (y i) (by linarith [hy3 i])).trans
      apply (div_le_iff₀ (hlogL.trans_le hlogy)).2
      nlinarith [mul_le_mul_of_nonneg_left hlogy he.le]
    have hb : L / (y i * Real.log (y i)) ≤ 1 / L := by
      rw [div_le_div_iff₀ (mul_pos hy0 (hlogL.trans_le hlogy)) hL0]
      nlinarith [mul_le_mul_of_nonneg_left hlogone hy0.le]
    have hd : 6 / y i ≤ 6 / L := div_le_div_of_nonneg_left (by norm_num) hL0 (hy_ge i)
    have ht : 7 / L ≤ ε / 2 := by rw [div_le_iff₀ hL0]; nlinarith
    change |T i - Real.log 2| ≤ |raw (y i) - Real.log 2| + L / (y i * Real.log (y i)) + 6 / y i at h1
    linarith [show (1 : ℝ) / L + 6 / L = 7 / L by ring]
  -- the combinatorial identity
  have hPprime : ∀ i, ∀ p ∈ P i, p.Prime := by
    intro i p hp; exact (Finset.mem_filter.mp hp).2.1
  have hPlt : ∀ i j : Fin k, (i : ℕ) < j → Disjoint (P i) (P j) := by
    intro i j hij
    rw [Finset.disjoint_left]
    intro p hpi hpj
    rw [hPi i] at hpi
    rw [hPi j] at hpj
    have h1 := (Finset.mem_filter.mp hpi).2.2.2.2
    have h2 := (Finset.mem_filter.mp hpj).2.2.2.1
    have h3 : (y i) ^ 2 ≤ y j := by
      rw [← hy2 i]
      simp only [hy, ha]
      apply Real.rpow_le_rpow_of_exponent_le hL1
      rw [Real.rpow_natCast, Real.rpow_natCast]
      have : (7 : ℝ) ^ ((i : ℕ) + 1) ≤ 7 ^ (j : ℕ) := pow_le_pow_right₀ (by norm_num) hij
      rw [pow_succ] at this
      have h7 : (0 : ℝ) ≤ 7 ^ (i : ℕ) := by positivity
      nlinarith
    linarith
  have hdisj : ∀ i j, i ≠ j → Disjoint (P i) (P j) := by
    intro i j hij
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with h | h
    · exact hPlt i j h
    · exact (hPlt j i h).symm
  have hbound : ∀ f ∈ Fintype.piFinset P, ∏ i, f i ≤ N := by
    intro f hf
    have hfi : ∀ i, (f i : ℝ) ≤ L ^ (2 * a i) := by
      intro i
      have hm := Fintype.mem_piFinset.mp hf i
      have := (Finset.mem_filter.mp hm).2.2.2.2
      have e2 : 2 * (7 : ℝ) ^ ((i : ℕ) : ℝ) * B = 2 * a i := by simp only [ha]; ring
      rwa [e2] at this
    have hprod : ((∏ i, f i : ℕ) : ℝ) ≤ L ^ (∑ i, 2 * a i) := by
      rw [Real.rpow_sum_of_pos hL0, Nat.cast_prod]
      exact Finset.prod_le_prod₀ (fun i _ => Nat.cast_nonneg _) (fun i _ => hfi i)
    have hsum : ∑ i : Fin k, 2 * a i ≤ c := by
      calc ∑ i : Fin k, 2 * a i ≤ ∑ _i : Fin k, 2 * ((7 : ℝ) ^ k * B) :=
            Finset.sum_le_sum (fun i _ => by linarith [ha_hi i])
        _ = c := by simp [hc]; ring
    have := hprod.trans ((Real.rpow_le_rpow_of_exponent_le hL1 hsum).trans hLc)
    exact_mod_cast this
  have hcomb := kc_comb k N P hPprime hdisj hbound
    (fun a => S * (∏ p ∈ a.primeFactors, ((p : ℝ) - 1) / ((p : ℝ) - 2)) / (a : ℝ))
  have hsumeq : (∑ a ∈ (Finset.Icc 1 N).filter inA, S * (∏ p ∈ a.primeFactors, ((p : ℝ) - 1) / ((p : ℝ) - 2)) / (a : ℝ))
      = S * ∏ i, T i := by
    rw [show (Finset.Icc 1 N).filter inA = (Finset.Icc 1 N).filter (fun a : ℕ => Squarefree a ∧ a.primeFactors.card = k ∧
        ∀ i : Fin k, ((a.primeFactors.filter (fun ℓ => ℓ ∈ P i)).card = 1)) from rfl, hcomb]
    have hinj : ∀ f ∈ Fintype.piFinset P, Function.Injective f := by
      intro f hf i j hij
      by_contra hne
      have hi := Fintype.mem_piFinset.mp hf i
      have hj := Fintype.mem_piFinset.mp hf j
      rw [hij] at hi
      exact Finset.disjoint_left.mp (hdisj i j hne) hi hj
    rw [Finset.sum_congr rfl (fun f hf => kc_eval k f (hinj f hf)
      (fun i => hPprime i (f i) (Fintype.mem_piFinset.mp hf i)) S)]
    rw [← Finset.mul_sum]
    congr 1
    simp only [hT]
    rw [Finset.prod_univ_sum]
  have hp := kc_prodpert (Real.log 2) ε hlog2.le hlog21 he.le he1 k T hTi
  change |∏ i, T i - (Real.log 2)^7| ≤ (7 * 2^7 : ℝ) * ε at hp
  have hp' : |∏ i, T i - (Real.log 2)^7| ≤ (Real.log 2)^7 / 8 := by
    simpa only [ε, show ∀ z : ℝ, (7 * 2^7 : ℝ) * (z / (8*(7*2^7))) = z/8 by intro z; ring] using hp
  have hm : mass = S * ∏ i, T i := hsumeq
  rw [hm]
  have hlogpow : 0 < Real.log 2 ^ 7 := pow_pos hlog2 7
  have hr : S * (∏ i, T i) / (Real.log 2 ^ 7 * S) = (∏ i, T i) / Real.log 2 ^ 7 := by field_simp
  rw [hr, le_div_iff₀ hlogpow, div_le_iff₀ hlogpow]
  constructor <;> linarith [(abs_le.mp hp').1, (abs_le.mp hp').2]

end GoldbachRadicalExtension.SevenMass

/- Adapted from the verified Vaughan closure and endpoint of KcTargetThm113Powers
at project revision ad2e3d3.  The radical bound is used to exclude the large
prime cofactor q from the prime factors of N. -/

namespace GoldbachRadicalExtension

open Finset Filter ArithmeticFunction GoldbachPreparation GoldbachPowers113 KcThm26
open GoldbachPreparation.TypeIWeights GoldbachPreparation.TypeIMain
open GoldbachPreparation.TypeIBrun GoldbachPreparation.TypeICenter GoldbachPreparation.TypeICombined
open GoldbachPreparation.VaughanClosure GoldbachPreparation.VaughanEndpoint
open KcOmegaTargetModmV2.PrincipalMuPhi KcOmegaTargetModmV2.PrincipalRoughBounds
open KcOmegaTargetModmV2.PrincipalMuPhiRough
open scoped Classical ArithmeticFunction.Moebius

noncomputable section

def Rad (N : ℕ) : Prop :=
  ((N.primeFactors.prod id : ℕ) : ℝ) ≤ (⌊Real.exp ((Real.log (N:ℝ)) ^ (4/5:ℝ))⌋₊ : ℝ)

theorem F_coprime (D : ℝ) :
    ∀ᶠ N : ℕ in atTop, ∀ fam : Finset ℕ,
    Rad N →
    (∀ a ∈ fam, 0<a ∧ a.Coprime N ∧ (a:ℝ) ≤ (Real.log N)^D) →
    ∀ v : ℕ, primeCenterF N fam v ≠ 0 → v.Coprime N := by
  filter_upwards [large_q (4/5) D (by norm_num), eventually_ge_atTop (1:ℕ)] with N hq hN
  intro fam hrad hf v hF
  unfold Rad at hrad
  obtain ⟨⟨vl,vu⟩,a,ham,had,qp⟩ := F_support hF
  obtain ⟨apos,ac,asize⟩ := hf a ham
  let q := (N-v)/a
  have eq : a*q=N-v := Nat.mul_div_cancel' had
  have vn : v≤N := by omega
  have ql : N ≤ 4*(a*q) := by omega
  have bound := hq a q asize ql
  have qn : ¬ q ∣ N := by
    intro qd
    have mem : q ∈ N.primeFactors := Nat.mem_primeFactors.mpr ⟨qp,qd,by omega⟩
    have rd : q ∣ N.primeFactors.prod id := Finset.dvd_prod_of_mem id mem
    have rp : 0 < N.primeFactors.prod id := Finset.prod_pos (fun p hp => (Nat.prime_of_mem_primeFactors hp).pos)
    have low : (q:ℝ) ≤ (N.primeFactors.prod id:ℕ) := by exact_mod_cast Nat.le_of_dvd rp rd
    exact (not_lt_of_ge (low.trans hrad)) (by exact_mod_cast bound)
  apply Nat.coprime_of_dvd
  intro p pp pd pn
  have d : p∣a*q := eq ▸ Nat.dvd_sub pn pd
  rcases pp.dvd_mul.mp d with pa|pq
  · exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨p,pp,pa,pn⟩) ac
  · have eqp : p=q := (Nat.prime_dvd_prime_iff_eq pp qp).mp pq
    exact qn (eqp ▸ pn)

theorem comparison (ζ A D : ℝ) (hζ : 0<ζ) (hζ1 : ζ<1) (hA : 0<A) (hD : 0≤D) :
    ∃ C : ℝ, 0<C ∧ ∀ᶠ N : ℕ in atTop, let L := Real.log (N:ℝ)
      let Z := ⌊Real.exp (L^ζ)⌋₊
      ∀ fam : Finset ℕ, Even N → Rad N →
      (∀ a ∈ fam, 0<a ∧ a.Coprime N ∧ (a:ℝ)≤L^D) →
      finiteMain N fam-finiteMang N fam ≤ C*N*L^(-A)*(∑ a ∈ fam, 1/(a:ℝ)) - remaining N Z fam := by
  obtain ⟨C,hC,rows⟩ := prime_F_typeI ζ A D hζ hζ1 hA hD
  have gr := (tendsto_rpow_atTop (by norm_num : (0:ℝ)<3/5)).comp tendsto_natCast_atTop_atTop
  refine ⟨C+1,by positivity,?_⟩
  filter_upwards [rows,discarded_rows ζ A D hζ hζ1.le hA.le hD,GoldbachRadicalExtension.F_coprime D,
    gr.eventually_gt_atTop 4,eventually_ge_atTop (1:ℕ)] with N hrow hdeg hcop h4 hN
  dsimp only
  intro fam he hr ha
  let L := Real.log (N:ℝ)
  let Z := ⌊Real.exp (L^ζ)⌋₊
  have np : (0:ℝ)<N := by exact_mod_cast hN
  have scale : (N:ℝ)^(3/5:ℝ)*(N:ℝ)^(2/5:ℝ)=N := by rw [← Real.rpow_add np]; norm_num
  change (4:ℝ)<(N:ℝ)^(3/5:ℝ) at h4
  have cut : 4*Vcut N<N := by
    have lim := (mul_lt_mul_of_pos_right h4 (Real.rpow_pos_of_pos np (2/5:ℝ))).trans_eq scale
    exact_mod_cast (mul_le_mul_of_nonneg_left (Nat.floor_le (by positivity) :
        (Vcut N:ℝ) ≤ (N:ℝ)^(2/5:ℝ)) (by norm_num : (0:ℝ)≤4)).trans_lt lim
  have id := signed_decomposition N Z (Ucut N) (Vcut N) fam (fun v hv =>
    ⟨hcop fam hr ha v hv, by have := (F_support hv).1.1; omega⟩)
  have row := (abs_le.mp (hrow fam he ha)).1
  have deg := (abs_le.mp (hdeg fam (Ucut N) (Vcut N) (fun a hm => ⟨(ha a hm).1,(ha a hm).2.2⟩))).2
  have sampleB := main_le_sample hN fam (fun a hm => (ha a hm).1)
  have upper := dominate_mang N fam Z
  unfold remaining
  change _ ≤ (C+1)*N*L^(-A)*(∑ a ∈ fam, 1/(a:ℝ))-_
  dsimp only [L,Z] at *
  linarith only [id,row,deg,sampleB,upper]

theorem comparison_margin (ζ D ε : ℝ) (hζ : 0<ζ) (hζ1 : ζ<1) (hD : 0≤D) (hε : 0<ε) :
    ∀ᶠ N : ℕ in atTop, let L := Real.log (N:ℝ)
      let Z := ⌊Real.exp (L^ζ)⌋₊
      ∀ fam : Finset ℕ, Even N → Rad N →
      (∀ a ∈ fam, 0<a ∧ a.Coprime N ∧ (a:ℝ)≤L^D) →
      finiteMain N fam-finiteMang N fam ≤ ε*N*massWeight N fam - remaining N Z fam := by
  obtain ⟨C,hC,h⟩ := GoldbachRadicalExtension.comparison ζ 1 D hζ hζ1 zero_lt_one hD
  have gr := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have cp : 0 < ε*(2*C2) := by positivity [C2_pos]
  filter_upwards [h,gr.eventually_ge_atTop (C/(ε*(2*C2))),gr.eventually_gt_atTop 0] with N hh hc hl
  dsimp only
  intro fam he hr ha
  let L := Real.log (N:ℝ)
  let V := ∑ a ∈ fam, 1/(a:ℝ)
  have vp : 0≤V := Finset.sum_nonneg (fun _ _ => by positivity)
  change 0<L at hl
  have coef : C/L ≤ ε*(2*C2) := (div_le_iff₀ hl).mpr
    ((div_le_iff₀ cp).mp hc |>.trans_eq (mul_comm ..))
  have e := hh fam he hr ha
  apply e.trans
  apply sub_le_sub_right
  change C*N*L^(-(1:ℝ))*V ≤ ε*N*massWeight N fam
  rw [Real.rpow_neg_one]
  calc _ = N*(C/L)*V := by ring
       _ ≤ N*(ε*(2*C2))*V := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left coef (Nat.cast_nonneg _)) vp
       _ = (ε*N)*((2*C2)*V) := by ring
       _ ≤ _ := mul_le_mul_of_nonneg_left (reciprocal_mass ..) (by positivity)

theorem comparison_of_remainder (fam : ℕ → Finset ℕ)
    (hfam : ∀ᶠ N : ℕ in atTop, ∀ a ∈ fam N, 0<a ∧ a.Coprime N ∧ (a:ℝ)≤(Real.log (N:ℝ))^(6300000000:ℝ))
    (hrs : ∀ᶠ N : ℕ in atTop, Even N → Rad N →
      |remaining N ⌊Real.exp ((Real.log (N:ℝ))^(99/100:ℝ))⌋₊ (fam N)| ≤ (N:ℝ)/16*massWeight N (fam N)) :
    ∃ T : ℕ, ∀ N ≥ T, Even N → Rad N →
      finiteMain N (fam N)-finiteMang N (fam N) ≤ (N:ℝ)/8*massWeight N (fam N) := by
  apply eventually_atTop.mp
  filter_upwards [hfam,hrs,GoldbachRadicalExtension.comparison_margin (99/100:ℝ) 6300000000 (1/16) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)] with N ha hR h
  intro he hr
  have p := h (fam N) he hr ha
  have q := (abs_le.mp (hR he hr)).1
  linarith only [p,q]

theorem remainder_small (hmo : sevenMoment) (ε : ℝ) (hε : 0<ε) :
    ∀ᶠ N : ℕ in atTop, ∀ fam : Finset ℕ,
    (∀ a, a ∈ fam ↔ (1≤a ∧ a≤N) ∧ InA N 7 (markLam N) a) →
    (∀ a ∈ fam, 0<a ∧ a.Coprime N ∧ (a:ℝ)≤(Real.log N)^(6300000000:ℝ)) →
    Rad N →
    |remaining N ⌊sharpCut N⌋₊ fam| ≤ ε*N := by
  obtain ⟨C,hC,global⟩ := TypeIIBoxes.center_sum_of_moment hmo
  have gr := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  have pow := (tendsto_rpow_atTop (by norm_num : (0:ℝ)<9/100)).comp gr
  filter_upwards [global,GoldbachRadicalExtension.F_coprime 6300000000,pow.eventually_ge_atTop (C/ε),gr.eventually_gt_atTop 0,
    eventually_ge_atTop (1:ℕ)] with N bound cop hheight hl hN
  intro fam hf hs hrad
  have hg (n : ℕ) (hn : n≤N) : ‖betaTail N n‖ ≤ Real.log N := by
    rcases n.eq_zero_or_pos with rfl|hn'
    · simp [betaTail,tail,Real.log_natCast_nonneg]
    · exact betaTail_bound hn hn'
  have h := bound (betaTail N) hg
  have re : (remaining N ⌊sharpCut N⌋₊ fam:ℂ) =
      ∑ d ∈ Ioc (Ucut N) N, ∑ r ∈ Ioc (Vcut N) N,
        TypeIIBoxes.centerBoxTerm N (Ucut N) N (Vcut N) N (betaTail N) primeLog d r := by
    unfold remaining
    simp only [Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun d hd => Finset.sum_congr rfl fun r hr => ?_
    exact tailTerm_eq_boxTerm fam hf (cop fam hrad hs) hd hr
  rw [← re,Complex.norm_real,Real.norm_eq_abs] at h
  apply h.trans
  let L := Real.log (N:ℝ)
  change 0<L at hl
  change C/ε ≤ L^(9/100:ℝ) at hheight
  have coef : C/L^(9/100:ℝ) ≤ ε :=
    (div_le_iff₀ (Real.rpow_pos_of_pos hl _)).mpr (((div_le_iff₀ hε).mp hheight).trans_eq (mul_comm ..))
  change C*N*L^(-(9/100):ℝ) ≤ _
  rw [Real.rpow_neg hl.le]
  calc _ = (C/L^(9/100:ℝ))*N := by ring
       _ ≤ _ := mul_le_mul_of_nonneg_right coef (Nat.cast_nonneg _)

theorem seven_comparison (hmo : sevenMoment) (fam : ℕ → Finset ℕ)
    (hf : ∀ᶠ N : ℕ in atTop, ∀ a, a∈fam N ↔ (1≤a ∧ a≤N) ∧ InA N 7 (markLam N) a)
    (hs : ∀ᶠ N : ℕ in atTop, ∀ a∈fam N, 0<a ∧ a.Coprime N ∧ (a:ℝ)≤(Real.log N)^(6300000000:ℝ))
    (mass : ∃ c : ℝ, 0<c ∧ ∀ᶠ N : ℕ in atTop, Even N → c ≤ massWeight N (fam N)) :
    ∃ T : ℕ, ∀ N ≥ T, Even N → Rad N →
      finiteMain N (fam N)-finiteMang N (fam N) ≤ (N:ℝ)/8*massWeight N (fam N) := by
  obtain ⟨c,hc,hm⟩ := mass
  apply GoldbachRadicalExtension.comparison_of_remainder fam hs
  filter_upwards [hf,hs,hm,GoldbachRadicalExtension.remainder_small hmo (c/16) (by positivity)] with N hF hS hM hr
  intro he rad
  have e := hr (fam N) hF hS rad
  exact e.trans (by have := mul_le_mul_of_nonneg_left (hM he) (show 0≤(N:ℝ)/16 by positivity); linarith)

end
end GoldbachRadicalExtension

/- The counting, prime-power error and seven-factor extraction below are adapted from
   KcTargetThm113Powers by adnxuic at Git revision ad2e3d36e3e9bc50a7807587162a6765911a4312. The generalized endpoint is used
   throughout under the explicit radical cutoff. -/
namespace GoldbachRadicalExtension
open GoldbachPowers113

private abbrev SevenPrimeRepresentation (N : ℕ) : Prop :=
  ∃ (p q : ℕ) (r : Fin 7 → ℕ),
    Nat.Prime p ∧ Nat.Prime q ∧ (∀ i : Fin 7, Nat.Prime (r i)) ∧ Function.Injective r ∧
    (∏ i : Fin 7, (r i : ℝ)) ≤ (Real.log (N : ℝ)) ^ (6300000000 : ℝ) ∧
    N = p + (∏ i : Fin 7, r i) * q

private theorem seven_factors (a : ℕ) (hs : Squarefree a) (hc : a.primeFactors.card = 7) :
    ∃ r : Fin 7 → ℕ, (∀ i, Nat.Prime (r i)) ∧ Function.Injective r ∧
      (∏ i, r i) = a := by
  classical
  let e : Fin 7 ≃ ↥a.primeFactors := (Fintype.equivFinOfCardEq (by simpa using hc)).symm
  refine ⟨fun i => (e i : ℕ), fun i => Nat.prime_of_mem_primeFactors (e i).property,
    Subtype.val_injective.comp e.injective, ?_⟩
  calc
    (∏ i, (e i : ℕ)) = ∏ u : ↥a.primeFactors, (u : ℕ) :=
      e.prod_comp fun u => (u : ℕ)
    _ = ∏ u ∈ a.primeFactors, u := Finset.prod_coe_sort a.primeFactors id
    _ = a := Nat.prod_primeFactors_of_squarefree hs

private theorem of_positive_weighted_count (N : ℕ) (A : Finset ℕ) (x y : ℝ)
    (hs : ∀ a ∈ A, Squarefree a) (hc : ∀ a ∈ A, a.primeFactors.card = 7)
    (hb : ∀ a ∈ A, (a : ℝ) ≤ (Real.log (N : ℝ)) ^ (6300000000 : ℝ))
    (hpos : 0 < ∑ a ∈ A, ∑ p ∈ (Finset.Icc 1 N).filter (fun p =>
      Nat.Prime p ∧ x ≤ (p : ℝ) ∧ (p : ℝ) ≤ y ∧ a ∣ (N - p) ∧
      Nat.Prime ((N - p) / a)), Real.log (p : ℝ) * Real.log (((N - p) / a : ℕ) : ℝ)) :
    ∃ (p q : ℕ) (r : Fin 7 → ℕ), Nat.Prime p ∧ Nat.Prime q ∧
      (∀ i, Nat.Prime (r i)) ∧ Function.Injective r ∧
      (∏ i, (r i : ℝ)) ≤ (Real.log (N : ℝ)) ^ (6300000000 : ℝ) ∧
      N = p + (∏ i, r i) * q := by
  classical
  obtain ⟨a, ha, hsum⟩ := Finset.exists_ne_zero_of_sum_ne_zero hpos.ne'
  obtain ⟨p, hp, _⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsum
  obtain ⟨hpI, hp', _, _, hd, hq⟩ := Finset.mem_filter.mp hp
  obtain ⟨r, hr, hi, hprod⟩ := seven_factors a (hs a ha) (hc a ha)
  refine ⟨p, (N - p) / a, r, hp', hq, hr, hi, ?_, ?_⟩
  · rw [← Nat.cast_prod, hprod]
    exact hb a ha
  · rw [hprod, Nat.mul_div_cancel' hd, Nat.add_sub_of_le (Finset.mem_Icc.mp hpI).2]

-- Seven upper endpoints in the geometric sequence of prime ranges.
private theorem seven_range_exponent :
    (∑ i : Fin 7, 2 * (7 : ℝ) ^ (i : ℕ) * (22776 + 1 / 4 : ℝ)) ≤ 6300000000 := by
  norm_num [Fin.sum_univ_succ, Fin.val_succ]

private theorem seven_range_product_bound {L B : ℝ} (hL : 1 ≤ L)
    (hB : B ≤ 22776 + 1 / 4) (r : Fin 7 → ℕ)
    (hr : ∀ i, (r i : ℝ) ≤ L ^ (2 * (7 : ℝ) ^ (i : ℕ) * B)) :
    (∏ i, (r i : ℝ)) ≤ L ^ (6300000000 : ℝ) := by
  calc
    _ ≤ ∏ i : Fin 7, L ^ (2 * (7 : ℝ) ^ (i : ℕ) * B) :=
      Finset.prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) (fun i _ => hr i)
    _ = L ^ (∑ i : Fin 7, 2 * (7 : ℝ) ^ (i : ℕ) * B) := by
      rw [Real.rpow_sum_of_pos (by linarith : 0 < L)]
    _ ≤ _ := by
      apply Real.rpow_le_rpow_of_exponent_le hL
      refine le_trans (Finset.sum_le_sum (fun i _ => ?_)) seven_range_exponent
      exact mul_le_mul_of_nonneg_left hB (by positivity)

private theorem range_lt_of_index_lt {L B : ℝ} (hL : 1 < L) (hB : 0 < B)
    {i j : Fin 7} (hij : i < j) :
    L ^ (2 * (7 : ℝ) ^ (i : ℕ) * B) < L ^ ((7 : ℝ) ^ (j : ℕ) * B) := by
  apply (Real.rpow_lt_rpow_left_iff hL).2
  apply mul_lt_mul_of_pos_right _ hB
  have hi : (i : ℕ) + 1 ≤ (j : ℕ) := hij
  calc
    2 * (7 : ℝ) ^ (i : ℕ) < (7 : ℝ) ^ ((i : ℕ) + 1) := by
      rw [pow_succ]
      linarith [show 0 < (7 : ℝ) ^ (i : ℕ) by positivity]
    _ ≤ _ := pow_le_pow_right₀ (by norm_num) hi

-- Each marked band contributes one factor; no factor can occur in two bands.
private theorem multiplier_bound_of_marked_factors {N a : ℕ} {B : ℝ}
    (hL : 1 < Real.log (N : ℝ)) (hB : 0 < B) (hBmax : B ≤ 22776 + 1 / 4)
    (hs : Squarefree a) (hc : a.primeFactors.card = 7)
    (marks : ∀ i : Fin 7, ∃ p ∈ a.primeFactors,
      (Real.log (N : ℝ)) ^ ((7 : ℝ) ^ (i : ℕ) * B) < (p : ℝ) ∧
      (p : ℝ) ≤ (Real.log (N : ℝ)) ^ (2 * (7 : ℝ) ^ (i : ℕ) * B)) :
    (a : ℝ) ≤ (Real.log (N : ℝ)) ^ (6300000000 : ℝ) := by
  classical
  choose r hmem hlo hhi using marks
  have hmono : StrictMono r := by
    intro i j hij
    exact_mod_cast (hhi i).trans_lt ((range_lt_of_index_lt hL hB hij).trans (hlo j))
  let e : Fin 7 ↪ ℕ := ⟨r, hmono.injective⟩
  have he : Finset.univ.map e = a.primeFactors := by
    apply Finset.eq_of_subset_of_card_le
    · intro p hp
      obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hp
      exact hmem i
    · simp [hc]
  have hprod : (∏ i : Fin 7, r i) = a := by
    have H := Nat.prod_primeFactors_of_squarefree hs
    rw [← he, Finset.prod_map] at H
    simpa [e] using H
  have bound := seven_range_product_bound hL.le hBmax r hhi
  rwa [← Nat.cast_prod, hprod] at bound

private noncomputable def twinFactor (p : ℕ) : ℝ :=
  if p.Prime ∧ 2 < p then 1 - 1 / ((p : ℝ) - 1) ^ 2 else 1

private theorem twinProduct_pos : 0 < ∏' p : ℕ, twinFactor p := by
  let f (p : ℕ) : ℝ := if p.Prime ∧ 2 < p then 1 / ((p : ℝ) - 1) ^ 2 else 0
  have hf : Summable f := by
    have major := (Real.summable_one_div_nat_add_rpow (-1) 2).2 (by norm_num)
    refine Summable.of_nonneg_of_le ?_ ?_ major
    · intro p
      unfold f
      split_ifs <;> positivity
    · intro p
      simp only [Real.rpow_two, sq_abs, ← sub_eq_add_neg]
      unfold f
      split_ifs <;> first | exact le_rfl | positivity
  have hfactor (p : ℕ) : twinFactor p = 1 + -f p := by
    simp only [twinFactor, f]
    split_ifs <;> ring
  have hpos (p : ℕ) : 0 < twinFactor p := by
    unfold twinFactor
    split_ifs with h
    · have hp : (3 : ℝ) ≤ p := by exact_mod_cast h.2
      have hsq : 1 < ((p : ℝ) - 1) ^ 2 := by nlinarith
      exact sub_pos.mpr ((div_lt_one (by linarith)).2 hsq)
    · norm_num
  rw [← Real.rexp_tsum_eq_tprod hpos]
  · exact Real.exp_pos _
  · simpa only [hfactor] using Real.summable_log_one_add_of_summable hf.neg

private noncomputable def singularSeries (N : ℕ) : ℝ :=
  2 * (∏' p : ℕ, twinFactor p) *
    ∏ p ∈ N.primeFactors.filter (2 < ·), ((p : ℝ) - 1) / ((p : ℝ) - 2)

private theorem singularSeries_pos (N : ℕ) : 0 < singularSeries N := by
  unfold singularSeries
  refine mul_pos (mul_pos (by norm_num) twinProduct_pos) (Finset.prod_pos fun p hp => ?_)
  have h : (2 : ℝ) < p := by exact_mod_cast (Finset.mem_filter.mp hp).2
  exact div_pos (by linarith) (by linarith)

private def band (N : ℕ) (i : Fin 7) (p : ℕ) : Prop :=
  p.Prime ∧ ¬p ∣ N ∧
    (Real.log (N : ℝ)) ^ ((7 : ℝ) ^ ((i : ℕ) : ℝ) * (22776 + 1 / 4 : ℝ)) < (p : ℝ) ∧
    (p : ℝ) ≤ (Real.log (N : ℝ)) ^ (2 * (7 : ℝ) ^ ((i : ℕ) : ℝ) * (22776 + 1 / 4 : ℝ))

private noncomputable def markedPrimes (N : ℕ) (i : Fin 7) : Finset ℕ := by
  classical
  exact (Finset.Icc 1 N).filter (band N i)

private noncomputable def family (N : ℕ) : Finset ℕ := by
  classical
  exact (Finset.Icc 1 N).filter fun a =>
    Squarefree a ∧ a.primeFactors.card = 7 ∧
    ∀ i : Fin 7, (a.primeFactors.filter (· ∈ markedPrimes N i)).card = 1

private noncomputable def count (N : ℕ) : ℝ := by
  classical
  exact ∑ a ∈ family N, ∑ p ∈ (Finset.Icc 1 N).filter (fun p =>
    Nat.Prime p ∧ (N : ℝ) / 4 ≤ p ∧ (p : ℝ) ≤ 3 * N / 4 ∧ a ∣ (N - p) ∧
      Nat.Prime ((N - p) / a)),
      Real.log (p : ℝ) * Real.log (((N - p) / a : ℕ) : ℝ)

private theorem family_bound {N a : ℕ} (hL : 1 < Real.log (N : ℝ))
    (ha : a ∈ family N) : (a : ℝ) ≤ (Real.log (N : ℝ)) ^ (6300000000 : ℝ) := by
  classical
  obtain ⟨_, hs, hc, marks⟩ := Finset.mem_filter.mp ha
  apply multiplier_bound_of_marked_factors (B := (22776 + 1 / 4 : ℝ)) hL
    (by norm_num) le_rfl hs hc
  intro i
  have hcard := marks i
  obtain ⟨p, hp⟩ := Finset.card_pos.mp
    (show 0 < (a.primeFactors.filter (· ∈ markedPrimes N i)).card by omega)
  obtain ⟨hp, hm⟩ := Finset.mem_filter.mp hp
  have hb : band N i p := (Finset.mem_filter.mp hm).2
  exact ⟨p, hp, by simpa only [Real.rpow_natCast] using hb.2.2⟩

private theorem marked_eq {N : ℕ} (hL : 0<Real.log (N:ℝ)) (i : Fin 7) :
    markedPrimes N i = KcThm26.markSet N 7 (markLam N) i := by
  classical
  let L := Real.log (N:ℝ)
  have lo : Real.exp (markLam N (i.val+1)) = L^((7:ℝ)^((i.val:ℕ):ℝ)*(22776+1/4:ℝ)) := by
    rw [Real.rpow_natCast,Real.rpow_def_of_pos hL]
    simp only [markLam,Nat.add_sub_cancel]
    congr 1; ring
  have hi : Real.exp (2*markLam N (i.val+1)) = L^(2*(7:ℝ)^((i.val:ℕ):ℝ)*(22776+1/4:ℝ)) := by
    rw [Real.rpow_natCast,Real.rpow_def_of_pos hL]
    simp only [markLam,Nat.add_sub_cancel]
    congr 1; ring
  ext p
  simp only [markedPrimes,Finset.mem_filter,band,KcThm26.markSet,lo,hi,L]

private theorem family_mem {N a : ℕ} (hL : 0<Real.log (N:ℝ)) :
    a ∈ family N ↔ (1≤a ∧ a≤N) ∧ KcThm26.InA N 7 (markLam N) a := by
  classical
  simp only [family,Finset.mem_filter,Finset.mem_Icc,KcThm26.InA,marked_eq hL]

private theorem family_coprime {N a : ℕ} (hL : 1<Real.log (N:ℝ)) (ha : a∈family N) : a.Coprime N := by
  classical
  obtain ⟨ha0,_,hc,marks⟩ := Finset.mem_filter.mp ha
  have hall (i : Fin 7) : ∃ p ∈ a.primeFactors, band N i p := by
    have hi := marks i
    obtain ⟨p,hp⟩ := Finset.card_pos.mp (show 0<(a.primeFactors.filter (· ∈ markedPrimes N i)).card by omega)
    have h := Finset.mem_filter.mp hp
    exact ⟨p,h.1,(Finset.mem_filter.mp h.2).2⟩
  choose r hmem hr using hall
  have rmono : StrictMono r := by
    intro i j hij
    have h := range_lt_of_index_lt hL (by norm_num : (0:ℝ)<22776+1/4) hij
    simp only [band,Real.rpow_natCast] at hr
    exact_mod_cast ((hr i).2.2.2.trans_lt (h.trans (hr j).2.2.1))
  let e : Fin 7 ↪ ℕ := ⟨r,rmono.injective⟩
  have he : Finset.univ.map e = a.primeFactors := by
    apply Finset.eq_of_subset_of_card_le
    · intro p hp
      obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp hp
      exact hmem i
    · simp [hc]
  apply Nat.coprime_of_dvd
  intro p hp hpa hpN
  have he' : p∈a.primeFactors := Nat.mem_primeFactors.mpr ⟨hp,hpa,by have := (Finset.mem_Icc.mp ha0).1; omega⟩
  rw [←he] at he'
  obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp he'
  exact (hr i).2.1 hpN

private theorem representation_of_count_pos (N : ℕ) (hL : 1 < Real.log (N : ℝ))
    (hcount : 0 < count N) : SevenPrimeRepresentation N := by
  classical
  apply of_positive_weighted_count N (family N) ((N : ℝ) / 4) (3 * (N : ℝ) / 4) _ _ _ hcount
  · intro a ha
    exact (Finset.mem_filter.mp ha).2.1
  · intro a ha
    exact (Finset.mem_filter.mp ha).2.2.1
  · exact fun a ha => family_bound hL ha


open Finset Filter

private noncomputable abbrev mang (n : ℕ) : ℝ := ArithmeticFunction.vonMangoldt n

private noncomputable def badMang (n : ℕ) : ℝ :=
  if n.Prime then 0 else mang n

private theorem badMang_nonneg (n : ℕ) : 0 ≤ badMang n := by
  unfold badMang
  split_ifs <;> first | exact le_rfl | exact ArithmeticFunction.vonMangoldt_nonneg

private theorem badMang_sum_le (N : ℕ) (hN : 1 ≤ N) :
    ∑ n ∈ Icc 0 N, badMang n ≤ 2 * Real.sqrt N * Real.log N := by
  have h1 := Chebyshev.psi_sub_theta_eq_sum_not_prime (N : ℝ)
  have h2 := Chebyshev.psi_sub_theta_le (x := (N : ℝ)) (by exact_mod_cast hN)
  rw [Nat.floor_natCast] at h1
  have hd : Icc 0 N = insert 0 (Ioc 0 N) := by ext n; simp
  rw [hd, Finset.sum_insert (by simp)]
  simp only [badMang, Nat.not_prime_zero, ↓reduceIte, ArithmeticFunction.map_zero, zero_add]
  simp_rw [← ite_not (Nat.Prime _) (mang _) 0]
  rw [← Finset.sum_filter]
  linarith

private theorem mang_le_log_of_le {n N : ℕ} (hne : n ≤ N) (hN : 1 ≤ N) :
    mang n ≤ Real.log N := by
  rcases n.eq_zero_or_pos with rfl | hn
  · simpa using Real.log_nonneg (by exact_mod_cast hN : 1 ≤ (N : ℝ))
  exact ArithmeticFunction.vonMangoldt_le_log.trans
    (Real.log_le_log (by exact_mod_cast hn) (by exact_mod_cast hne))

private theorem mang_pair_le {p q N : ℕ} (hN : 1 ≤ N) (hp : p ≤ N) (hq : q ≤ N) :
    mang p * mang q ≤
      (if p.Prime ∧ q.Prime then Real.log p * Real.log q else 0) +
      Real.log N * badMang p + Real.log N * badMang q := by
  have hl := Real.log_nonneg (by exact_mod_cast hN : 1 ≤ (N : ℝ))
  have h₁ := mul_le_mul_of_nonneg_left (mang_le_log_of_le hq hN)
    (ArithmeticFunction.vonMangoldt_nonneg (n := p))
  have h₂ := mul_le_mul_of_nonneg_right (mang_le_log_of_le hp hN)
    (ArithmeticFunction.vonMangoldt_nonneg (n := q))
  by_cases a : p.Prime <;> by_cases b : q.Prime
  · simp [a, b, badMang, mang, ArithmeticFunction.vonMangoldt_apply_prime]
  · simpa [a, b, badMang] using h₂
  · simpa [a, b, badMang, mul_comm] using h₁
  · have := mul_nonneg hl (ArithmeticFunction.vonMangoldt_nonneg (n := q))
    simp only [badMang, a, b, false_and, ↓reduceIte, zero_add]
    linarith [mul_comm (mang p) (Real.log N)]

private theorem prime_power_loss (N a : ℕ) (hN : 1 ≤ N) (I : Finset ℕ)
    (hI : ∀ p ∈ I, p ≤ N ∧ a ∣ (N-p)) :
    ∑ p ∈ I, mang p * mang ((N-p)/a) ≤
      (∑ p ∈ I.filter (fun p => p.Prime ∧ ((N-p)/a).Prime),
        Real.log p * Real.log ((N-p)/a : ℕ)) + 4 * Real.sqrt N * (Real.log N)^2 := by
  classical
  let q (p : ℕ) := (N-p)/a
  have hq (p : ℕ) : q p ≤ N := (Nat.div_le_self ..).trans (Nat.sub_le ..)
  have inj : Set.InjOn q ↑I := by
    intro p hp t ht he
    have hp' := hI p hp
    have ht' := hI t ht
    have he' := congrArg (fun x : ℕ => x * a) he
    simp only [q, Nat.div_mul_cancel hp'.2, Nat.div_mul_cancel ht'.2] at he'
    omega
  have sum_bound (J : Finset ℕ) (hJ : ∀ p ∈ J, p ≤ N) :
      ∑ p ∈ J, badMang p ≤ 2 * Real.sqrt N * Real.log N :=
    (Finset.sum_le_sum_of_subset_of_nonneg
      (fun p hp => Finset.mem_Icc.mpr ⟨Nat.zero_le _, hJ p hp⟩)
      (fun p _ _ => badMang_nonneg p)).trans (badMang_sum_le N hN)
  have hs := sum_bound I (fun p hp => (hI p hp).1)
  have ht := sum_bound (I.image q) (by
    intro t ht
    obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp ht
    exact hq p)
  rw [Finset.sum_image inj] at ht
  have H := Finset.sum_le_sum (s := I)
    (fun p hp => mang_pair_le hN (hI p hp).1 (hq p))
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_filter] at H
  have hl := Real.log_nonneg (by exact_mod_cast hN : 1 ≤ (N : ℝ))
  change _ ≤ (∑ p ∈ I.filter (fun p => p.Prime ∧ (q p).Prime),
    Real.log p * Real.log (q p)) + _
  linarith [mul_le_mul_of_nonneg_left hs hl, mul_le_mul_of_nonneg_left ht hl]


private noncomputable def multiplierMass (N : ℕ) : ℝ :=
  ∑ a ∈ family N, singularSeries N *
    (∏ p ∈ a.primeFactors, ((p : ℝ) - 1) / ((p : ℝ) - 2)) / (a : ℝ)

private noncomputable def centered (N a : ℕ) : Finset ℕ := by
  classical
  exact (Icc 1 N).filter (fun p => (N : ℝ)/4 ≤ p ∧ (p : ℝ) ≤ 3*N/4 ∧ a ∣ N-p)

private noncomputable def mangCount (N : ℕ) : ℝ :=
  ∑ a ∈ family N, ∑ p ∈ centered N a, mang p * mang ((N-p)/a)

private theorem total_prime_power_loss (N : ℕ) (hN : 1 ≤ N) :
    mangCount N ≤ count N + (family N).card * (4 * Real.sqrt N * (Real.log N)^2) := by
  classical
  have one (a : ℕ) := prime_power_loss N a hN (centered N a) (fun p hp =>
    ⟨(mem_Icc.mp (mem_filter.mp hp).1).2, (mem_filter.mp hp).2.2.2⟩)
  have H := sum_le_sum (s := family N) (fun a _ => one a)
  simp only [sum_add_distrib, sum_const, nsmul_eq_mul] at H
  unfold mangCount count
  convert H using 2
  apply sum_congr rfl
  intro a _
  congr 1
  ext p
  simp [centered, and_comm, and_left_comm, and_assoc]

private theorem mass_lower : ∃ c : ℝ, 0 < c ∧ ∀ᶠ N : ℕ in atTop, c ≤ multiplierMass N := by
  let C : ℝ := 2 * ∏' p : ℕ, twinFactor p
  have hC : 0 < C := mul_pos (by norm_num) twinProduct_pos
  have hS (N : ℕ) : C ≤ singularSeries N := by
    change C ≤ C * _
    apply le_mul_of_one_le_right hC.le
    have ones : (∏ _p ∈ N.primeFactors.filter (2 < ·), (1:ℝ)) = 1 := by simp
    apply ones.symm.le.trans
    refine Finset.prod_le_prod₀ (fun _ _ => zero_le_one) (fun p hp => ?_)
    have h : (2 : ℝ) < p := by exact_mod_cast (mem_filter.mp hp).2
    exact (one_le_div (by linarith)).2 (by linarith)
  let k : ℝ := (7/8) * (Real.log 2)^7
  have hk : 0 < k := mul_pos (by norm_num) (pow_pos (Real.log_pos (by norm_num)) _)
  refine ⟨k*C, mul_pos hk hC, ?_⟩
  obtain ⟨T, hT⟩ := GoldbachRadicalExtension.SevenMass.seven_mass_ratio
  filter_upwards [eventually_ge_atTop T] with N hN
  have h : 1 - 1 / 8 ≤ multiplierMass N / ((Real.log 2)^7 * singularSeries N) := by
    simpa [multiplierMass, family, markedPrimes, band] using (hT N hN _ (singularSeries_pos N)).1
  have hd := mul_pos (pow_pos (Real.log_pos (by norm_num : (1:ℝ) < 2)) 7) (singularSeries_pos N)
  have h' := (le_div_iff₀ hd).mp h
  calc k*C ≤ k*singularSeries N := mul_le_mul_of_nonneg_left (hS N) hk.le
       _ ≤ multiplierMass N := by dsimp [k]; linarith

private theorem negligible_prime_power_loss (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop,
      (family N).card * (4 * Real.sqrt N * (Real.log N)^2) ≤ ε*N := by
  have hε' : 0 < ε / 4 := by linarith
  have bound := (isLittleO_log_rpow_rpow_atTop (6300000002 : ℝ)
    (show (0 : ℝ) < 1/2 by norm_num)).bound hε'
  have hlog : ∀ᶠ N : ℕ in atTop, 1 < Real.log (N : ℝ) :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_gt_atTop 1
  filter_upwards [tendsto_natCast_atTop_atTop.eventually bound, hlog,
    eventually_ge_atTop (1:ℕ)] with N h hL hN
  have hV : (family N).card ≤ ⌊(Real.log (N:ℝ))^(6300000000:ℝ)⌋₊ := by
    have hs : family N ⊆ Icc 1 ⌊(Real.log (N:ℝ))^(6300000000:ℝ)⌋₊ := by
      intro a ha
      exact mem_Icc.mpr ⟨(mem_Icc.mp (mem_filter.mp ha).1).1, Nat.le_floor (family_bound hL ha)⟩
    simpa using card_le_card hs
  have hc : ((family N).card : ℝ) ≤ (Real.log (N:ℝ))^(6300000000:ℝ) :=
    (show ((family N).card : ℝ) ≤ (⌊_⌋₊ : ℕ) by exact_mod_cast hV).trans
      (Nat.floor_le (Real.rpow_nonneg (by linarith) _))
  have hN0 : 0 ≤ (N:ℝ) := Nat.cast_nonneg N
  have hr := Real.sq_sqrt hN0
  have hm : (Real.log (N:ℝ))^(6300000002:ℝ) ≤ (ε/4) * Real.sqrt N := by
    simpa only [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (by linarith : 0 ≤ Real.log (N:ℝ)) _),
      abs_of_nonneg (Real.rpow_nonneg hN0 _), Real.sqrt_eq_rpow] using h
  have hsum : (Real.log (N:ℝ))^(6300000000:ℝ) * (Real.log (N:ℝ))^2 =
      (Real.log (N:ℝ))^(6300000002:ℝ) := by
    rw [← Real.rpow_two, ← Real.rpow_add (by linarith : 0 < Real.log (N:ℝ))]
    norm_num
  calc
    _ ≤ (Real.log (N:ℝ))^(6300000000:ℝ) * (4 * Real.sqrt N * (Real.log N)^2) :=
      mul_le_mul_of_nonneg_right hc (by positivity)
    _ = (4 * Real.sqrt N) * (Real.log (N:ℝ))^(6300000002:ℝ) := by rw [← hsum]; ring
    _ ≤ (4 * Real.sqrt N) * ((ε/4) * Real.sqrt N) :=
      mul_le_mul_of_nonneg_left hm (by positivity)
    _ = ε*N := by linear_combination ε * hr

private theorem count_pos_of_mang_lower
    (H : ∃ T : ℕ, ∀ N ≥ T, Even N →
      GoldbachRadicalExtension.Rad N →
      (N:ℝ)/4 * multiplierMass N ≤ mangCount N) :
    ∃ T : ℕ, ∀ N ≥ T, Even N →
      GoldbachRadicalExtension.Rad N → 0 < count N := by
  obtain ⟨T, hT⟩ := H
  obtain ⟨c, hc, hmass⟩ := mass_lower
  have hLoss := negligible_prime_power_loss (c/8) (by linarith)
  apply eventually_atTop.mp
  filter_upwards [eventually_ge_atTop T, eventually_ge_atTop (1:ℕ), hmass, hLoss] with N hT' hN hm hl
  intro he hr
  have hpos : 0 < (N:ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hm' := mul_le_mul_of_nonneg_left hm (show 0 ≤ (N:ℝ)/4 by positivity)
  have H' := hT N hT' he hr
  nlinarith [total_prime_power_loss N hN, mul_pos hc hpos]

private noncomputable def localFactor (N a : ℕ) : ℝ :=
  singularSeries N * ∏ p ∈ a.primeFactors, ((p:ℝ)-1) / ((p:ℝ)-2)

private noncomputable def primeMain (N : ℕ) : ℝ :=
  ∑ a ∈ family N, localFactor N a *
    (Chebyshev.theta (3 * ((N:ℝ)/(4*a))) - Chebyshev.theta ((N:ℝ)/(4*a)))

/-- The undistorted prime sum in Proposition 10.4 is uniform in all seven marks. -/
private theorem primeMain_lower : ∀ᶠ N : ℕ in atTop,
    (3/8:ℝ) * N * multiplierMass N ≤ primeMain N := by
  classical
  have ht := Chebyshev.tendsto_theta_div_atTop
  have h₁ := ht.eventually (lt_mem_nhds (by norm_num : (7/8:ℝ) < 1))
  have h₂ := ht.eventually (gt_mem_nhds (by norm_num : (1:ℝ) < 9/8))
  obtain ⟨Y, hY⟩ := eventually_atTop.mp (h₁.and h₂)
  have hpow := (isLittleO_log_rpow_rpow_atTop (6300000000:ℝ)
    (show (0:ℝ) < 1/2 by norm_num)).bound zero_lt_one
  have hs := (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop
    (4 * max 1 Y)
  have hlog := (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_gt_atTop 1
  filter_upwards [tendsto_natCast_atTop_atTop.eventually hpow, hs, hlog] with N hp hs hL
  change 1 < Real.log (N:ℝ) at hL
  change 4 * max 1 Y ≤ Real.sqrt N at hs
  have hNN := Nat.cast_nonneg (α := ℝ) N
  have hsize : (Real.log (N:ℝ))^(6300000000:ℝ) ≤ Real.sqrt N := by
    simpa only [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (by linarith : 0 ≤ Real.log (N:ℝ)) _),
      abs_of_nonneg (Real.rpow_nonneg hNN _), one_mul, Real.sqrt_eq_rpow] using hp
  unfold primeMain multiplierMass
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro a ha
  have hapos : (0:ℝ) < a := by
    have := (mem_Icc.mp (mem_filter.mp ha).1).1
    exact_mod_cast (by omega : 0 < a)
  have ha' := (family_bound hL ha).trans hsize
  let x := (N:ℝ)/(4*a)
  have hx : max 1 Y ≤ x := by
    apply (le_div_iff₀ (by positivity : (0:ℝ) < 4*a)).2
    have hmx : (0:ℝ) ≤ max 1 Y := le_trans zero_le_one (le_max_left ..)
    have h1 := mul_le_mul_of_nonneg_right hs (Real.sqrt_nonneg N)
    have h2 := mul_le_mul_of_nonneg_left ha' hmx
    nlinarith [Real.sq_sqrt hNN]
  have hx' : Y ≤ x := (le_max_right ..).trans hx
  have hxpos : 0 < x := lt_of_lt_of_le zero_lt_one ((le_max_left ..).trans hx)
  have h₃ := (lt_div_iff₀ (show 0 < 3*x by positivity)).mp (hY (3*x) (by linarith)).1
  have h₄ := (div_lt_iff₀ hxpos).mp (hY x hx').2
  have hdiff : 3 / 2 * x ≤ Chebyshev.theta (3*x) - Chebyshev.theta x := by linarith
  have hloc : 0 ≤ localFactor N a := by
    unfold localFactor
    refine mul_nonneg (singularSeries_pos N).le (prod_nonneg fun p hpp => ?_)
    have hp₂ : (2:ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hpp).two_le
    exact div_nonneg (by linarith) (by linarith)
  calc _ = localFactor N a * (3/2*x) := by dsimp [localFactor, x]; ring
       _ ≤ _ := mul_le_mul_of_nonneg_left hdiff hloc

private theorem mang_lower_of_comparison
    (H : ∃ T : ℕ, ∀ N ≥ T, Even N →
      GoldbachRadicalExtension.Rad N →
      primeMain N - mangCount N ≤ (N:ℝ)/8 * multiplierMass N) :
    ∃ T : ℕ, ∀ N ≥ T, Even N →
      GoldbachRadicalExtension.Rad N →
      (N:ℝ)/4 * multiplierMass N ≤ mangCount N := by
  obtain ⟨T, hT⟩ := H
  apply eventually_atTop.mp
  filter_upwards [primeMain_lower, eventually_ge_atTop T] with N hm hN
  intro he hr
  linarith [hT N hN he hr]

private theorem small_radical_of_count_pos
    (H : ∃ T : ℕ, ∀ N ≥ T, Even N →
      GoldbachRadicalExtension.Rad N →
      0 < count N) :
    ∃ T : ℕ, ∀ N ≥ T, Even N →
      GoldbachRadicalExtension.Rad N →
      SevenPrimeRepresentation N := by
  obtain ⟨T, hT⟩ := H
  refine ⟨max T (⌈Real.exp 2⌉₊ + 1), ?_⟩
  intro N hN he hr
  have hceil : ⌈Real.exp 2⌉₊ + 1 ≤ N := (le_max_right ..).trans hN
  have hpos : 0 < N := by omega
  have hlog : (2 : ℝ) ≤ Real.log (N : ℝ) := by
    apply (Real.le_log_iff_exp_le (by exact_mod_cast hpos)).2
    exact (Nat.le_ceil _).trans (by exact_mod_cast (by omega : ⌈Real.exp 2⌉₊ ≤ N))
  exact representation_of_count_pos N (by linarith)
    (hT N ((le_max_left ..).trans hN) he hr)

open GoldbachPreparation.VaughanClosure

private theorem powers_comparison_of_seven_moment (hmo : sevenMoment) :
    ∃ T : ℕ, ∀ N ≥ T, Even N →
      GoldbachRadicalExtension.Rad N →
      primeMain N-mangCount N ≤ (N:ℝ)/8 * multiplierMass N := by
  classical
  have grows := (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually_gt_atTop 1
  have hmem : ∀ᶠ N : ℕ in atTop, ∀ a, a∈family N ↔
      (1≤a ∧ a≤N) ∧ KcThm26.InA N 7 (markLam N) a := by
    filter_upwards [grows] with N hl
    exact fun _ => family_mem (lt_trans zero_lt_one hl)
  have hf : ∀ᶠ N : ℕ in atTop, ∀ a∈family N, 0<a ∧ a.Coprime N ∧
      (a:ℝ)≤(Real.log N)^(6300000000:ℝ) := by
    filter_upwards [grows] with N hl
    intro a hm
    exact ⟨(Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).1,family_coprime hl hm,family_bound hl hm⟩
  have identities : ∀ᶠ N : ℕ in atTop, Even N →
      finiteMain N (family N) = primeMain N ∧ massWeight N (family N) = multiplierMass N := by
    filter_upwards [hf,eventually_ge_atTop (2:ℕ)] with N hs hN
    intro he
    have eq a (hm : a∈family N) :
        KcOmegaTargetModmV2.PrincipalMuPhi.S0 (N*a) = localFactor N a :=
      KcOmegaTargetModmV2.PrincipalRoughBounds.S0_mul_coprime hN he (hs a hm).1 (hs a hm).2.1
    exact ⟨Finset.sum_congr rfl (fun a hm => by rw [eq a hm]),
      Finset.sum_congr rfl (fun a hm => by rw [eq a hm]; rfl)⟩
  obtain ⟨c,hc,hm⟩ := mass_lower
  have positive : ∃ c : ℝ, 0<c ∧ ∀ᶠ N : ℕ in atTop, Even N → c ≤ massWeight N (family N) := by
    refine ⟨c,hc,?_⟩
    filter_upwards [hm,identities] with N hN ei
    intro he; rw [(ei he).2]; exact hN
  obtain ⟨T,h⟩ := GoldbachRadicalExtension.seven_comparison hmo family hmem hf positive
  apply eventually_atTop.mp
  filter_upwards [eventually_ge_atTop T,identities] with N hn ei
  intro he hr
  have e := h N hn he hr
  rw [(ei he).1,(ei he).2] at e
  exact e


theorem seven_repr : ∃ T : ℕ, ∀ N ≥ T, Even N → Rad N →
    ∃ (p q : ℕ) (r : Fin 7 → ℕ),
    Nat.Prime p ∧ Nat.Prime q ∧ (∀ i : Fin 7, Nat.Prime (r i)) ∧ Function.Injective r ∧
    (∏ i : Fin 7, (r i : ℝ)) ≤ (Real.log (N : ℝ)) ^ (6300000000 : ℝ) ∧
    N = p + (∏ i : Fin 7, r i) * q := by
  apply small_radical_of_count_pos
  apply count_pos_of_mang_lower
  apply mang_lower_of_comparison
  exact powers_comparison_of_seven_moment GoldbachAppendixC.seven_moment

end GoldbachRadicalExtension

open Filter in
theorem Conjectures.Goldbach.KcTargetThm113SmallRadical : (∀ Ash : ℝ, 1 ≤ Ash → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Even N →
  ((N.primeFactors.prod (fun p => p) : ℕ) : ℝ) ≤ (Real.log (N : ℝ)) ^ Ash →
  ∃ (p q : ℕ) (r : Fin 7 → ℕ),
    Nat.Prime p ∧ Nat.Prime q ∧ (∀ i : Fin 7, Nat.Prime (r i)) ∧ Function.Injective r ∧
    (∏ i : Fin 7, (r i : ℝ)) ≤ (Real.log (N : ℝ)) ^ (6300000000 : ℝ) ∧
    N = p + (∏ i : Fin 7, r i) * q) := by
  intro Ash hAsh
  obtain ⟨T, hT⟩ := GoldbachRadicalExtension.seven_repr
  have gr := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  apply eventually_atTop.mp
  filter_upwards [eventually_ge_atTop T, gr.eventually
    (GoldbachPreparation.TypeIDegenerate.eventually_log_power_le_cutoff Ash (4/5)
      (by linarith) (by norm_num))] with N hN hbound
  intro heven hrad
  apply hT N hN heven
  exact hrad.trans hbound
