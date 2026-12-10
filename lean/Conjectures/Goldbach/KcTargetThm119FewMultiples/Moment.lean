import Conjectures.Goldbach.KcTargetThm113Powers.VaughanEndpoint
import Conjectures.Goldbach.KcTargetThm113Powers.SharpAssemble
import Conjectures.Goldbach.KcTargetThm113Powers.AppendixCMixedRows
import Conjectures.Goldbach.KcTargetThm113Powers.AppendixCCenter

/- Seven-factor moment assembly from Goldbach Proofs contributors uctpexx-hs
(9866944b) and adnxuic (ad2e3d36), distributed under Apache-2.0.
This exposes the moment estimate for use with the unrestricted central comparison. -/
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
theorem fewMultiplesSevenMoment : GoldbachPowers113.sevenMoment :=
  sevenMoment_of_kernel (seven_kernel_of_raw seven_raw_bound)

end
end GoldbachAppendixC
