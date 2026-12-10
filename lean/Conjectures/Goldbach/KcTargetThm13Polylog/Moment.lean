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

/- Adapted from adnxuic's KcTargetThm113Powers at ad2e3d3, under the
repository's Apache-2.0 license. The new mark base is 2800. -/

open Filter Finset KcThm26
noncomputable section
namespace GoldbachPowers113

def sevenMoment2800 := SharpMomentAt (1/1000) (99/100) (49/50) (99/100) (163/50) (869/200) (2800) 7 bump0 cutoff0

private theorem eventually_rough_cutoff2800 {ζ δ : ℝ} (hζ : ζ < 1) (hδ : 0 < δ) :
    ∀ᶠ N : ℕ in atTop, Real.exp ((Real.log (N:ℝ))^ζ) ≤ (N:ℝ)^δ := by
  have hl := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hp := (tendsto_rpow_atTop (sub_pos.mpr hζ)).comp hl
  filter_upwards [hp.eventually_ge_atTop δ⁻¹,hl.eventually_gt_atTop 0,eventually_ge_atTop 2] with N h hx hN
  let L := Real.log (N:ℝ)
  change 0 < L at hx
  change δ⁻¹ ≤ L^(1-ζ) at h
  have hNpos : (0:ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have he : L^(1-ζ)*L^ζ = L := by rw [← Real.rpow_add hx,sub_add_cancel,Real.rpow_one]
  have hc := mul_le_mul_of_nonneg_right h (Real.rpow_nonneg hx.le ζ)
  rw [he,← div_eq_inv_mul] at hc
  rw [Real.rpow_def_of_pos hNpos]
  exact Real.exp_le_exp.mpr ((div_le_iff₀ hδ).mp hc)
/-- Total dyadic quadratic form, with explicit k=7 parameters, before imposing
the arithmetic bounds on the two coefficients and the finite-model moment. -/
theorem seven_blocks2800 (hmo : sevenMoment2800) {δ ηc : ℝ}
    (hδ : 0 < δ) (hδ2 : δ ≤ 1/2) (hηc : 0 < ηc) (hηc2 : ηc ≤ 1/2) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ N : ℕ in atTop,
    ∀ lam : ℕ → ℝ, Family N 7 lam (2800) (1/1000) →
    ∀ M B a b u v : ℕ, Ranges N δ ηc M B a b u v →
    ∀ α β : ℕ → ℂ, Coeffs N (1/100) (99/100) a b u v α β →
    (∀ n ∈ Ioc u v, β n ≠ 0 → ∀ p : ℕ, p.Prime → p ∣ n →
      Real.exp ((Real.log (N:ℝ))^(99/100:ℝ)) < p) →
    CondM N (869/200) sevenTwist M α → HypP N (869/200) sevenTwist (lam 1) →
    ∀ Y : ℕ, 1 ≤ Y → (AY N 7 lam Y).Nonempty →
      QY N 7 lam bump0 (Ioc a b) (Ioc u v) α β Y ≤
        K*((M:ℝ)*B)*Y*(Real.log (N:ℝ))^(-(26/5):ℝ) := by
  have hmi := MinRed.sharp_minor_of_moment (θ₂ := 1/1000) (ζ := 99/100) (ι := 49/50)
      (ϱ := 99/100) (C := 1/100) (E := 26/5) (E₀ := 163/50) (A₀ := 869/200)
      (k := 7) (B₀ := 2800) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      isBump_bump0 isCutoff_cutoff0 hmo
  obtain ⟨Kmi,hKmi,Nmi,hmin⟩ := hmi δ ηc hδ hδ2 hηc hηc2
  obtain ⟨Kma,hKma,Nma,hmaj⟩ := explicitMajor (1/1000) (99/100) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (1/100) (26/5) (869/200) (by norm_num) (by norm_num)
      (by norm_num) bump0 cutoff0 isBump_bump0 isCutoff_cutoff0 7 (by norm_num) (2800)
      (by norm_num) (by norm_num [majorTwist]) δ ηc hδ hδ2 hηc hηc2
  refine ⟨Kmi+Kma,add_pos hKmi hKma,?_⟩
  filter_upwards [eventually_ge_atTop Nmi,eventually_ge_atTop Nma,eventually_ge_atTop 1,
    eventually_rough_cutoff2800 (ζ := 99/100) (by norm_num) hδ] with N hNmi hNma hN hz
  have : NeZero N := ⟨by omega⟩
  intro lam hFam M B a b u v hRanges α β hCo hrough hCM hP Y hY hAY
  have hm := hmin N hNmi hz lam hFam M B a b u v hRanges α β hCo hrough Y hY hAY
  have ha := hmaj N hNma lam hFam M B a b u v hRanges α β hCo hCM hP Y hY hAY
  let Q := QY N 7 lam bump0 (Ioc a b) (Ioc u v) α β Y
  let T := QmajY N 7 lam bump0 cutoff0 (869/200) (Ioc a b) (Ioc u v) α β Y
  have hQ : 0 ≤ Q := sum_nonneg fun _ _ => sq_nonneg _
  have h := (norm_add_le ((Q:ℂ)-T) T).trans (add_le_add hm ha)
  rw [sub_add_cancel,Complex.norm_real,Real.norm_of_nonneg hQ] at h
  exact h.trans_eq (by ring)

end GoldbachPowers113
end

namespace GoldbachAppendixC
open Finset Classical KcThm26 KcThm26.CM
noncomputable section
local instance polylogPrimeFact (P : KcThm26.CM.MomentParams) (q : P.primes) : Fact q.val.Prime := P.primeFact q

set_option maxHeartbeats 3500000 in
private theorem weak_from_sharp2800 (P : KcThm26.CM.MomentParams) (hY : 1≤P.Y) (c : ℕ) (ρ : ℝ)
    (h : ∀ b∈P.divisors c,∀ l∈Icc 1 ⌊(P.Y:ℝ)^(49/100:ℝ)⌋₊,
      (P.Y:ℝ)^(-(51/100):ℝ) < ChowlaRUON.distInt ((l:ℝ)*((c/b:ℕ):ℝ)*ρ)) :
    ∀ b∈P.divisors c,∀ l∈Icc 1 ⌊(P.Y:ℝ)^(1/5:ℝ)⌋₊,
      (P.Y:ℝ)^(-(7:ℝ)/10) < ChowlaRUON.distInt ((l:ℝ)*((c/b:ℕ):ℝ)*ρ) := by
  intro b hb l hl
  have hy : 1≤(P.Y:ℝ) := by exact_mod_cast hY
  apply lt_of_le_of_lt (Real.rpow_le_rpow_of_exponent_le hy (by norm_num : (-(7:ℝ)/10) ≤ -(51/100:ℝ)))
  exact h b hb l (mem_Icc.mpr ⟨(mem_Icc.mp hl).1,(mem_Icc.mp hl).2.trans
    (Nat.floor_le_floor (Real.rpow_le_rpow_of_exponent_le hy (by norm_num)))⟩)

set_option maxHeartbeats 3500000 in
theorem sevenMoment_of_kernel2800 (hb : SevenKernelBound) : GoldbachPowers113.sevenMoment2800 := by
  let k : ℕ := 7
  let θ₂ : ℝ := 1/1000
  let ϱ : ℝ := 99/100
  let ι : ℝ := 49/50
  let B₀ : ℝ := 2800
  have hϱ0 : 0 < ϱ := by norm_num [ϱ]
  have hk1 : 1 ≤ k := by decide
  intro δ _hδ _hδ'
  have hLt : Filter.Tendsto (fun N : ℕ => Real.log (N : ℝ)) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hevx : ∀ᶠ x : ℝ in Filter.atTop, Real.exp 20 ≤ x ∧ 2*(k:ℝ) ≤ x^(1-ϱ) ∧ 8≤x^(1-θ₂) :=
    (Filter.eventually_ge_atTop _).and (((tendsto_rpow_atTop (by norm_num [ϱ] : 0<1-ϱ)).eventually_ge_atTop _).and
      ((tendsto_rpow_atTop (by norm_num [θ₂] : 0<1-θ₂)).eventually_ge_atTop _))
  obtain ⟨Ne,hNe⟩ := Filter.eventually_atTop.mp (hLt.eventually (hevx.and hb))
  refine ⟨1,one_pos,max Ne 4,le_max_right ..,?_⟩
  intro N hN lam hF
  have hN4 : 4≤N := (le_max_right ..).trans hN
  have hN3 : 3≤N := by omega
  obtain ⟨⟨hL20,hLϱ,hLθ⟩,hkernel⟩ := hNe N ((le_max_left ..).trans hN)
  have hB0 : 0<B₀ := by norm_num [B₀]
  have hB2 : (2:ℝ)≤B₀ := by norm_num [B₀]
  obtain ⟨h40, hlamk, hHsub⟩ := MinRed.family_large hF hB2 (by norm_num [θ₂]) hL20
  intro L J R P V_i V isProdCard M₁ M₂ Y D hM₁ hM₂ hMN hY1 hNY hAYne hD1 hDlo hDhi s hs t₀ ht₀ r hr
    A_Y m_arc H_min_rel κ_J distInt isProdOn goodState W_bound C_set r_rel W_box relStates
    validLoop M_R
  have hLbig : (1296 : ℝ) ≤ L := le_trans MinRed.exp_twenty_ge hL20
  have hLpos : 0 < L := by linarith
  have hL1 : 1 ≤ L := by linarith
  -- the scales
  have hlam1 := MinRed.lam_one_pos hF hB0 hN3
  have hle1 := MinRed.lam_one_le hF hB0 hN3
  have h7 := MinRed.lam_seven_le hF hB0 hN3
  have hmono := MinRed.lam_mono hF hB0 hN3
  have hlamk' : lam k ≤ L ^ θ₂ := hF.2.1
  have hNexp : Real.exp L = (N : ℝ) := Real.exp_log (by positivity)
  have hg : GoodScale N k lam := by
    refine ⟨fun j hj => ?_, fun j hj => ?_⟩
    · have hcond : ∀ i < j, 2 * lam (i + 1) ≤ lam (j + 1) := by
        intro i hi
        have h7' := h7 (i + 1) (j + 1) (by omega) (by omega) (by omega)
        have hpos := lt_of_lt_of_le hlam1 (hle1 (i + 1) (by omega) (by omega))
        linarith
      unfold KcThm26.CM.sc
      exact ite_eq_left hcond
    · rw [← hNexp]
      apply Real.exp_le_exp.mpr
      have := hmono (j + 1) k (by omega) (by omega) le_rfl
      linarith
  have hdisj : ∀ i j : Fin k, i ≠ j → Disjoint (markSet N k lam i) (markSet N k lam j) :=
    fun i j hij => MinRed.markSet_disjoint hF hB0 hN3 hij
  have hv : ∀ j ∈ Finset.range k, (1 : ℝ) / 30 ≤ Vj lam N j := by
    intro j hj
    have hjk := Finset.mem_range.mp hj
    have h := ((MinRed.Vi_bounds hF hB0 hN4 h40 hlamk hHsub).1 ⟨j, hjk⟩).1
    have h2 := Vj_eq hg ⟨j, hjk⟩
    simp only at h2
    rw [h2]
    exact h
  have hR : (R : ℝ) ≤ L ^ ϱ := R_le hL1 hϱ0.le
  have hsplitϱ : L ^ (1 - ϱ) * L ^ ϱ = L := by
    rw [← Real.rpow_add hLpos]; simp
  have hm : ((k * (2 * R) : ℕ) : ℝ) ≤ L := by
    push_cast
    calc (k : ℝ) * (2 * R) = 2 * k * R := by ring
      _ ≤ 2 * k * L ^ ϱ := by gcongr
      _ ≤ L ^ (1 - ϱ) * L ^ ϱ := by gcongr
      _ = L := hsplitϱ
  have hJ1 : L ^ ι ≤ (J : ℝ) + 1 := (Nat.lt_floor_add_one _).le
  let PP : KcThm26.CM.MomentParams := ⟨lam,J,R,869/200,k,bump0,cutoff0,N,range k,M₁,M₂,Y,D,s,t₀,r⟩
  have hfs : lam 1 ≤ PP.firstScale := by
    have hne : (Finset.range k).Nonempty := ⟨0, Finset.mem_range.mpr (by omega)⟩
    unfold MomentParams.firstScale
    rw [dite_eq_left hne]
    apply Finset.le_inf'
    intro j hj
    have hjk := Finset.mem_range.mp hj
    show lam 1 ≤ KcThm26.CM.sc lam j
    rw [hg.1 j hjk]
    exact hle1 (j + 1) (by omega) (by omega)
  have hfsB : B₀ * Real.log L ≤ PP.firstScale := hF.1.trans hfs
  obtain ⟨a, ha⟩ := hAYne
  have haY := Finset.mem_filter.mp ha
  have haIcc := Finset.mem_Icc.mp haY.1
  obtain ⟨f, hf, hfa⟩ := (MinRed.inA_iff_prod hdisj a).mp haY.2
  have hfm : ∀ i : Fin k, (1 ≤ f i ∧ f i ≤ N) ∧ Nat.Prime (f i) ∧ ¬ (f i ∣ N) ∧
      Real.exp (lam ((i : ℕ) + 1)) < (f i : ℝ) ∧ (f i : ℝ) ≤ Real.exp (2 * lam ((i : ℕ) + 1)) :=
    fun i => MinRed.mem_markSet.mp (hf i)
  have hapos : 0 < a := by
    rw [hfa]
    exact Finset.prod_pos (fun i _ => (hfm i).2.1.pos)
  have hYlarge : L^(2800:ℝ) ≤ 4*(Y:ℝ) := by
    let i0 : Fin k := ⟨0, by omega⟩
    have hdvd : f i0 ∣ a := by rw [hfa]; exact Finset.dvd_prod_of_mem f (Finset.mem_univ _)
    have hle : (f i0 : ℝ) ≤ a := by exact_mod_cast Nat.le_of_dvd hapos hdvd
    have hlt : Real.exp (lam 1) < (f i0 : ℝ) := by simpa using (hfm i0).2.2.2.1
    have hexp : L ^ B₀ ≤ Real.exp (lam 1) := by
      rw [Real.rpow_def_of_pos hLpos]
      apply Real.exp_le_exp.mpr
      have := hF.1
      change B₀ * Real.log L ≤ lam 1 at this
      linarith
    have ha4 : (a : ℝ) ≤ 4 * Y := by exact_mod_cast haIcc.2
    exact (hexp.trans hlt.le).trans (hle.trans ha4)
  have hYup : (Y : ℝ) ≤ Real.exp (4 * L ^ θ₂) := by
    have hYa : (Y : ℝ) ≤ a := by exact_mod_cast haIcc.1
    have hprod : (a : ℝ) ≤ ∏ i : Fin k, Real.exp (2 * lam ((i : ℕ) + 1)) := by
      rw [hfa]
      push_cast
      exact Finset.prod_le_prod₀ (fun i _ => by positivity) (fun i _ => (hfm i).2.2.2.2)
    rw [← Real.exp_sum, Fin.sum_univ_eq_sum_range (fun i => 2 * lam (i + 1)), ← Finset.mul_sum]
      at hprod
    have hsum := lam_sum_le hlam1.le hF.2.2 k hk1 le_rfl
    calc (Y : ℝ) ≤ a := hYa
      _ ≤ _ := hprod
      _ ≤ Real.exp (4 * L ^ θ₂) := Real.exp_le_exp.mpr (by linarith)
  have hθsplit : L ^ (1 - θ₂) * L ^ θ₂ = L := by
    rw [← Real.rpow_add hLpos]; simp
  have hθ8 : 8 * L ^ θ₂ ≤ L := by
    calc 8 * L ^ θ₂ ≤ L ^ (1 - θ₂) * L ^ θ₂ := by gcongr
      _ = L := hθsplit
  have hYH : 4 * Y ≤ N := by
    have he2 : (4 : ℝ) ≤ Real.exp 2 := by
      have h := Real.exp_one_gt_d9
      have : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
      nlinarith
    have : (4 : ℝ) * Y ≤ N := by
      calc (4 : ℝ) * Y ≤ Real.exp 2 * Real.exp (4 * L ^ θ₂) := by gcongr
        _ = Real.exp (2 + 4 * L ^ θ₂) := (Real.exp_add _ _).symm
        _ ≤ Real.exp L := Real.exp_le_exp.mpr (by linarith)
        _ = N := hNexp
    exact_mod_cast this
  have hsc : ScaleConditions lam N k (Finset.range k) M₁ M₂ Y D s t₀ r :=
    ⟨Finset.card_range k, hY1, hD1, hs, ht₀, hr⟩
  have hfirst : 2800*Real.log L ≤ PP.firstScale := (mul_le_mul_of_nonneg_right
    (by norm_num [B₀] : (2800:ℝ)≤B₀) (Real.log_nonneg hL1)).trans hfsB
  have hsep (j : ℕ) (hj : j<6) : 7*PP.logScale j ≤ PP.logScale (j+1) := by
    change 7*KcThm26.CM.sc lam j ≤ KcThm26.CM.sc lam (j+1)
    rw [hg.1 j (by dsimp [k]; omega),hg.1 (j+1) (by dsimp [k]; omega)]
    exact hF.2.2 _ (by omega) (by omega)
  have hpower : L^ϱ/2 ≤ (R:ℝ) := by
    have hl2 := Real.log_pos (by norm_num : (1:ℝ)<2)
    have hfr := Nat.lt_floor_add_one (ϱ*Real.log L/Real.log 2)
    have hreal : L^ϱ = (2:ℝ)^(ϱ*Real.log L/Real.log 2) := by
      rw [Real.rpow_def_of_pos hLpos,Real.rpow_def_of_pos (by norm_num : (0:ℝ)<2)]
      congr 1; field_simp
    apply (div_le_iff₀ (by norm_num : (0:ℝ)<2)).mpr
    rw [hreal]
    calc _ ≤ (2:ℝ)^((⌊ϱ*Real.log L/Real.log 2⌋₊:ℝ)+1) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hfr.le
         _ = (R:ℝ)*2 := by rw [Real.rpow_add (by norm_num : (0:ℝ)<2), Real.rpow_one,Real.rpow_natCast]; norm_cast
  have hlogY : Real.log (Y:ℝ) ≤ 4*L^θ₂ := by
    have hh := Real.log_le_log (by exact_mod_cast hY1 : 0<(Y:ℝ)) hYup
    rwa [Real.log_exp] at hh
  have hdata : SevenModelData L PP := ⟨rfl,rfl,rfl,rfl,rfl,rfl,hN4,hsc,hv,hYH,hYlarge,hlogY,hfirst,
    hsep,hJ1,Nat.floor_le (Real.rpow_nonneg hLpos.le _),hm,hR,hpower⟩
  have hbound := hkernel PP hdata
  have hAY : A_Y = PP.active := AY_eq hg hdisj Y
  have hVV : V = VV lam N (Finset.range k) := (VV_eq hg).symm
  have hκ : κ_J = PP.κ := by
    simp only [κ_J, MomentParams.κ]
    rw [hVV]
  have hZ : ∀ U : Finset (Fin k), (Finset.Icc 1 N).filter (isProdOn U) =
      PP.productsOn (U.map Fin.valEmbedding) := by
    intro U
    ext n
    simp only [Finset.mem_filter, MomentParams.productsOn]
    exact and_congr_right (fun _ => prodOn_iff hg U n)
  have hgood : ∀ cc ρ, goodState cc ρ ↔ PP.good cc ρ ∧
      (∀ b∈PP.divisors cc, ∀ l∈Icc 1 ⌊(PP.Y:ℝ)^(49/100:ℝ)⌋₊,
       (PP.Y:ℝ)^(-(51/100):ℝ) < ChowlaRUON.distInt ((l:ℝ)*((cc/b:ℕ):ℝ)*ρ)) := by
    intro cc ρ
    simp only [goodState, KcThm26.CM.MomentParams.good]
    rw [hAY]
    simp only [neg_div]
    refine (and_congr Iff.rfl ?_).trans (show (_ ∧ _) ↔ (_ ∧ _) ∧ _ from
      ⟨fun h => ⟨⟨by simpa only [neg_div] using weak_from_sharp2800 PP hY1 cc ρ h.1,h.2⟩,h.1⟩,fun h => ⟨h.2,h.1.2⟩⟩)
    refine Iff.trans ?_ (forall_fin_subsets _)
    refine forall_congr' (fun I => forall_congr' (fun hI => ?_))
    have hmax := max'_map_val I hI hI.map
    have hlamI : lam ((I.max' hI : ℕ) + 1) = PP.logScale ((I.max' hI : Fin k) : ℕ) :=
      (hg.1 _ (I.max' hI).2).symm
    have hsd : PP.Jp \ I.map Fin.valEmbedding = (Finset.univ \ I).map Fin.valEmbedding :=
      (sdiff_map I).symm
    have hVo : VV PP.lam PP.H ((Finset.univ \ I).map Fin.valEmbedding) =
        ∏ i ∈ Finset.univ \ I, V_i i := VV_map hg _
    have her : (I.map Fin.valEmbedding).erase ((I.max' hI : Fin k) : ℕ) =
        (I.erase (I.max' hI)).map Fin.valEmbedding := (erase_map I _).symm
    rw [hmax, hsd, hVo, ← hlamI]
    apply iff_of_eq
    congr 2
    rw [hZ, hZ]
    ext T
    simp only [Finset.mem_filter]
    refine and_congr_right (fun _ => ?_)
    rw [MomentParams.exceptional, her, ← hlamI]
    exact Iff.rfl
  have hcset : ∀ cc, cc ∈ C_set ↔ cc ∈ PP.cset := by
    intro cc
    simp only [C_set, MomentParams.cset, Finset.mem_filter]
    exact and_congr_right (fun _ => prodCard_iff hg (J + 1) cc)
  have hstates : relStates = sharpStates PP := by
    ext u
    simp only [relStates,sharpStates,KcThm26.CM.MomentParams.states,Finset.mem_filter,Finset.mem_product]
    rw [hcset u.2,hgood]
    exact and_assoc.symm
  have hmoment : M_R = sharpMoment PP (2*R) := by
    unfold M_R sharpMoment
    apply Finset.sum_congr
    · ext γ
      rw [Finset.mem_filter, Finset.mem_filter, hstates]
      refine and_congr_right (fun _ => ?_)
      simp only [validLoop, MomentParams.allowed, hAY]
      have hzero : (⟨0, Nat.succ_pos _⟩ : Fin (2 * R + 1)) = 0 := Fin.ext (by simp)
      rw [hzero]
      exact Iff.rfl
    intro γ _
    rw [hκ]
    apply congrArg (fun a : ℂ => (PP.κ : ℂ) *
      (∏ p ∈ ChowlaRMC.pathPrimes γ, ((1 : ℝ) : ℂ) / ((p : ℂ) + 1)) * a)
    refine Finset.prod_congr rfl fun j _ => ?_
    simp only [MomentParams.edge, hVV]
    rfl
  have hRn : 0<R := by dsimp [R]; positivity
  have hV : 0 < VV PP.lam PP.H PP.Jp := prod_pos fun j hj => lt_of_lt_of_le (by norm_num) (hv _ hj)
  have hκenergy := PP.boundary_energy hN4 (by change (range 7).card=7; simp) hV
  rw [one_mul,hmoment,sharp_moment_pairing PP hN4 (by change (range 7).card=7; simp) (2*R) (by omega)]
  have hg := ChowlaRMC.pairing_iterate_bound PP.weight_nonneg
    (Real.rpow_nonneg hLpos.le (-(669/200):ℝ)) hbound PP.boundary (2*R)
  apply (hg.trans (mul_le_mul_of_nonneg_left hκenergy (by positivity))).trans
  rw [mul_one,←Real.rpow_natCast,←Real.rpow_mul hLpos.le]
  apply Real.rpow_le_rpow_of_exponent_le hL1
  push_cast; nlinarith only [Nat.cast_nonneg (α:=ℝ) R]

theorem seven_moment2800 : GoldbachPowers113.sevenMoment2800 :=
  sevenMoment_of_kernel2800 (seven_kernel_of_raw seven_raw_bound)

end
end GoldbachAppendixC

open Filter Finset KcThm26
noncomputable section
namespace GoldbachPowers113

def markLam2800 (N i : ℕ) : ℝ := (7:ℝ)^(i-1)*(2800)*Real.log (Real.log N)

theorem family_seven2800 : ∀ᶠ N : ℕ in atTop, Family N 7 (markLam2800 N) (2800) (1/1000) := by
  have hl := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [hl.eventually (log_subpower (by norm_num : (0:ℝ) < 1/1000) ((7:ℝ)^6*(2800))),
    hl.eventually_ge_atTop 1] with N h hL
  have hlog := Real.log_nonneg hL
  refine ⟨by norm_num [markLam2800], ?_, ?_⟩
  · change (7:ℝ)^6*(2800)*Real.log (Real.log N) ≤ _
    exact le_trans (by nlinarith only [hlog] : _ ≤ (7:ℝ)^6*(2800)*(1+Real.log (Real.log N))) h
  · intro i hi _
    have he : i=i-1+1 := by omega
    simp only [markLam2800,Nat.add_sub_cancel]
    conv_rhs => rw [he,pow_succ]
    ring_nf
    exact le_rfl

end GoldbachPowers113
end

open Real Finset Filter KcThm26
noncomputable section
namespace GoldbachPowers113

/-- A (generous) logarithmic scale allowed by the fixed mark exponent. -/
theorem marked_prime_twists2800 :
    ∀ᶠ N : ℕ in atTop, HypP N (869/200) sevenTwist ((2800)*Real.log (Real.log N)) := by
  obtain ⟨C,hC,h⟩ := Twist.prime_twist_interval
  have hl := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  have hpow (r : ℝ) : ∀ᶠ n : ℕ in atTop, (Real.log (n:ℝ))^r ≤ n := by
    have hf := ((isLittleO_log_rpow_rpow_atTop r (show (0:ℝ)<1 by norm_num)).bound zero_lt_one)
    filter_upwards [(tendsto_natCast_atTop_atTop (R:=ℝ)).eventually hf,eventually_ge_atTop 2] with n hn h2
    change ‖(Real.log (n:ℝ))^r‖ ≤ 1*‖(n:ℝ)^(1:ℝ)‖ at hn
    simpa [Real.norm_of_nonneg (Real.rpow_nonneg (Real.log_natCast_nonneg _) _), Real.norm_of_nonneg (Nat.cast_nonneg _)] using hn
  filter_upwards [hl.eventually_ge_atTop (max 100 (1024*C)),hpow (2*(2800)),hpow (869/200),
    eventually_ge_atTop 4] with N hL hp hqN hN
  let L := Real.log (N:ℝ)
  change max 100 (1024*C) ≤ L at hL
  have hL100 := (le_max_left ..).trans hL
  have hLC := (le_max_right ..).trans hL
  have hL1 : 1 ≤ L := by linarith
  have hLp : 0 < L := by linarith
  have hNpos : 0 < (N:ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hA : sevenTwist = 8747/25 := by norm_num [sevenTwist,majorTwist]
  have hAl : 1 ≤ L^sevenTwist := Real.one_le_rpow hL1 (by rw [hA]; norm_num)
  have hBexp (s : ℝ) : Real.exp (s*Real.log L) = L^s := by rw [Real.rpow_def_of_pos hLp,mul_comm]
  intro κ hk hkL _ χ hχ t ht P hlo hhi a b ha hb
  change (κ:ℝ) ≤ L^(869/200:ℝ) at hkL
  change |t| ≤ L^sevenTwist at ht
  change Real.exp ((2800)*Real.log L)/2 ≤ P at hlo
  change P ≤ Real.exp (2*((2800)*Real.log L)) at hhi
  rw [hBexp] at hlo
  rw [← mul_assoc,hBexp] at hhi
  have hx := hhi.trans hp
  have hlower : 100 ≤ L^(2800:ℝ) :=
    hL100.trans (by simpa using Real.rpow_le_rpow_of_exponent_le hL1 (show (1:ℝ) ≤ 2800 by norm_num))
  have hp0 : 0 < P := by linarith
  by_cases hab : a ≤ b
  swap
  · rw [Icc_eq_empty hab]; simpa using mul_nonneg hp0.le (Real.rpow_nonneg (Real.log_natCast_nonneg N) (-sevenTwist))
  have ha3 : 3 ≤ a := by exact_mod_cast (by linarith : (3:ℝ) ≤ a)
  have hbpos : (0:ℝ) < b := by exact_mod_cast (by omega : 0<b)
  have hkpos : (0:ℝ) < (N*κ:ℕ) := by exact_mod_cast (NeZero.pos (N*κ))
  have hla : 1 ≤ Real.log (a:ℝ) := by
    have h10 : Real.exp 1 ≤ a := by linarith [Real.exp_one_lt_d9]
    exact (Real.le_log_iff_exp_le (by positivity)).mpr h10
  have hlg : Real.log (b:ℝ)-Real.log a ≤ 1 := by
    have hr : (b:ℝ) ≤ 2*a := by linarith
    have ha0 : (0:ℝ) < a := by positivity
    have hb0 : (0:ℝ) < b := by exact_mod_cast (by omega : 0<b)
    have hh := Real.log_le_log hb0 hr
    rw [Real.log_mul (by norm_num) ha0.ne'] at hh
    linarith only [hh,Real.log_two_lt_d9]
  have hbound := h χ t a b hχ ha3 hab hla
  have hfactor : 2+(|t|+1)*(Real.log b-Real.log a) ≤ 4*L^sevenTwist := by
    linarith only [mul_le_of_le_one_right (by positivity : 0 ≤ |t|+1) hlg,ht,hAl]
  have hqn : (κ:ℝ) ≤ N := hkL.trans hqN
  have hlog : Real.log (2*((N*κ:ℕ):ℝ)*b) ≤ 4*L := by
    have harg : 2*((N*κ:ℕ):ℝ)*b ≤ (N:ℝ)^4 := by
      push_cast
      calc 2*(N*κ:ℝ)*b ≤ 2*((N:ℝ)*N)*(2*N) := by
             apply mul_le_mul (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hqn hNpos.le) (by norm_num)) (by linarith) (by positivity) (by positivity)
           _ ≤ (N:ℝ)^4 := by
             have h4 : (4:ℝ) ≤ N := by exact_mod_cast hN
             nlinarith only [mul_le_mul_of_nonneg_right h4 (pow_nonneg hNpos.le 3)]
    calc Real.log (2*((N*κ:ℕ):ℝ)*b) ≤ Real.log ((N:ℝ)^4) := Real.log_le_log (by positivity) harg
         _ = _ := by rw [Real.log_pow]; norm_num [L]
  have hlog0 : 0 ≤ Real.log (2*((N*κ:ℕ):ℝ)*b) := Real.log_nonneg (by
    have hk1 : (1:ℝ) ≤ N*κ := by exact_mod_cast (by nlinarith : 1 ≤ N*κ)
    have hb1 : (1:ℝ) ≤ b := by exact_mod_cast (by omega : 1 ≤ b)
    push_cast; nlinarith only [one_le_mul_of_one_le_of_one_le hk1 hb1])
  have hsqrt : Real.sqrt b ≤ 2*Real.sqrt P := by
    have hbnn := Real.sqrt_nonneg (b:ℝ); have hpnn := Real.sqrt_nonneg P
    nlinarith only [Real.sq_sqrt (Nat.cast_nonneg b : 0 ≤ (b:ℝ)),Real.sq_sqrt hp0.le,hb,
      mul_self_le_mul_self hbnn (show Real.sqrt b ≤ Real.sqrt b by rfl),hp0,hbnn,hpnn,
      sq_nonneg (Real.sqrt b+2*Real.sqrt P)]
  have hbpow : L^(2*sevenTwist+3) ≤ Real.sqrt P := by
    apply (Real.le_sqrt (Real.rpow_nonneg hLp.le _) hp0.le).mpr
    have hbig : 2*L^(2*(2*sevenTwist+3)) ≤ L^(2800:ℝ) := by
      calc 2*L^(2*(2*sevenTwist+3)) ≤ L^1*L^(2*(2*sevenTwist+3)) := by rw [pow_one]; gcongr; linarith
           _ = L^(1+2*(2*sevenTwist+3)) := by rw [Real.rpow_add hLp,Real.rpow_one,pow_one]
           _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hL1 (by rw [hA]; norm_num)
    rw [← Real.rpow_natCast,← Real.rpow_mul hLp.le]; push_cast
    rw [mul_comm (2*sevenTwist+3)]; linarith only [hbig,hlo]
  have hsave : (128*C)*L^(2*sevenTwist+2) ≤ Real.sqrt P := by
    calc (128*C)*L^(2*sevenTwist+2) ≤ L*L^(2*sevenTwist+2) := by gcongr; linarith
         _ = L^(2*sevenTwist+3) := by simpa [Real.rpow_add hLp] using (show L^(1+(2*sevenTwist+2)) = L^(2*sevenTwist+3) from congrArg (fun r:ℝ => L^r) (by ring))
         _ ≤ _ := hbpow
  change _ ≤ P*L^(-sevenTwist)
  apply hbound.trans
  calc _ ≤ (4*L^sevenTwist)*(C*(2*Real.sqrt P)*(4*L)^2) := by
         exact mul_le_mul hfactor (mul_le_mul (mul_le_mul_of_nonneg_left hsqrt hC.le)
           (pow_le_pow_left₀ hlog0 hlog 2) (sq_nonneg _) (by positivity)) (by positivity) (by positivity)
       _ = Real.sqrt P*((128*C)*L^(2*sevenTwist+2))*L^(-sevenTwist) := by
         rw [Real.rpow_add hLp,show 2*sevenTwist = sevenTwist+sevenTwist by ring,Real.rpow_add hLp,
           show (2:ℝ) = ((2:ℕ):ℝ) by norm_num,Real.rpow_natCast,Real.rpow_neg hLp.le]
         field_simp <;> norm_num
       _ ≤ Real.sqrt P*Real.sqrt P*L^(-sevenTwist) := by gcongr
       _ = _ := by rw [Real.mul_self_sqrt hp0.le]

end GoldbachPowers113
end
