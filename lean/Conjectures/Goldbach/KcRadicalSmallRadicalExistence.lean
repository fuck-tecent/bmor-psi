import Conjectures.Goldbach.KcTargetThm113Powers.VaughanEndpoint
import Conjectures.Goldbach.KcTargetThm113Powers.SharpAssemble
import Conjectures.Goldbach.KcTargetThm113Powers.AppendixCMixedRows
import Conjectures.Goldbach.KcTargetThm113Powers.AppendixCCenter

/- Proof of L-goldbach-kc-radical-small-radical-existence.
   Reuses the verified seven-band moment, seven-band mass ratio, and radical-cutoff
   Vaughan closure from KcTargetThm113Powers (commit ad2e3d36e by adnxuic) and
   KcTargetThm113SmallRadical (commit 9866944ba by uctpexx-hs), extended to eight
   distinct prime factors by twisting the seven-band family by a small odd prime r0
   coprime to N with r0 <= (log N)^(1/100) and gaining 1/r0 in the Type-II Cauchy step. -/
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


end
end GoldbachRadicalExtension

namespace GoldbachRadicalExtension
open Finset Filter GoldbachPowers113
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


private noncomputable def localFactor (N a : ℕ) : ℝ :=
  singularSeries N * ∏ p ∈ a.primeFactors, ((p:ℝ)-1) / ((p:ℝ)-2)


end GoldbachRadicalExtension

/- Eight-prime twist of the seven-band family by a small odd prime r0 coprime to N.
   Shifting the Type-II prime-log weight by r0 saves a factor of 1/r0 in the von Mangoldt
   Cauchy step (hence 1/sqrt(r0) in the bilinear bound), which beats the 1/r0 drop in
   multiplier mass whenever r0 <= (log N)^(1/100). -/
namespace GoldbachRadicalExtension

open Finset Filter ArithmeticFunction GoldbachPreparation GoldbachPowers113 KcThm26
open GoldbachPreparation.TypeIWeights GoldbachPreparation.TypeIMain
open GoldbachPreparation.TypeIBrun GoldbachPreparation.TypeICenter GoldbachPreparation.TypeICombined
open GoldbachPreparation.VaughanClosure GoldbachPreparation.VaughanEndpoint
open KcOmegaTargetModmV2.PrincipalMuPhi KcOmegaTargetModmV2.PrincipalRoughBounds
open KcOmegaTargetModmV2.PrincipalMuPhiRough
open scoped Classical

noncomputable section

private theorem cauchy_scale_shifted_mangoldt (N k r₀ : ℕ) (hr₀ : 1 ≤ r₀) (lam : ℕ → ℝ)
    (η : ℝ → ℝ) (I₁ I₂ : Finset ℕ) (α β c : ℕ → ℂ)
    (hc : ∀ q, ‖c q‖ ≤ if r₀ ∣ q then vonMangoldt (q / r₀) else 0) (Y : ℕ) (hY : 1 ≤ Y) :
    ‖∑ q ∈ Icc 1 N, c q * SY N k lam η I₁ I₂ α β Y q‖ ^ 2 ≤
      ((Real.log 4 + 4) * Real.log (N : ℝ) * ((N : ℝ) / ((r₀ : ℝ) * (Y : ℝ)))) *
        QY N k lam η I₁ I₂ α β Y := by
  classical
  set S := fun q => SY N k lam η I₁ I₂ α β Y q with hSdef
  set T := (Icc 1 N).filter (fun q => q * Y ≤ N) with hTdef
  set T' := T.filter (fun q => r₀ ∣ q) with hT'def
  have hvan : ∀ q, ¬ (q * Y ≤ N) → S q = 0 := by
    intro q hq
    simp only [hSdef, SY]
    refine sum_eq_zero (fun a ha => sum_eq_zero (fun m _ => sum_eq_zero ?_))
    intro n hn
    exfalso
    rw [mem_filter] at hn
    have haY : Y ≤ a := by
      simp only [AY, mem_filter, mem_Icc] at ha
      exact ha.1.1
    have h1 : a * q ≤ N := by rw [← hn.2]; exact Nat.sub_le _ _
    have h2 : q * Y ≤ a * q := by rw [mul_comm q Y]; exact Nat.mul_le_mul_right q haY
    exact hq (le_trans h2 h1)
  have hsplit : ∑ q ∈ Icc 1 N, c q * S q = ∑ q ∈ T, c q * S q := by
    rw [hTdef, sum_filter]
    refine sum_congr rfl (fun q _ => ?_)
    split_ifs with h
    · rfl
    · rw [hvan q h, mul_zero]
  have hQ : QY N k lam η I₁ I₂ α β Y = ∑ q ∈ Icc 1 N, ‖S q‖ ^ 2 := rfl
  have hTsub : T ⊆ Icc 1 N := filter_subset _ _
  have hT'sub : T' ⊆ T := filter_subset _ _
  have hT'_eq : ∑ q ∈ T, ‖c q‖ ^ 2 = ∑ q ∈ T', ‖c q‖ ^ 2 := by
    symm
    rw [hT'def, sum_filter]
    refine sum_congr rfl (fun q _ => ?_)
    split_ifs with hd
    · rfl
    · have h0 := hc q
      rw [ite_eq_right hd] at h0
      have hz : ‖c q‖ = 0 := le_antisymm h0 (norm_nonneg _)
      simp [hz]
  have hinj : Set.InjOn (fun u : ℕ => u / r₀) ↑T' := by
    intro u hu v hv heq
    dsimp only at heq
    have hdu := (mem_filter.mp hu).2
    have hdv := (mem_filter.mp hv).2
    calc u = r₀ * (u / r₀) := (Nat.mul_div_cancel' hdu).symm
      _ = r₀ * (v / r₀) := by rw [heq]
      _ = v := Nat.mul_div_cancel' hdv
  have himg : T'.image (fun u => u / r₀) ⊆ Icc 1 (N / (r₀ * Y)) := by
    intro q hq
    obtain ⟨u, hu, rfl⟩ := mem_image.mp hq
    obtain ⟨huT, hdu⟩ := mem_filter.mp hu
    obtain ⟨huI, huY⟩ := mem_filter.mp huT
    have hu1 : 1 ≤ u := (mem_Icc.mp huI).1
    have hmul : r₀ * (u / r₀) = u := Nat.mul_div_cancel' hdu
    refine mem_Icc.mpr ⟨?_, (Nat.le_div_iff_mul_le (Nat.mul_pos hr₀ hY)).mpr ?_⟩
    · exact Nat.pos_of_ne_zero (fun hz => by rw [hz, mul_zero] at hmul; omega)
    · calc (u / r₀) * (r₀ * Y) = (r₀ * (u / r₀)) * Y := by ring
        _ = u * Y := by rw [hmul]
        _ ≤ N := huY
  have hLM : ∑ u ∈ T', vonMangoldt (u / r₀) ≤ (Real.log 4 + 4) * ((N / (r₀ * Y) : ℕ) : ℝ) := by
    rw [← sum_image hinj]
    apply (sum_le_sum_of_subset_of_nonneg himg (fun _ _ _ => vonMangoldt_nonneg)).trans
    simpa [Chebyshev.psi, ← Icc_add_one_left_eq_Ioc] using
      Chebyshev.psi_le_const_mul_self (Nat.cast_nonneg (N / (r₀ * Y)) : 0 ≤ ((N / (r₀ * Y) : ℕ) : ℝ))
  have hdiv : ((N / (r₀ * Y) : ℕ) : ℝ) ≤ (N : ℝ) / ((r₀ : ℝ) * (Y : ℝ)) := by
    simpa only [Nat.cast_mul] using (Nat.cast_div_le (m := N) (n := r₀ * Y) (α := ℝ))
  have hlog : 0 ≤ Real.log (N : ℝ) := Real.log_natCast_nonneg _
  have hcm : ∑ q ∈ T, ‖c q‖ ^ 2 ≤
      (Real.log 4 + 4) * Real.log (N : ℝ) * ((N : ℝ) / ((r₀ : ℝ) * (Y : ℝ))) := by
    rw [hT'_eq]
    calc _ ≤ ∑ u ∈ T', Real.log (N : ℝ) * vonMangoldt (u / r₀) := by
          apply sum_le_sum
          intro u hu
          have hdu : r₀ ∣ u := (mem_filter.mp hu).2
          have huI := mem_Icc.mp (hTsub (hT'sub hu))
          have hcu : ‖c u‖ ≤ vonMangoldt (u / r₀) := by
            have := hc u
            rwa [ite_eq_left hdu] at this
          have hqpos : 0 < u / r₀ := by
            have hmul : r₀ * (u / r₀) = u := Nat.mul_div_cancel' hdu
            exact Nat.pos_of_ne_zero (fun hz => by rw [hz, mul_zero] at hmul; omega)
          have hqN : u / r₀ ≤ N := (Nat.div_le_self u r₀).trans huI.2
          have hMang : vonMangoldt (u / r₀) ≤ Real.log (N : ℝ) :=
            vonMangoldt_le_log.trans
              (Real.log_le_log (by exact_mod_cast hqpos) (by exact_mod_cast hqN))
          rw [sq]
          exact mul_le_mul (hcu.trans hMang) hcu (norm_nonneg _) hlog
      _ = Real.log (N : ℝ) * ∑ u ∈ T', vonMangoldt (u / r₀) := (mul_sum ..).symm
      _ ≤ Real.log (N : ℝ) * ((Real.log 4 + 4) * ((N : ℝ) / ((r₀ : ℝ) * (Y : ℝ)))) :=
          mul_le_mul_of_nonneg_left (hLM.trans (mul_le_mul_of_nonneg_left hdiv (by positivity))) hlog
      _ = _ := by ring
  have hn : ‖∑ q ∈ T, c q * S q‖ ≤ ∑ q ∈ T, ‖c q‖ * ‖S q‖ := by
    simpa only [norm_mul] using norm_sum_le T (fun q => c q * S q)
  have hsub := sum_le_sum_of_subset_of_nonneg (f := fun q => ‖S q‖ ^ 2) hTsub (fun _ _ _ => sq_nonneg _)
  rw [hsplit, hQ]
  apply (pow_le_pow_left₀ (norm_nonneg _) hn 2).trans
  apply (sum_mul_sq_le_sq_mul_sq T (fun q => ‖c q‖) (fun q => ‖S q‖)).trans
  exact mul_le_mul hcm hsub (sum_nonneg fun _ _ => sq_nonneg _)
    ((sum_nonneg fun _ _ => sq_nonneg _).trans hcm)

private theorem scale_sum_shifted {N k J r₀ : ℕ} {lam : ℕ → ℝ} {I₁ I₂ : Finset ℕ}
    {α β c : ℕ → ℂ} {K E : ℝ}
    (hN : 2 ≤ N) (hr₀ : 1 ≤ r₀) (hK : 0 ≤ K)
    (hc : ∀ q, ‖c q‖ ≤ if r₀ ∣ q then vonMangoldt (q / r₀) else 0)
    (hmn : ∀ m ∈ I₁, ∀ n ∈ I₂, m * n < N)
    (hA : ∀ a, 1 ≤ a → a ≤ N → InA N k lam a → 2 ≤ a ∧ a ≤ 2 ^ J)
    (hQ : ∀ j ∈ range J, (AY N k lam (2 ^ j)).Nonempty →
      QY N k lam bump0 I₁ I₂ α β (2 ^ j) ≤ K * N * (2 ^ j : ℕ) * (Real.log (N : ℝ)) ^ (-E)) :
    ‖bilinearSum N k lam I₁ I₂ α β c‖ ≤
      (J : ℝ) * ((Real.sqrt ((Real.log 4 + 4) * K) / Real.sqrt (r₀ : ℝ)) *
        N * (Real.log (N : ℝ)) ^ ((1 - E) / 2)) := by
  classical
  let L := Real.log (N : ℝ)
  have hL : 0 < L := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  let K' := (Real.log 4 + 4) * K
  have hK' : 0 ≤ K' := by dsimp [K']; positivity
  have hr₀' : (0 : ℝ) < r₀ := by exact_mod_cast (by omega : 0 < r₀)
  have hde := decomp N k lam J I₁ I₂ α β c (divisorMarks N k lam) (by
    intro u a; simp only [divisorMarks, mem_filter]) hmn hA
  change ‖∑ m ∈ I₁, ∑ n ∈ I₂, _‖ ≤ _
  rw [hde]
  apply (norm_sum_le ..).trans
  have hs : ∀ j ∈ range J,
      ‖∑ q ∈ Icc 1 N, c q * SY N k lam bump0 I₁ I₂ α β (2 ^ j) q‖ ≤
        (Real.sqrt K' / Real.sqrt (r₀ : ℝ)) * N * L ^ ((1 - E) / 2) := by
    intro j hj
    have hr : 0 ≤ (Real.sqrt K' / Real.sqrt (r₀ : ℝ)) * N * L ^ ((1 - E) / 2) := by positivity
    by_cases hne : (AY N k lam (2 ^ j)).Nonempty
    swap
    · simpa only [fun q => SY_empty N k lam bump0 I₁ I₂ α β _ q hne,
        mul_zero, sum_const_zero, norm_zero] using hr
    have hy : 1 ≤ 2 ^ j := Nat.one_le_pow _ _ (by decide)
    have hy' : 0 < ((2 ^ j : ℕ) : ℝ) := by positivity
    have hcs := cauchy_scale_shifted_mangoldt N k r₀ hr₀ lam bump0 I₁ I₂ α β c hc (2 ^ j) hy
    have hform := hQ j hj hne
    have hp : (L ^ ((1 - E) / 2)) ^ 2 = L * L ^ (-E) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hL.le,
        show ((1 - E) / 2) * (2 : ℕ) = 1 + (-E) by push_cast; ring,
        Real.rpow_add hL, Real.rpow_one]
    have hbd : _ ≤ ((Real.sqrt K' / Real.sqrt (r₀ : ℝ)) * N * L ^ ((1 - E) / 2)) ^ 2 := calc
      _ ≤ ((Real.log 4 + 4) * L * ((N : ℝ) / ((r₀ : ℝ) * ((2 ^ j : ℕ) : ℝ)))) *
            (K * N * (2 ^ j : ℕ) * L ^ (-E)) :=
          hcs.trans (mul_le_mul_of_nonneg_left hform (by positivity))
      _ = _ := by
          rw [mul_pow, mul_pow, div_pow, Real.sq_sqrt hK', Real.sq_sqrt hr₀'.le, hp]
          dsimp [K']
          field_simp
    exact le_of_sq_le_sq hbd hr
  calc _ ≤ ∑ _j ∈ range J, (Real.sqrt K' / Real.sqrt (r₀ : ℝ)) * N * L ^ ((1 - E) / 2) :=
        sum_le_sum hs
    _ = _ := by simp [K', L]

private theorem uniform_modes_shifted (hmo : sevenMoment) {G : ℝ} (hG : 0 < G) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ N : ℕ in atTop,
    (∀ A, 1 ≤ A → A ≤ N → InA N 7 (markLam N) A → 2 ≤ A ∧ A ≤ 2 ^ markScales N) →
    ∀ r₀ : ℕ, 1 ≤ r₀ →
    ∀ a b u v : ℕ, Ranges N (3 / 100) (1 / 32) a u a b u v →
    ∀ g c : ℕ → ℂ, (∀ n ∈ Ioc u v, ‖g n‖ ≤ Real.log N) →
    (∀ q, ‖c q‖ ≤ if r₀ ∣ q then vonMangoldt (q / r₀) else 0) →
    ∀ t : ℝ, |t| ≤ (Real.log N) ^ G →
      ‖∑ m ∈ Ioc a b, ∑ n ∈ Ioc u v, boxTerm N a b u v g c m n * (phase t m * phase t n)‖ ≤
        (K / Real.sqrt (r₀ : ℝ)) * N * (Real.log (N : ℝ)) ^ (-(11 / 10) : ℝ) := by
  obtain ⟨K, hK, he⟩ := seven_blocks hmo (δ := 3 / 100) (ηc := 1 / 32)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let κ := Real.sqrt ((Real.log 4 + 4) * K)
  have hk : 0 < κ := by dsimp [κ]; positivity
  refine ⟨κ, hk, ?_⟩
  have hl := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hA1 : 0 < sevenTwist := by norm_num [sevenTwist, majorTwist]
  have hs := small_twists (δ := 3 / 100) (A₀ := 869 / 200) (A₁ := sevenTwist) (G₀ := G)
    (ζ := 99 / 100) (by norm_num) (by norm_num) (by norm_num) hA1 hG (by norm_num) (by norm_num)
  filter_upwards [he, hs, marked_prime_twists, family_seven,
      mark_scales_upper (by norm_num : (0 : ℝ) < 1 / 100),
      hl.eventually_ge_atTop 1, eventually_ge_atTop (2 : ℕ)] with N hb hS hP hFam hJ hL hN
  let L := Real.log (N : ℝ)
  change 1 ≤ L at hL
  have hp : 0 < L := by linarith
  have hN' : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  intro hA r₀ hr₀ a b u v hr g c hg hc t ht
  obtain ⟨had, hud, hmin, hmax, haa, hb', huu, hv', hprod⟩ := hr
  have hu1 : (1 : ℝ) ≤ u :=
    (Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ N)) (by norm_num : (0 : ℝ) ≤ 3 / 100)).trans hud
  have haN : a ≤ N := by
    exact_mod_cast ((by nlinarith only [mul_le_mul_of_nonneg_left hu1 (Nat.cast_nonneg a)] :
      (a : ℝ) ≤ a * u).trans hmax)
  let α := roughMobiusCoeff N a a b (sharpCut N) 0 t
  let β := normalizedBeta N u v t g
  have hco := mode_coeffs (M := a) (a := a) (b := b) hL g hg t
  have hcm := hS a a b had haN haa hb' t 0 ht le_rfl zero_le_one
  have hP' : HypP N (869 / 200) sevenTwist (markLam N 1) := by simpa [markLam] using hP
  have hq := hb _ hFam a u a b u v ⟨had, hud, hmin, hmax, haa, hb', huu, hv', hprod⟩
      α β hco.1 hco.2 hcm hP'
  have hmn : ∀ m ∈ Ioc a b, ∀ n ∈ Ioc u v, m * n < N := by
    intro m hm n hn
    exact_mod_cast ((hprod m hm n hn).trans_lt (by nlinarith only [hN'] : (1 - (1 / 32 : ℝ)) * N < N))
  have hh := scale_sum_shifted (N := N) (k := 7) (J := markScales N) (r₀ := r₀)
      (lam := markLam N) (α := α) (β := β) (E := 26 / 5) hN hr₀ hK.le hc hmn hA (by
    intro j hj hAY
    have hh := hq (2 ^ j) (Nat.one_le_pow _ _ (by decide)) hAY
    exact hh.trans (by gcongr))
  rw [mode_identity (M := a) hp, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (Real.rpow_nonneg hp.le _)]
  apply (mul_le_mul_of_nonneg_left hh (Real.rpow_nonneg hp.le _)).trans
  change L ^ (99 / 100 : ℝ) *
    ((markScales N : ℝ) * ((κ / Real.sqrt (r₀ : ℝ)) * N * L ^ ((1 - 26 / 5) / 2 : ℝ))) ≤ _
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hJ (by positivity))
    (Real.rpow_nonneg hp.le _)).trans
  change L ^ (99 / 100 : ℝ) *
    (L ^ (1 / 100 : ℝ) * ((κ / Real.sqrt (r₀ : ℝ)) * N * L ^ ((1 - 26 / 5) / 2 : ℝ))) ≤
      (κ / Real.sqrt (r₀ : ℝ)) * N * L ^ (-(11 / 10) : ℝ)
  have he : L ^ (99 / 100 : ℝ) * L ^ (1 / 100 : ℝ) * L ^ ((1 - 26 / 5) / 2 : ℝ) =
      L ^ (-(11 / 10) : ℝ) := by
    rw [← Real.rpow_add hp, ← Real.rpow_add hp]; norm_num
  exact le_of_eq (by linear_combination (κ / Real.sqrt (r₀ : ℝ)) * N * he)

private def shiftedPrimeLog (r₀ q : ℕ) : ℂ :=
  if r₀ ∣ q then primeLog (q / r₀) else 0

private theorem shiftedPrimeLog_bound (r₀ q : ℕ) :
    ‖shiftedPrimeLog r₀ q‖ ≤ if r₀ ∣ q then vonMangoldt (q / r₀) else 0 := by
  by_cases hd : r₀ ∣ q
  · simp only [shiftedPrimeLog, ite_eq_left hd]
    exact primeLog_bound (q / r₀)
  · simp [shiftedPrimeLog, hd]

private theorem term_sup_shifted {N a b u v r₀ : ℕ} (hL : 0 < Real.log (N : ℝ))
    (hA : ∀ A, 1 ≤ A → A ≤ N → InA N 7 (markLam N) A → (A : ℝ) ≤ (Real.log N) ^ (6300000000 : ℝ))
    (g : ℕ → ℂ) (hg : ∀ n ∈ Ioc u v, ‖g n‖ ≤ Real.log N) {m n : ℕ} (hn : n ∈ Ioc u v) :
    ‖boxTerm N a b u v g (shiftedPrimeLog r₀) m n‖ ≤ (Real.log (N : ℝ)) ^ (6300000002 : ℝ) := by
  classical
  let L := Real.log (N : ℝ)
  have hm' : ‖clipped N a b muC m‖ ≤ 1 := by
    by_cases hh : supported N a b m
    · simpa only [clipped, ite_eq_left hh] using muC_norm m
    · simp [clipped, hh]
  have hn' : ‖clipped N u v g n‖ ≤ L := by
    by_cases hh : supported N u v n
    · simpa only [clipped, ite_eq_left hh] using hg n hn
    · simp [clipped, hh, L, Real.log_natCast_nonneg]
  let S := divisorMarks N 7 (markLam N) (N - m * n)
  have hq (A : ℕ) : ‖shiftedPrimeLog r₀ ((N - m * n) / A)‖ ≤ L := by
    by_cases hd : r₀ ∣ (N - m * n) / A
    · simp only [shiftedPrimeLog, ite_eq_left hd]
      let q := ((N - m * n) / A) / r₀
      have hqN : q ≤ N := (Nat.div_le_self ..).trans ((Nat.div_le_self ..).trans (Nat.sub_le ..))
      by_cases hp : q.Prime
      · change ‖primeLog q‖ ≤ _
        rw [primeLog, ite_eq_left hp, Complex.norm_real,
          Real.norm_of_nonneg (Real.log_natCast_nonneg q)]
        exact Real.log_le_log (by exact_mod_cast hp.pos) (by exact_mod_cast hqN)
      · change ‖primeLog q‖ ≤ _
        rw [primeLog, ite_eq_right hp, norm_zero]
        exact hL.le
    · rw [shiftedPrimeLog, ite_eq_right hd, norm_zero]
      exact hL.le
  have hs := (norm_sum_le S (fun A => shiftedPrimeLog r₀ ((N - m * n) / A))).trans
    (sum_le_sum (fun A (_ : A ∈ S) => hq A))
  simp only [sum_const, nsmul_eq_mul] at hs
  have hcount := divisor_count_bound (j := N - m * n) hL hA
  have hs' := hs.trans (mul_le_mul_of_nonneg_right hcount hL.le)
  rw [boxTerm, norm_mul, norm_mul]
  apply (mul_le_mul (mul_le_mul hm' hn' (norm_nonneg _) zero_le_one) hs'
    (norm_nonneg _) (by dsimp [L]; positivity)).trans
  change 1 * L * (L ^ (6300000000 : ℝ) * L) ≤ L ^ (6300000002 : ℝ)
  have he : L ^ (1 : ℝ) * (L ^ (6300000000 : ℝ) * L ^ (1 : ℝ)) = L ^ (6300000002 : ℝ) := by
    have hL' : 0 < L := hL
    rw [← Real.rpow_add hL', ← Real.rpow_add hL']; norm_num
  simpa using he.le

private theorem central_boxes_shifted (hmo : sevenMoment) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ N : ℕ in atTop,
    (∀ A, 1 ≤ A → A ≤ N → InA N 7 (markLam N) A →
      2 ≤ A ∧ (A : ℝ) ≤ (Real.log N) ^ (6300000000 : ℝ)) →
    ∀ r₀ : ℕ, 1 ≤ r₀ → (r₀ : ℝ) ≤ (Real.log (N : ℝ)) ^ (1 / 100 : ℝ) →
    ∀ a b u v : ℕ, Ranges N (3 / 100) (1 / 32) a u a b u v →
    ∀ g : ℕ → ℂ, (∀ n ∈ Ioc u v, ‖g n‖ ≤ Real.log N) →
    ‖∑ m ∈ Ioc a b, ∑ n ∈ Ioc u v, (if N ≤ 4 * (m * n) ∧ 4 * (m * n) ≤ 3 * N then
      boxTerm N a b u v g (shiftedPrimeLog r₀) m n else 0)‖ ≤
      ((K / Real.sqrt (r₀ : ℝ)) * N) * (Real.log (N : ℝ)) ^ (-(109 / 100) : ℝ) := by
  let d : ℝ := 6300000002
  obtain ⟨K, hK, hm⟩ := uniform_modes_shifted hmo (G := 3 * d + 28) (by norm_num [d])
  refine ⟨K + 32, by linarith, ?_⟩
  have hl := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [hm, PerronBoundary.box_with_height (d := d) (by norm_num [d]),
      hl.eventually_ge_atTop 1] with N hmode hbox hL
  let L := Real.log (N : ℝ)
  change 1 ≤ L at hL
  have hp : 0 < L := by linarith
  intro hA r₀ hr₀ hr₀_ub a b u v hr g hg
  have hr₀_pos : (0 : ℝ) < Real.sqrt (r₀ : ℝ) := by
    have : (0 : ℝ) < r₀ := by exact_mod_cast (by omega : 0 < r₀)
    exact Real.sqrt_pos.mpr this
  have hms := hmode (fun A h1 h2 hh => ⟨(hA A h1 h2 hh).1, mark_scales_cover N hp (hA A h1 h2 hh).2⟩)
    r₀ hr₀ a b u v hr g (shiftedPrimeLog r₀) hg (shiftedPrimeLog_bound r₀)
  obtain ⟨_, _, _, hmax, _, hb, _, hv, hprod⟩ := hr
  have hmn : ∀ m ∈ Ioc a b, ∀ n ∈ Ioc u v, m * n ≤ N := by
    intro m hm n hn
    exact_mod_cast ((hprod m hm n hn).trans
      (by nlinarith only [Nat.cast_nonneg N (α := ℝ)] : (1 - (1 / 32 : ℝ)) * N ≤ N))
  have hc : (((Ioc a b).card : ℕ) : ℝ) * ((Ioc u v).card : ℕ) ≤ 4 * N := by
    simp only [Nat.card_Ioc]
    have h₁ : ((b - a : ℕ) : ℝ) ≤ 2 * a := by exact_mod_cast (Nat.sub_le b a).trans hb
    have h₂ : ((v - u : ℕ) : ℝ) ≤ 2 * u := by exact_mod_cast (Nat.sub_le v u).trans hv
    exact (mul_le_mul h₁ h₂ (Nat.cast_nonneg _) (by positivity)).trans (by nlinarith only [hmax])
  have h := hbox (Ioc a b) (Ioc u v) _ ((K / Real.sqrt (r₀ : ℝ)) * N * L ^ (-(11 / 10) : ℝ))
    (by positivity)
    (fun _ x => Nat.zero_lt_of_lt (mem_Ioc.mp x).1)
    (fun _ x => Nat.zero_lt_of_lt (mem_Ioc.mp x).1)
    hmn hc
    (fun m _ n hn => term_sup_shifted hp (fun A h1 h2 h3 => (hA A h1 h2 h3).2) g hg hn) hms
  apply h.trans
  have he : L ^ (1 / 100 : ℝ) * L ^ (-(11 / 10) : ℝ) = L ^ (-(109 / 100) : ℝ) := by
    rw [← Real.rpow_add hp]; norm_num
  have hsqrt_le : Real.sqrt (r₀ : ℝ) ≤ L ^ (1 / 200 : ℝ) := by
    calc Real.sqrt (r₀ : ℝ) ≤ Real.sqrt (L ^ (1 / 100 : ℝ)) := Real.sqrt_le_sqrt hr₀_ub
      _ = L ^ (1 / 200 : ℝ) := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hp.le]; norm_num
  have h7 : L ^ (-7 : ℝ) ≤ (1 / Real.sqrt (r₀ : ℝ)) * L ^ (-(109 / 100) : ℝ) := by
    rw [one_div, ← div_eq_inv_mul, le_div_iff₀ hr₀_pos]
    calc L ^ (-7 : ℝ) * Real.sqrt (r₀ : ℝ)
        ≤ L ^ (-7 : ℝ) * L ^ (1 / 200 : ℝ) :=
          mul_le_mul_of_nonneg_left hsqrt_le (Real.rpow_nonneg hp.le _)
      _ = L ^ (-(1399 / 200) : ℝ) := by rw [← Real.rpow_add hp]; norm_num
      _ ≤ L ^ (-(109 / 100) : ℝ) := Real.rpow_le_rpow_of_exponent_le hL (by norm_num)
  have h32 : 32 * (N : ℝ) * L ^ (-7 : ℝ) ≤
      (32 / Real.sqrt (r₀ : ℝ)) * (N : ℝ) * L ^ (-(109 / 100) : ℝ) := by
    have := mul_le_mul_of_nonneg_left h7 (show 0 ≤ 32 * (N : ℝ) by positivity)
    linarith only [this, show 32 * (N : ℝ) * ((1 / Real.sqrt (r₀ : ℝ)) * L ^ (-(109 / 100) : ℝ)) =
      (32 / Real.sqrt (r₀ : ℝ)) * (N : ℝ) * L ^ (-(109 / 100) : ℝ) by ring]
  change L ^ (1 / 100 : ℝ) * ((K / Real.sqrt (r₀ : ℝ)) * N * L ^ (-(11 / 10) : ℝ)) +
      32 * N * L ^ (-7 : ℝ) ≤
    (((K + 32) / Real.sqrt (r₀ : ℝ)) * N) * L ^ (-(109 / 100) : ℝ)
  have hfirst : L ^ (1 / 100 : ℝ) * ((K / Real.sqrt (r₀ : ℝ)) * N * L ^ (-(11 / 10) : ℝ)) =
      (K / Real.sqrt (r₀ : ℝ)) * N * L ^ (-(109 / 100) : ℝ) := by
    linear_combination (K / Real.sqrt (r₀ : ℝ)) * N * he
  have hsplit : (((K + 32) / Real.sqrt (r₀ : ℝ)) * N) * L ^ (-(109 / 100) : ℝ) =
      (K / Real.sqrt (r₀ : ℝ)) * N * L ^ (-(109 / 100) : ℝ) +
      (32 / Real.sqrt (r₀ : ℝ)) * N * L ^ (-(109 / 100) : ℝ) := by ring
  linarith only [hfirst, h32, hsplit]

private theorem center_sum_of_moment_shifted (hmo : sevenMoment) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop,
    ∀ r₀ : ℕ, 1 ≤ r₀ → (r₀ : ℝ) ≤ (Real.log (N : ℝ)) ^ (1 / 100 : ℝ) →
    ∀ g : ℕ → ℂ, (∀ n ≤ N, ‖g n‖ ≤ Real.log N) →
      ‖∑ d ∈ Ioc (Ucut N) N, ∑ r ∈ Ioc (Vcut N) N,
        TypeIIBoxes.centerBoxTerm N (Ucut N) N (Vcut N) N g (shiftedPrimeLog r₀) d r‖ ≤
        (C / Real.sqrt (r₀ : ℝ)) * N * (Real.log (N : ℝ)) ^ (-(9 / 100) : ℝ) := by
  obtain ⟨K, hK, hboxes⟩ := central_boxes_shifted hmo
  refine ⟨256 * (1 / Real.log 2 + 1) * K, by positivity, ?_⟩
  filter_upwards [hboxes, TypeIIBoxes.seven_mark_cap, TypeIIBoxes.center_spectral_sum] with N hb hc hs
  intro r₀ hr₀ hr₀_ub g hg
  have hK' : 0 ≤ K / Real.sqrt (r₀ : ℝ) := by positivity
  have hspec := hs (K / Real.sqrt (r₀ : ℝ)) hK' g (shiftedPrimeLog r₀)
    (fun a b u v _ hv hr => by
      simpa only [TypeIIBoxes.centerBoxTerm] using
        hb hc r₀ hr₀ hr₀_ub a b u v hr g (fun n hn => hg n ((mem_Ioc.mp hn).2.trans hv)))
  exact hspec.trans_eq (by ring)

private def fam8 (N r₀ : ℕ) : Finset ℕ := (family N).image (fun a => r₀ * a)

private lemma center_marks_shifted {N r₀ : ℕ} (hr₀ : 0 < r₀)
    (hm : ∀ a : ℕ, a ∈ family N ↔ (1 ≤ a ∧ a ≤ N) ∧ InA N 7 (markLam N) a) (w : ℕ) :
    (primeCenterF N (fam8 N r₀) w : ℂ) = if N ≤ 4 * w ∧ 4 * w ≤ 3 * N then
      ∑ A ∈ divisorMarks N 7 (markLam N) (N - w), shiftedPrimeLog r₀ ((N - w) / A) else 0 := by
  have eq : divisorMarks N 7 (markLam N) (N - w) = (family N).filter (· ∣ N - w) := by
    ext a; simp only [divisorMarks, mem_filter, mem_Icc, hm]; tauto
  rw [primeCenterF]
  by_cases win : N ≤ 4 * w ∧ 4 * w ≤ 3 * N
  · rw [ite_eq_left win, ite_eq_left win, eq, sum_filter, fam8,
      sum_image (fun a _ b _ h => Nat.eq_of_mul_eq_mul_left hr₀ h), Complex.ofReal_sum]
    apply sum_congr rfl
    intro a ha
    have hdiv_eq : (N - w) / (r₀ * a) = ((N - w) / a) / r₀ := by
      rw [mul_comm r₀ a, Nat.div_div_eq_div_mul]
    have hdvd_iff : r₀ * a ∣ N - w ↔ a ∣ N - w ∧ r₀ ∣ (N - w) / a := by
      constructor
      · intro h
        obtain ⟨k, hk⟩ := h
        have ha_pos : 0 < a := (mem_Icc.mp (mem_filter.mp ha).1).1
        have ha_dvd : a ∣ N - w := ⟨r₀ * k, by rw [hk]; ring⟩
        refine ⟨ha_dvd, ⟨k, ?_⟩⟩
        have h1 : a * ((N - w) / a) = a * (r₀ * k) := by
          rw [Nat.mul_div_cancel' ha_dvd, hk]; ring
        exact Nat.eq_of_mul_eq_mul_left ha_pos h1
      · rintro ⟨ha_dvd, hr_dvd⟩
        obtain ⟨k, hk⟩ := hr_dvd
        refine ⟨k, ?_⟩
        calc N - w = a * ((N - w) / a) := (Nat.mul_div_cancel' ha_dvd).symm
          _ = a * (r₀ * k) := by rw [hk]
          _ = r₀ * a * k := by ring
    by_cases ha_dvd : a ∣ N - w
    · by_cases hr_dvd : r₀ ∣ (N - w) / a
      · have hmul_dvd : r₀ * a ∣ N - w := hdvd_iff.mpr ⟨ha_dvd, hr_dvd⟩
        by_cases hp : (((N - w) / a) / r₀).Prime
        · simp [shiftedPrimeLog, primeLog, ha_dvd, hr_dvd, hmul_dvd, hdiv_eq, hp]
        · simp [shiftedPrimeLog, primeLog, ha_dvd, hr_dvd, hmul_dvd, hdiv_eq, hp]
      · have hmul_ndvd : ¬ (r₀ * a ∣ N - w) := fun h => hr_dvd (hdvd_iff.mp h).2
        simp [shiftedPrimeLog, ha_dvd, hr_dvd, hmul_ndvd]
    · have hmul_ndvd : ¬ (r₀ * a ∣ N - w) := fun h => ha_dvd (hdvd_iff.mp h).1
      simp [ha_dvd, hmul_ndvd]
  · simp [win]

private theorem tailTerm_eq_boxTerm_shifted {N r₀ a b u v m n : ℕ} (hr₀ : 0 < r₀)
    (hmem : ∀ A : ℕ, A ∈ family N ↔ (1 ≤ A ∧ A ≤ N) ∧ InA N 7 (markLam N) A)
    (hc : ∀ w : ℕ, primeCenterF N (fam8 N r₀) w ≠ 0 → w.Coprime N)
    (hm : m ∈ Ioc a b) (hn : n ∈ Ioc u v) :
    (tailTerm N ⌊sharpCut N⌋₊ (Ucut N) (Vcut N) (fam8 N r₀) m n : ℂ) =
    if N ≤ 4 * (m * n) ∧ 4 * (m * n) ≤ 3 * N then
      boxTerm N a b u v (betaTail N) (shiftedPrimeLog r₀) m n else 0 := by
  have mp : 0 < m := (Nat.zero_le _).trans_lt (mem_Ioc.mp hm).1
  have np : 0 < n := (Nat.zero_le _).trans_lt (mem_Ioc.mp hn).1
  have cf := center_marks_shifted hr₀ hmem (m * n)
  by_cases win : N ≤ 4 * (m * n) ∧ 4 * (m * n) ≤ 3 * N
  · rw [ite_eq_left win] at cf ⊢
    unfold boxTerm
    rw [← cf]
    by_cases hF : primeCenterF N (fam8 N r₀) (m * n) = 0
    · simp [tailTerm, hF]
    have hh := hc (m * n) hF
    have cm := hh.of_dvd_left (dvd_mul_right m n)
    have cn := hh.of_dvd_left (dvd_mul_left n m)
    have eq₁ : clipped N a b muC m = muC m * (roughInd ⌊sharpCut N⌋₊ m : ℝ) := by
      by_cases r : Rough ⌊sharpCut N⌋₊ m
      · have s : supported N a b m :=
          ⟨(mem_Ioc.mp hm).1, (mem_Ioc.mp hm).2, cm, (rough_iff mp).mp r⟩
        simp [clipped, s, roughInd, r]
      · have s : ¬ supported N a b m := fun h => r ((rough_iff mp).mpr h.2.2.2)
        simp [clipped, s, roughInd, r]
    have eq₂ : clipped N u v (betaTail N) n = betaTail N n * (roughInd ⌊sharpCut N⌋₊ n : ℝ) := by
      by_cases r : Rough ⌊sharpCut N⌋₊ n
      · have s : supported N u v n :=
          ⟨(mem_Ioc.mp hn).1, (mem_Ioc.mp hn).2, cn, (rough_iff np).mp r⟩
        simp [clipped, s, roughInd, r]
      · have s : ¬ supported N u v n := fun h => r ((rough_iff np).mpr h.2.2.2)
        simp [clipped, s, roughInd, r]
    rw [eq₁, eq₂, tailTerm, rough_mul]
    unfold muC betaTail
    push_cast
    ring
  · simp [tailTerm, primeCenterF, win]

private theorem family_min_prime {N a p : ℕ} (hL : 1 < Real.log (N : ℝ))
    (ha : a ∈ family N) (hp : p ∈ a.primeFactors) :
    (Real.log (N : ℝ)) ^ (22776 + 1 / 4 : ℝ) < (p : ℝ) := by
  classical
  obtain ⟨_, _, hc, marks⟩ := mem_filter.mp ha
  have hall (i : Fin 7) : ∃ q ∈ a.primeFactors, band N i q := by
    have hi := marks i
    obtain ⟨q, hq⟩ := card_pos.mp
      (show 0 < (a.primeFactors.filter (· ∈ markedPrimes N i)).card by omega)
    have h := mem_filter.mp hq
    exact ⟨q, h.1, (mem_filter.mp h.2).2⟩
  choose r hmem hr using hall
  have rmono : StrictMono r := by
    intro i j hij
    have h := range_lt_of_index_lt hL (by norm_num : (0 : ℝ) < 22776 + 1 / 4) hij
    simp only [band, Real.rpow_natCast] at hr
    exact_mod_cast ((hr i).2.2.2.trans_lt (h.trans (hr j).2.2.1))
  let e : Fin 7 ↪ ℕ := ⟨r, rmono.injective⟩
  have he : univ.map e = a.primeFactors := by
    apply eq_of_subset_of_card_le
    · intro q hq
      obtain ⟨i, _, rfl⟩ := mem_map.mp hq
      exact hmem i
    · simp [hc]
  rw [← he] at hp
  obtain ⟨i, _, rfl⟩ := mem_map.mp hp
  have h1 : (1 : ℝ) ≤ (7 : ℝ) ^ (i : ℕ) := one_le_pow₀ (by norm_num)
  have hexp : (22776 + 1 / 4 : ℝ) ≤ (7 : ℝ) ^ (i : ℕ) * (22776 + 1 / 4 : ℝ) := by nlinarith
  have hpow := Real.rpow_le_rpow_of_exponent_le hL.le hexp
  have hlo := (hr i).2.2.1
  rw [Real.rpow_natCast] at hlo
  exact hpow.trans_lt hlo

private theorem fam8_elem_props {N r₀ a₇ : ℕ} (hL : 1 < Real.log (N : ℝ))
    (hr₀p : r₀.Prime) (hr₀_ub : (r₀ : ℝ) ≤ (Real.log (N : ℝ)) ^ (1 / 100 : ℝ))
    (hr₀_ndvd : ¬ r₀ ∣ N) (ha₇ : a₇ ∈ family N) :
    r₀ ∉ a₇.primeFactors ∧
    Squarefree (r₀ * a₇) ∧
    (r₀ * a₇).primeFactors = insert r₀ a₇.primeFactors ∧
    (r₀ * a₇).primeFactors.card = 8 ∧
    0 < r₀ * a₇ ∧
    (r₀ * a₇).Coprime N ∧
    ((r₀ * a₇ : ℕ) : ℝ) ≤ (Real.log (N : ℝ)) ^ (6300000001 : ℝ) := by
  have ha₇_pos : 0 < a₇ := (mem_Icc.mp (mem_filter.mp ha₇).1).1
  have ha₇_sq : Squarefree a₇ := (mem_filter.mp ha₇).2.1
  have ha₇_card : a₇.primeFactors.card = 7 := (mem_filter.mp ha₇).2.2.1
  have hr₀_notmem : r₀ ∉ a₇.primeFactors := by
    intro hmem
    have hgt := family_min_prime hL ha₇ hmem
    have hlt : (Real.log (N : ℝ)) ^ (1 / 100 : ℝ) < (Real.log (N : ℝ)) ^ (22776 + 1 / 4 : ℝ) :=
      Real.rpow_lt_rpow_of_exponent_lt hL (by norm_num)
    linarith
  have hr₀_ndvd_a₇ : ¬ r₀ ∣ a₇ := fun hd =>
    hr₀_notmem (Nat.mem_primeFactors.mpr ⟨hr₀p, hd, ha₇_pos.ne'⟩)
  have hcop_a₇ : r₀.Coprime a₇ := hr₀p.coprime_iff_not_dvd.mpr hr₀_ndvd_a₇
  have hsq : Squarefree (r₀ * a₇) := (Nat.squarefree_mul hcop_a₇).mpr ⟨hr₀p.squarefree, ha₇_sq⟩
  have hpf : (r₀ * a₇).primeFactors = insert r₀ a₇.primeFactors := by
    rw [Nat.primeFactors_mul hr₀p.ne_zero ha₇_pos.ne', hr₀p.primeFactors]
    ext p
    simp
  have hcard : (r₀ * a₇).primeFactors.card = 8 := by
    rw [hpf, card_insert_of_notMem hr₀_notmem, ha₇_card]
  have hcopN : (r₀ * a₇).Coprime N :=
    (hr₀p.coprime_iff_not_dvd.mpr hr₀_ndvd).mul_left (family_coprime hL ha₇)
  have hbound : ((r₀ * a₇ : ℕ) : ℝ) ≤ (Real.log (N : ℝ)) ^ (6300000001 : ℝ) := by
    rw [Nat.cast_mul]
    have hLpos : 0 < Real.log (N : ℝ) := by linarith
    calc (r₀ : ℝ) * (a₇ : ℝ)
        ≤ (Real.log (N : ℝ)) ^ (1 / 100 : ℝ) * (Real.log (N : ℝ)) ^ (6300000000 : ℝ) :=
          mul_le_mul hr₀_ub (family_bound hL ha₇) (Nat.cast_nonneg _) (Real.rpow_nonneg hLpos.le _)
      _ = (Real.log (N : ℝ)) ^ (6300000000 + 1 / 100 : ℝ) := by
          rw [← Real.rpow_add hLpos]; congr 1; ring
      _ ≤ (Real.log (N : ℝ)) ^ (6300000001 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hL.le (by norm_num)
  exact ⟨hr₀_notmem, hsq, hpf, hcard, Nat.mul_pos hr₀p.pos ha₇_pos, hcopN, hbound⟩

private noncomputable def multiplierMass8 (N r₀ : ℕ) : ℝ :=
  ∑ a ∈ fam8 N r₀, localFactor N a / (a : ℝ)

private noncomputable def primeMain8 (N r₀ : ℕ) : ℝ :=
  ∑ a ∈ fam8 N r₀, localFactor N a *
    (Chebyshev.theta (3 * ((N : ℝ) / (4 * a))) - Chebyshev.theta ((N : ℝ) / (4 * a)))

private noncomputable def mangCount8 (N r₀ : ℕ) : ℝ :=
  ∑ a ∈ fam8 N r₀, ∑ p ∈ centered N a, mang p * mang ((N - p) / a)

private noncomputable def count8 (N r₀ : ℕ) : ℝ :=
  ∑ a ∈ fam8 N r₀, ∑ p ∈ (Icc 1 N).filter (fun p =>
    Nat.Prime p ∧ (N : ℝ) / 4 ≤ p ∧ (p : ℝ) ≤ 3 * N / 4 ∧ a ∣ (N - p) ∧
      Nat.Prime ((N - p) / a)),
      Real.log (p : ℝ) * Real.log (((N - p) / a : ℕ) : ℝ)

private theorem multiplierMass8_ge {N r₀ : ℕ} (hL : 1 < Real.log (N : ℝ))
    (hr₀p : r₀.Prime) (hr₀3 : 3 ≤ r₀) (hr₀_ub : (r₀ : ℝ) ≤ (Real.log (N : ℝ)) ^ (1 / 100 : ℝ))
    (hr₀_ndvd : ¬ r₀ ∣ N) :
    multiplierMass N / (r₀ : ℝ) ≤ multiplierMass8 N r₀ := by
  unfold multiplierMass8 multiplierMass fam8
  rw [sum_image (fun a _ b _ h => Nat.eq_of_mul_eq_mul_left hr₀p.pos h), sum_div]
  apply sum_le_sum
  intro a₇ ha₇
  have hp := fam8_elem_props hL hr₀p hr₀_ub hr₀_ndvd ha₇
  have hfac : localFactor N (r₀ * a₇) =
      (((r₀ : ℝ) - 1) / ((r₀ : ℝ) - 2)) * localFactor N a₇ := by
    unfold localFactor
    rw [hp.2.2.1, prod_insert hp.1]
    ring
  have hr₀_ge : (3 : ℝ) ≤ r₀ := by exact_mod_cast hr₀3
  have hratio : (1 : ℝ) ≤ ((r₀ : ℝ) - 1) / ((r₀ : ℝ) - 2) :=
    (one_le_div (by linarith)).mpr (by linarith)
  have hloc_nn : 0 ≤ localFactor N a₇ := by
    unfold localFactor
    refine mul_nonneg (singularSeries_pos N).le (prod_nonneg fun p hpp => ?_)
    have hp₂ : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hpp).two_le
    exact div_nonneg (by linarith) (by linarith)
  have ha₇_pos : (0 : ℝ) < a₇ := by
    exact_mod_cast (mem_Icc.mp (mem_filter.mp ha₇).1).1
  rw [hfac, Nat.cast_mul]
  calc singularSeries N *
        (∏ p ∈ a₇.primeFactors, ((p : ℝ) - 1) / ((p : ℝ) - 2)) / (a₇ : ℝ) / (r₀ : ℝ)
      = (1 : ℝ) * (localFactor N a₇ / ((r₀ : ℝ) * (a₇ : ℝ))) := by unfold localFactor; ring
    _ ≤ (((r₀ : ℝ) - 1) / ((r₀ : ℝ) - 2)) * (localFactor N a₇ / ((r₀ : ℝ) * (a₇ : ℝ))) :=
        mul_le_mul_of_nonneg_right hratio (by positivity)
    _ = (((r₀ : ℝ) - 1) / ((r₀ : ℝ) - 2) * localFactor N a₇) / ((r₀ : ℝ) * (a₇ : ℝ)) := by ring

private theorem primeMain8_lower : ∀ᶠ N : ℕ in atTop,
    ∀ r₀ : ℕ, r₀.Prime → (r₀ : ℝ) ≤ (Real.log (N : ℝ)) ^ (1 / 100 : ℝ) → ¬ r₀ ∣ N →
    (3 / 8 : ℝ) * N * multiplierMass8 N r₀ ≤ primeMain8 N r₀ := by
  classical
  have ht := Chebyshev.tendsto_theta_div_atTop
  have h₁ := ht.eventually (lt_mem_nhds (by norm_num : (7 / 8 : ℝ) < 1))
  have h₂ := ht.eventually (gt_mem_nhds (by norm_num : (1 : ℝ) < 9 / 8))
  obtain ⟨Y, hY⟩ := eventually_atTop.mp (h₁.and h₂)
  have hpow := (isLittleO_log_rpow_rpow_atTop (6300000001 : ℝ)
    (show (0 : ℝ) < 1 / 2 by norm_num)).bound zero_lt_one
  have hs := (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop
    (4 * max 1 Y)
  have hlog := (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_gt_atTop 1
  filter_upwards [tendsto_natCast_atTop_atTop.eventually hpow, hs, hlog] with N hp hs hL
  change 1 < Real.log (N : ℝ) at hL
  change 4 * max 1 Y ≤ Real.sqrt N at hs
  have hNN := Nat.cast_nonneg (α := ℝ) N
  have hsize : (Real.log (N : ℝ)) ^ (6300000001 : ℝ) ≤ Real.sqrt N := by
    simpa only [Real.norm_eq_abs,
      abs_of_nonneg (Real.rpow_nonneg (by linarith : 0 ≤ Real.log (N : ℝ)) _),
      abs_of_nonneg (Real.rpow_nonneg hNN _), one_mul, Real.sqrt_eq_rpow] using hp
  intro r₀ hr₀p hr₀_ub hr₀_ndvd
  unfold primeMain8 multiplierMass8
  rw [mul_sum]
  apply sum_le_sum
  intro a ha
  obtain ⟨a₇, ha₇, rfl⟩ := mem_image.mp ha
  have hprops := fam8_elem_props hL hr₀p hr₀_ub hr₀_ndvd ha₇
  have hapos : (0 : ℝ) < ((r₀ * a₇ : ℕ) : ℝ) := by exact_mod_cast hprops.2.2.2.2.1
  have ha' : ((r₀ * a₇ : ℕ) : ℝ) ≤ Real.sqrt N := hprops.2.2.2.2.2.2.trans hsize
  let x := (N : ℝ) / (4 * ((r₀ * a₇ : ℕ) : ℝ))
  have hx : max 1 Y ≤ x := by
    apply (le_div_iff₀ (by positivity : (0 : ℝ) < 4 * ((r₀ * a₇ : ℕ) : ℝ))).2
    have hmx : (0 : ℝ) ≤ max 1 Y := le_trans zero_le_one (le_max_left ..)
    have h1 := mul_le_mul_of_nonneg_right hs (Real.sqrt_nonneg N)
    have h2 := mul_le_mul_of_nonneg_left ha' hmx
    nlinarith [Real.sq_sqrt hNN]
  have hx' : Y ≤ x := (le_max_right ..).trans hx
  have hxpos : 0 < x := lt_of_lt_of_le zero_lt_one ((le_max_left ..).trans hx)
  have h₃ := (lt_div_iff₀ (show 0 < 3 * x by positivity)).mp (hY (3 * x) (by linarith)).1
  have h₄ := (div_lt_iff₀ hxpos).mp (hY x hx').2
  have hdiff : 3 / 2 * x ≤ Chebyshev.theta (3 * x) - Chebyshev.theta x := by linarith
  have hloc : 0 ≤ localFactor N (r₀ * a₇) := by
    unfold localFactor
    refine mul_nonneg (singularSeries_pos N).le (prod_nonneg fun p hpp => ?_)
    have hp₂ : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hpp).two_le
    exact div_nonneg (by linarith) (by linarith)
  calc (3 / 8 : ℝ) * N * (localFactor N (r₀ * a₇) / ((r₀ * a₇ : ℕ) : ℝ))
      = localFactor N (r₀ * a₇) * (3 / 2 * x) := by dsimp [x]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hdiff hloc

private theorem total_prime_power_loss8 (N r₀ : ℕ) (hN : 1 ≤ N) :
    mangCount8 N r₀ ≤ count8 N r₀ + (fam8 N r₀).card * (4 * Real.sqrt N * (Real.log N) ^ 2) := by
  classical
  have one (a : ℕ) := prime_power_loss N a hN (centered N a) (fun p hp =>
    ⟨(mem_Icc.mp (mem_filter.mp hp).1).2, (mem_filter.mp hp).2.2.2⟩)
  have H := sum_le_sum (s := fam8 N r₀) (fun a _ => one a)
  simp only [sum_add_distrib, sum_const, nsmul_eq_mul] at H
  unfold mangCount8 count8
  convert H using 2
  apply sum_congr rfl
  intro a _
  congr 1
  ext p
  simp [centered, and_comm, and_left_comm, and_assoc]

private theorem exists_small_nondiv_prime (As : ℝ) (hAs : 1 ≤ As) :
    ∀ᶠ N : ℕ in atTop,
      ((N.primeFactors.prod id : ℕ) : ℝ) ≤ (Real.log (N : ℝ)) ^ As →
      ∃ r₀ : ℕ, r₀.Prime ∧ 3 ≤ r₀ ∧ (r₀ : ℝ) ≤ (Real.log (N : ℝ)) ^ (1 / 100 : ℝ) ∧ ¬ r₀ ∣ N := by
  have hL_top := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hy_top := (tendsto_rpow_atTop (show (0 : ℝ) < 1 / 100 by norm_num)).comp hL_top
  have htheta := (Chebyshev.tendsto_theta_div_atTop.eventually
    (lt_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1)))
  have hlog_little := (isLittleO_log_rpow_atTop (show (0 : ℝ) < 1 / 100 by norm_num)).bound
    (show (0 : ℝ) < 1 / (4 * As) by positivity)
  filter_upwards [hy_top.eventually htheta, hy_top.eventually_ge_atTop (4 * Real.log 2 + 4),
      hL_top.eventually hlog_little, hL_top.eventually_gt_atTop 1,
      eventually_ge_atTop (3 : ℕ)] with N hth hy4 hlit hL1 hN3
  intro hrad
  let L := Real.log (N : ℝ)
  let y := L ^ (1 / 100 : ℝ)
  change 1 < L at hL1
  change 4 * Real.log 2 + 4 ≤ y at hy4
  change 1 / 2 < Chebyshev.theta y / y at hth
  change ‖Real.log L‖ ≤ 1 / (4 * As) * ‖y‖ at hlit
  have hLpos : 0 < L := by linarith
  have hypos : 0 < y := Real.rpow_pos_of_pos hLpos _
  have hth_lb : y / 2 < Chebyshev.theta y := by
    have := (lt_div_iff₀ hypos).mp hth
    linarith
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlit' : As * Real.log L ≤ y / 4 := by
    have h0 : 0 ≤ Real.log L := Real.log_nonneg hL1.le
    have hnorm : Real.log L ≤ (1 / (4 * As)) * y := by
      simpa only [Real.norm_eq_abs, abs_of_nonneg h0, abs_of_nonneg hypos.le] using hlit
    have := mul_le_mul_of_nonneg_left hnorm (show 0 ≤ As by linarith)
    have hcancel : As * ((1 / (4 * As)) * y) = y / 4 := by field_simp
    linarith
  have hrad_pos : (0 : ℝ) < ((N.primeFactors.prod id : ℕ) : ℝ) := by
    exact_mod_cast (Finset.prod_pos (fun p hp => (Nat.prime_of_mem_primeFactors hp).pos))
  have hsum_pf : ∑ p ∈ N.primeFactors, Real.log (p : ℝ) ≤ As * Real.log L := by
    have hprod_log : Real.log (((N.primeFactors.prod id : ℕ) : ℝ)) =
        ∑ p ∈ N.primeFactors, Real.log (p : ℝ) := by
      rw [Nat.cast_prod, Real.log_prod (fun p hp => by
        exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero)]
      rfl
    rw [← hprod_log]
    calc Real.log (((N.primeFactors.prod id : ℕ) : ℝ))
        ≤ Real.log (L ^ As) := Real.log_le_log hrad_pos hrad
      _ = As * Real.log L := Real.log_rpow hLpos As
  by_contra hnone
  push Not at hnone
  have hsub : (Ioc 0 ⌊y⌋₊).filter Nat.Prime ⊆ insert 2 N.primeFactors := by
    intro p hp
    obtain ⟨hpI, hpp⟩ := mem_filter.mp hp
    by_cases hp2 : p = 2
    · exact mem_insert.mpr (Or.inl hp2)
    · have hp3 : 3 ≤ p := by
        have := hpp.two_le
        omega
      have hp_ub : (p : ℝ) ≤ y :=
        (by exact_mod_cast (mem_Ioc.mp hpI).2 : (p : ℝ) ≤ (⌊y⌋₊ : ℕ)).trans (Nat.floor_le hypos.le)
      have hdvd : p ∣ N := hnone p hpp hp3 hp_ub
      exact mem_insert.mpr (Or.inr (Nat.mem_primeFactors.mpr ⟨hpp, hdvd, by omega⟩))
  have htheta_ub : Chebyshev.theta y ≤ Real.log 2 + ∑ p ∈ N.primeFactors, Real.log (p : ℝ) := by
    rw [Chebyshev.theta]
    apply (sum_le_sum_of_subset_of_nonneg hsub (fun p _ _ => Real.log_natCast_nonneg p)).trans
    by_cases h2 : 2 ∈ N.primeFactors
    · rw [insert_eq_of_mem h2]; linarith
    · simp only [sum_insert h2, Nat.cast_ofNat]; exact le_rfl
  have hy_ge : 4 * Real.log 2 ≤ y := by linarith
  linarith

private theorem eight_repr_uniform :
    ∃ T : ℕ, 3 ≤ T ∧ ∀ N ≥ T, Even N → Rad N →
      ∀ r₀ : ℕ, r₀.Prime → 3 ≤ r₀ → (r₀ : ℝ) ≤ (Real.log (N : ℝ)) ^ (1 / 100 : ℝ) → ¬ r₀ ∣ N →
      ∃ p q a : ℕ, Nat.Prime p ∧ Nat.Prime q ∧
        (∃ ps : Finset ℕ, ps.card = 8 ∧ (∀ r ∈ ps, Nat.Prime r) ∧ a = ps.prod id) ∧
        (a : ℝ) ≤ (Real.log (N : ℝ)) ^ (6300000001 : ℝ) ∧ p + a * q = N := by
  classical
  obtain ⟨c, hc, hmass⟩ := mass_lower
  obtain ⟨C, hC, hcenter⟩ := center_sum_of_moment_shifted GoldbachAppendixC.seven_moment
  have hlog := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hpow17 := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 17 / 200)).comp hlog
  have hloss_pow := (isLittleO_log_rpow_rpow_atTop (6300000002 + 1 / 100 : ℝ)
    (show (0 : ℝ) < 1 / 2 by norm_num)).bound (show (0 : ℝ) < c / 32 by positivity)
  have hcomp := GoldbachRadicalExtension.comparison_margin (99 / 100 : ℝ) 6300000001 (1 / 16)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hFcop := GoldbachRadicalExtension.F_coprime 6300000001
  have hev : ∀ᶠ N : ℕ in atTop,
      3 ≤ N ∧
      (∀ r₀ : ℕ, r₀.Prime → 3 ≤ r₀ → (r₀ : ℝ) ≤ (Real.log (N : ℝ)) ^ (1 / 100 : ℝ) → ¬ r₀ ∣ N →
        Even N → Rad N →
        ∃ p q a : ℕ, Nat.Prime p ∧ Nat.Prime q ∧
          (∃ ps : Finset ℕ, ps.card = 8 ∧ (∀ r ∈ ps, Nat.Prime r) ∧ a = ps.prod id) ∧
          (a : ℝ) ≤ (Real.log (N : ℝ)) ^ (6300000001 : ℝ) ∧ p + a * q = N) := by
    filter_upwards [eventually_ge_atTop (3 : ℕ), hlog.eventually_gt_atTop 1,
        hmass, hcenter, hpow17.eventually_ge_atTop (16 * C / c),
        tendsto_natCast_atTop_atTop.eventually hloss_pow,
        hcomp, hFcop, primeMain8_lower] with N hN3 hL1 hm hcen h17 hlp hcm hfc hpm
    refine ⟨hN3, ?_⟩
    intro r₀ hr₀p hr₀3 hr₀_ub hr₀_ndvd heven hrad
    let L := Real.log (N : ℝ)
    change 1 < L at hL1
    have hLpos : 0 < L := by linarith
    have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
    have hr₀_pos : (0 : ℝ) < r₀ := by exact_mod_cast hr₀p.pos
    have hsqrt_pos : 0 < Real.sqrt (r₀ : ℝ) := Real.sqrt_pos.mpr hr₀_pos
    have hmem7 : ∀ a : ℕ, a ∈ family N ↔ (1 ≤ a ∧ a ≤ N) ∧ InA N 7 (markLam N) a :=
      fun _ => family_mem hLpos
    have hfam8_props : ∀ a ∈ fam8 N r₀, 0 < a ∧ a.Coprime N ∧ (a : ℝ) ≤ L ^ (6300000001 : ℝ) := by
      intro a ha
      obtain ⟨a₇, ha₇, rfl⟩ := mem_image.mp ha
      have hp := fam8_elem_props hL1 hr₀p hr₀_ub hr₀_ndvd ha₇
      exact ⟨hp.2.2.2.2.1, hp.2.2.2.2.2.1, hp.2.2.2.2.2.2⟩
    have hid_eq : finiteMain N (fam8 N r₀) = primeMain8 N r₀ ∧
        massWeight N (fam8 N r₀) = multiplierMass8 N r₀ := by
      have eq a (ha : a ∈ fam8 N r₀) : S0 (N * a) = localFactor N a :=
        S0_mul_coprime (by omega : 2 ≤ N) heven (hfam8_props a ha).1 (hfam8_props a ha).2.1
      exact ⟨sum_congr rfl (fun a ha => by rw [eq a ha]),
        sum_congr rfl (fun a ha => by rw [eq a ha])⟩
    have hmass8 : c / (r₀ : ℝ) ≤ multiplierMass8 N r₀ :=
      (div_le_div_of_nonneg_right hm hr₀_pos.le).trans
        (multiplierMass8_ge hL1 hr₀p hr₀3 hr₀_ub hr₀_ndvd)
    -- Type-II remainder bound
    have hg : ∀ n ≤ N, ‖betaTail N n‖ ≤ L := by
      intro n hn
      rcases n.eq_zero_or_pos with rfl | hn'
      · simp [betaTail, tail, L, Real.log_natCast_nonneg]
      · exact betaTail_bound hn hn'
    have hrem_c := hcen r₀ (by omega) hr₀_ub (betaTail N) hg
    have hre : (remaining N ⌊sharpCut N⌋₊ (fam8 N r₀) : ℂ) =
        ∑ d ∈ Ioc (Ucut N) N, ∑ r ∈ Ioc (Vcut N) N,
          TypeIIBoxes.centerBoxTerm N (Ucut N) N (Vcut N) N (betaTail N) (shiftedPrimeLog r₀) d r := by
      unfold remaining
      simp only [Complex.ofReal_sum]
      refine sum_congr rfl fun d hd => sum_congr rfl fun r hr => ?_
      exact tailTerm_eq_boxTerm_shifted hr₀p.pos hmem7 (hfc (fam8 N r₀) hrad hfam8_props) hd hr
    rw [← hre, Complex.norm_real, Real.norm_eq_abs] at hrem_c
    have hsqrt_ub : Real.sqrt (r₀ : ℝ) ≤ L ^ (1 / 200 : ℝ) := by
      calc Real.sqrt (r₀ : ℝ) ≤ Real.sqrt (L ^ (1 / 100 : ℝ)) := Real.sqrt_le_sqrt hr₀_ub
        _ = L ^ (1 / 200 : ℝ) := by rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hLpos.le]; norm_num
    have hrem_coef : (C / Real.sqrt (r₀ : ℝ)) * L ^ (-(9 / 100) : ℝ) ≤ c / (16 * (r₀ : ℝ)) := by
      have h17' : 16 * C / c ≤ L ^ (17 / 200 : ℝ) := h17
      have hC_step : C * L ^ (-(17 / 200) : ℝ) ≤ c / 16 := by
        rw [Real.rpow_neg hLpos.le, ← div_eq_mul_inv, div_le_iff₀ (Real.rpow_pos_of_pos hLpos _)]
        have := (div_le_iff₀ hc).mp h17'
        linarith
      have hprod_eq : (C / Real.sqrt (r₀ : ℝ)) * L ^ (-(9 / 100) : ℝ) =
          (1 / (r₀ : ℝ)) * (C * Real.sqrt (r₀ : ℝ) * L ^ (-(9 / 100) : ℝ)) := by
        have hsq : Real.sqrt (r₀ : ℝ) * Real.sqrt (r₀ : ℝ) = (r₀ : ℝ) := Real.mul_self_sqrt hr₀_pos.le
        field_simp [hr₀_pos.ne', hsqrt_pos.ne']
        nlinarith [hsq]
      rw [hprod_eq]
      have hexp : L ^ (1 / 200 : ℝ) * L ^ (-(9 / 100) : ℝ) = L ^ (-(17 / 200) : ℝ) := by
        rw [← Real.rpow_add hLpos]; norm_num
      have hmid : C * Real.sqrt (r₀ : ℝ) * L ^ (-(9 / 100) : ℝ) ≤ c / 16 := by
        calc C * Real.sqrt (r₀ : ℝ) * L ^ (-(9 / 100) : ℝ)
            ≤ C * L ^ (1 / 200 : ℝ) * L ^ (-(9 / 100) : ℝ) := by
              gcongr
          _ = C * L ^ (-(17 / 200) : ℝ) := by rw [mul_assoc, hexp]
          _ ≤ c / 16 := hC_step
      calc (1 / (r₀ : ℝ)) * (C * Real.sqrt (r₀ : ℝ) * L ^ (-(9 / 100) : ℝ))
          ≤ (1 / (r₀ : ℝ)) * (c / 16) := mul_le_mul_of_nonneg_left hmid (by positivity)
        _ = c / (16 * (r₀ : ℝ)) := by ring
    have hrem_bound : |remaining N ⌊sharpCut N⌋₊ (fam8 N r₀)| ≤
        (N : ℝ) / 16 * massWeight N (fam8 N r₀) := by
      calc |remaining N ⌊sharpCut N⌋₊ (fam8 N r₀)|
          ≤ (C / Real.sqrt (r₀ : ℝ)) * N * L ^ (-(9 / 100) : ℝ) := hrem_c
        _ = ((C / Real.sqrt (r₀ : ℝ)) * L ^ (-(9 / 100) : ℝ)) * N := by ring
        _ ≤ (c / (16 * (r₀ : ℝ))) * N := mul_le_mul_of_nonneg_right hrem_coef hNpos.le
        _ = (N : ℝ) / 16 * (c / (r₀ : ℝ)) := by ring
        _ ≤ (N : ℝ) / 16 * multiplierMass8 N r₀ :=
            mul_le_mul_of_nonneg_left hmass8 (by positivity)
        _ = (N : ℝ) / 16 * massWeight N (fam8 N r₀) := by rw [hid_eq.2]
    -- Type-I + Type-II comparison
    have hcm' := hcm (fam8 N r₀) heven hrad hfam8_props
    have hrem_lo := (abs_le.mp hrem_bound).1
    have hdiff : finiteMain N (fam8 N r₀) - finiteMang N (fam8 N r₀) ≤
        (N : ℝ) / 8 * massWeight N (fam8 N r₀) := by
      have : sharpCut N = Real.exp ((Real.log (N : ℝ)) ^ (99 / 100 : ℝ)) := rfl
      rw [this] at hrem_lo
      linarith only [hcm', hrem_lo]
    rw [hid_eq.1, hid_eq.2] at hdiff
    have hpm' := hpm r₀ hr₀p hr₀_ub hr₀_ndvd
    have hmang_lb : (N : ℝ) / 4 * multiplierMass8 N r₀ ≤ mangCount8 N r₀ := by
      change (N : ℝ) / 4 * multiplierMass8 N r₀ ≤ finiteMang N (fam8 N r₀)
      linarith only [hdiff, hpm']
    -- Prime power loss
    have hcard8 : ((fam8 N r₀).card : ℝ) ≤ L ^ (6300000000 : ℝ) := by
      have hcard_eq : (fam8 N r₀).card = (family N).card :=
        card_image_of_injective _ (fun a b h => Nat.eq_of_mul_eq_mul_left hr₀p.pos h)
      rw [hcard_eq]
      have hs : family N ⊆ Icc 1 ⌊L ^ (6300000000 : ℝ)⌋₊ := by
        intro a ha
        exact mem_Icc.mpr ⟨(mem_Icc.mp (mem_filter.mp ha).1).1, Nat.le_floor (family_bound hL1 ha)⟩
      have hV : (family N).card ≤ ⌊L ^ (6300000000 : ℝ)⌋₊ := by simpa using card_le_card hs
      exact (by exact_mod_cast hV : ((family N).card : ℝ) ≤ (⌊L ^ (6300000000 : ℝ)⌋₊ : ℕ)).trans
        (Nat.floor_le (Real.rpow_nonneg hLpos.le _))
    have hloss_bound : ((fam8 N r₀).card : ℝ) * (4 * Real.sqrt N * L ^ 2) ≤
        (c / (8 * (r₀ : ℝ))) * N := by
      have hNN := Nat.cast_nonneg (α := ℝ) N
      have hlp' : L ^ (6300000002 + 1 / 100 : ℝ) ≤ (c / 32) * Real.sqrt N := by
        simpa only [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hLpos.le _),
          abs_of_nonneg (Real.rpow_nonneg hNN _), Real.sqrt_eq_rpow, L] using hlp
      have hsum_exp : L ^ (6300000000 : ℝ) * L ^ 2 * L ^ (1 / 100 : ℝ) =
          L ^ (6300000002 + 1 / 100 : ℝ) := by
        rw [← Real.rpow_two, ← Real.rpow_add hLpos, ← Real.rpow_add hLpos]; norm_num
      have hmul_r0 : (r₀ : ℝ) * (((fam8 N r₀).card : ℝ) * (4 * Real.sqrt N * L ^ 2)) ≤
          (c / 8) * N := by
        calc (r₀ : ℝ) * (((fam8 N r₀).card : ℝ) * (4 * Real.sqrt N * L ^ 2))
            ≤ L ^ (1 / 100 : ℝ) * (L ^ (6300000000 : ℝ) * (4 * Real.sqrt N * L ^ 2)) := by
              gcongr
          _ = (4 * Real.sqrt N) * (L ^ (6300000000 : ℝ) * L ^ 2 * L ^ (1 / 100 : ℝ)) := by ring
          _ = (4 * Real.sqrt N) * L ^ (6300000002 + 1 / 100 : ℝ) := by rw [hsum_exp]
          _ ≤ (4 * Real.sqrt N) * ((c / 32) * Real.sqrt N) :=
              mul_le_mul_of_nonneg_left hlp' (by positivity)
          _ = (c / 8) * N := by linear_combination (c / 8) * Real.sq_sqrt hNN
      calc ((fam8 N r₀).card : ℝ) * (4 * Real.sqrt N * L ^ 2)
          ≤ ((c / 8) * N) / (r₀ : ℝ) := (le_div_iff₀ hr₀_pos).mpr (by linarith)
        _ = (c / (8 * (r₀ : ℝ))) * N := by ring
    have hcount_pos : 0 < count8 N r₀ := by
      have htot : mangCount8 N r₀ ≤ count8 N r₀ + ((fam8 N r₀).card : ℝ) * (4 * Real.sqrt N * L ^ 2) :=
        total_prime_power_loss8 N r₀ (by omega)
      have h1 : (c / (4 * (r₀ : ℝ))) * N ≤ (N : ℝ) / 4 * multiplierMass8 N r₀ := by
        have := mul_le_mul_of_nonneg_left hmass8 (show 0 ≤ (N : ℝ) / 4 by positivity)
        linarith only [this, show (N : ℝ) / 4 * (c / (r₀ : ℝ)) = (c / (4 * (r₀ : ℝ))) * N by ring]
      have hgap : (0 : ℝ) < (c / (8 * (r₀ : ℝ))) * N := by positivity
      have hhalf : (c / (4 * (r₀ : ℝ))) * (N : ℝ) = 2 * ((c / (8 * (r₀ : ℝ))) * (N : ℝ)) := by ring
      linarith only [htot, hmang_lb, hloss_bound, h1, hgap, hhalf]
    -- Extract p, q, a from count8 N r₀ > 0
    obtain ⟨a, ha, hsum⟩ := exists_ne_zero_of_sum_ne_zero hcount_pos.ne'
    obtain ⟨p, hp, _⟩ := exists_ne_zero_of_sum_ne_zero hsum
    obtain ⟨hpI, hpp, _, _, hd, hqp⟩ := mem_filter.mp hp
    obtain ⟨a₇, ha₇, rfl⟩ := mem_image.mp ha
    have hprops := fam8_elem_props hL1 hr₀p hr₀_ub hr₀_ndvd ha₇
    refine ⟨p, (N - p) / (r₀ * a₇), r₀ * a₇, hpp, hqp, ?_, hprops.2.2.2.2.2.2, ?_⟩
    · refine ⟨(r₀ * a₇).primeFactors, hprops.2.2.2.1,
        fun r hr => Nat.prime_of_mem_primeFactors hr,
        (Nat.prod_primeFactors_of_squarefree hprops.2.1).symm⟩
    · rw [Nat.mul_div_cancel' hd, Nat.add_sub_of_le (mem_Icc.mp hpI).2]
  obtain ⟨T, hT⟩ := eventually_atTop.mp hev
  refine ⟨max T 3, le_max_right _ _, fun N hN heven hrad r₀ hr₀p hr₀3 hr₀_ub hr₀_ndvd =>
    (hT N ((le_max_left _ _).trans hN)).2 r₀ hr₀p hr₀3 hr₀_ub hr₀_ndvd heven hrad⟩

end
end GoldbachRadicalExtension

open Filter in
theorem Conjectures.Goldbach.KcRadicalSmallRadicalExistence : (by
  classical
  exact
    let rad : ℕ → ℝ := fun N => ((N.primeFactors.prod id : ℕ) : ℝ)
    let mult8 : ℕ → Prop := fun a => ∃ ps : Finset ℕ, ps.card = 8 ∧ (∀ r ∈ ps, Nat.Prime r) ∧ a = ps.prod id
    ∃ C : ℝ, 0 < C ∧ ∀ As : ℝ, 1 ≤ As → ∃ N₀ : ℕ, 3 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N → Even N →
      rad N ≤ (Real.log (N : ℝ)) ^ As →
      ∃ p q a : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ mult8 a ∧
        (a : ℝ) ≤ (Real.log (N : ℝ)) ^ C ∧ p + a * q = N) := by
  refine ⟨6300000001, by norm_num, ?_⟩
  intro As hAs
  obtain ⟨T, hT3, hT⟩ := GoldbachRadicalExtension.eight_repr_uniform
  have gr := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hev : ∀ᶠ N : ℕ in atTop,
      3 ≤ N ∧
      (Even N → ((N.primeFactors.prod id : ℕ) : ℝ) ≤ (Real.log (N : ℝ)) ^ As →
        ∃ p q a : ℕ, Nat.Prime p ∧ Nat.Prime q ∧
          (∃ ps : Finset ℕ, ps.card = 8 ∧ (∀ r ∈ ps, Nat.Prime r) ∧ a = ps.prod id) ∧
          (a : ℝ) ≤ (Real.log (N : ℝ)) ^ (6300000001 : ℝ) ∧ p + a * q = N) := by
    filter_upwards [eventually_ge_atTop T,
        gr.eventually (GoldbachPreparation.TypeIDegenerate.eventually_log_power_le_cutoff
          As (4 / 5) (by linarith) (by norm_num)),
        GoldbachRadicalExtension.exists_small_nondiv_prime As hAs] with N hN hcut hprime
    refine ⟨hT3.trans hN, ?_⟩
    intro heven hrad
    obtain ⟨r₀, hr₀p, hr₀3, hr₀_ub, hr₀_ndvd⟩ := hprime hrad
    exact hT N hN heven (hrad.trans hcut) r₀ hr₀p hr₀3 hr₀_ub hr₀_ndvd
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hev
  exact ⟨max N₀ 3, le_max_right _ _, fun N hN heven hrad =>
    (hN₀ N ((le_max_left _ _).trans hN)).2 heven hrad⟩
